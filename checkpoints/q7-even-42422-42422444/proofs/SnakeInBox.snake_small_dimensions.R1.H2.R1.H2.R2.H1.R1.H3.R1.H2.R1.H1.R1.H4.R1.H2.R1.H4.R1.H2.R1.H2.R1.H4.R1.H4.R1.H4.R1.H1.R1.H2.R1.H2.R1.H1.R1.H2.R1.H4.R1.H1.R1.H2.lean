import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s26586 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328710700) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 8412679162496524402732) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192777) (lf 8855473099850629562452) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 7674737344151785357360) (lf 16175194321) (lf 16175194321))) (node (node (lf 112709673787525) (lf 1080987065200279648) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 9371981916323250487348) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 972891876976427088) (lf 16577650887) (lf 16577650887)) (lf 3187075)) (node (node (lf 14295670933) (lf 8412724189696705167388) (lf 14295670933) (lf 14295670933)) (node (lf 139650796011678) (lf 13690830920) (lf 139650796011678) (lf 139650796011678)) (node (lf 1843297) (lf 8191048000041778364428) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 1318945) (lf 1026937274548125780) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 1080980466318344264) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892581) (lf 6125039693076896153626) (lf 1892581) (lf 1892581)) (lf 3391845))) (node (node (node (lf 1597587) (lf 1053944576715079738) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204810) (lf 8855491092258906521644) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1080987069898670224) (lf 8634112172065223917654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 8781587032269226901566) (lf 2023603) (lf 2023603))) (node (node (lf 9961593097067841011718) (lf 1080956280015552540) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12819292339) (lf 8412634131997808754742) (lf 12819292339) (lf 12819292339)) (node (lf 1777877) (lf 7231871349203642138632) (lf 1777877) (lf 1777877)) (lf 3211535)) (node (node (lf 14563942549) (lf 1080958479844114476) (lf 14563942549) (lf 14563942549)) (node (lf 8338874188302428700867) (lf 123159530176596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 11208532131) (lf 1144037461929738336) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 1035951066443415624) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 7969930273233320935450) (lf 131407411962027) (lf 131407411962027)) (lf 3260783))) (node (node (node (lf 11074117765) (lf 15301959780) (lf 11074117765) (lf 11074117765)) (node (lf 11611234445) (lf 1026919677798449204) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 9371981940512506298464) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023655) (lf 8191327260602071187536) (lf 2023655) (lf 2023655))) (node (node (lf 5436088337) (lf 9371783744745506291740) (lf 5436088337) (lf 5436088337)) (node (lf 12819325107) (lf 125356808634426) (lf 12819325107) (lf 12819325107)) (node (lf 122060489179290) (lf 7969876220142187741192) (lf 122060489179290) (lf 122060489179290)) (lf 3293473)) (node (node (lf 8043618171440365453450) (lf 1053944578661236794) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276964839618) (lf 131956025983066) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134604257418382426148) (lf 8191291194421656813580) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178833)) (node (node (lf 125905424130211) (lf 102266124582956) (lf 125905424130211) (lf 125905424130211)) (node (lf 936861435992506508) (lf 8486457149184428113996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693613) (lf 7231979450987862016036) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 11342585993) (lf 131950724382792) (lf 11342585993) (lf 11342585993)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 882793496149786656) (lf 65427317907527) (lf 65427317907527)) (lf 2089087)) (node (node (lf 1220755) (lf 1035913683047874588) (lf 1220755) (lf 1220755)) (node (lf 102266662387868) (lf 7896161328929044070458) (lf 102266662387868) (lf 102266662387868)) (node (lf 123710025195727) (lf 7305577262904345001996) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 2214846491) (lf 117659019165768) (lf 2214846491) (lf 2214846491)) (node (lf 126458200121538) (lf 139654083887216) (lf 126458200121538) (lf 126458200121538)) (node (lf 15504007367) (lf 7305649324896429572116) (lf 15504007367) (lf 15504007367)) (lf 3359067)) (node (node (lf 1368103) (lf 1035922479140896812) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 9372026965513663807564) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735759) (lf 7969885243834116915238) (lf 140203907735759) (lf 140203907735759)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 1053941275965161483) (lf 548875) (lf 548875)) (node (lf 792726454291169416) (lf 8486484153190006341676) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101553901283135817486237712) (lf 9372026969911710318676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124760752) (lf 8781650074967428808752) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 112711552835717) (lf 774711505353801756) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716796102272647188) (lf 12214403126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106603593) (lf 5903588682303826657288) (lf 48934106603593) (lf 48934106603593)) (lf 3350935)) (node (node (lf 1499295) (lf 8634103132980131954716) (lf 1499295) (lf 1499295)) (node (lf 5033730115) (lf 15033172040) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 6493974566855176880140) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 10625756950164884652048) (lf 981902377785966678) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 1026938369496236104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974501) (lf 7305631313796454940698) (lf 1974501) (lf 1974501)) (lf 3539301))) (node (node (node (lf 872488965) (lf 13690830859) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 116560312827956) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 7969885260326791331908) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302667) (lf 8486276978811053899804) (lf 1302667) (lf 1302667)) (node (lf 16577388711) (lf 8412679167994082541622) (lf 16577388711) (lf 16577388711)) (node (lf 50033349713947) (lf 7010555456314998652936) (lf 50033349713947) (lf 50033349713947)) (lf 3326223)) (node (node (lf 1269787) (lf 963869287578779700) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 131955623329876) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 11476983971) (lf 1053968767917047910) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1035953265466703944) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139946) (lf 7674638256163890004000) (lf 130857656139946) (lf 130857656139946)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 16107044871) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 1144013269854912564) (lf 11611185293) (lf 11611185293)) (node (lf 12544308434414017740820) (lf 8855473108646722584676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783959)) (node (node (lf 11879456909) (lf 117658213859356) (lf 11879456909) (lf 11879456909)) (node (lf 12550824091) (lf 918836583665827898) (lf 12550824091) (lf 12550824091)) (node (lf 53332690034775) (lf 8191246156226359771144) (lf 53332690034775) (lf 53332690034775)) (lf 3227941)) (node (node (lf 18143888236557) (lf 13691584588) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839556) (lf 128657893703776) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789637) (lf 6125012668180596998164) (lf 15369789637) (lf 15369789637)) (lf 3375445)) (node (node (lf 99517145063557) (lf 117659287601196) (lf 99517145063557) (lf 99517145063557)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 8781505953182282924068) (lf 69826572574827) (lf 69826572574827)) (lf 3375485))) (node (node (node (lf 221195) (lf 1035944471856726100) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 8634040095779488186420) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856315822150) (lf 855777395541000234) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 14093884496544902398014)) (node (node (lf 12013756563) (lf 8265060165114212745244) (lf 12013756563) (lf 12013756563)) (node (lf 1432179320012849182) (lf 8265105217603160948794) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 140202833862815) (lf 8191020978444014092300) (lf 140202833862815) (lf 140202833862815)) (lf 3178801)) (node (node (lf 6375596059) (lf 128654135607368) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1008918473160097864) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 7674611227969055965204) (lf 16040911015) (lf 16040911015)) (lf 3490139)) (node (node (lf 10847144912192639614982) (lf 7822338316140471222316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972619) (lf 8486466160781729382484) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913796814) (lf 7231979454286396899370) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 85771235688476)))) (node (node (node (node (lf 1138821) (lf 12482723851) (lf 1138821) (lf 1138821)) (node (lf 10994736873683535806474) (lf 8634085127377715462188) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132506252353743) (lf 8412724221582542372950) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007715) (lf 8191237178713918963774) (lf 1007715) (lf 1007715))) (node (node (lf 7527046280383705464964) (lf 92369446305820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517749035156) (lf 123157516910646) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509781) (lf 7969624018563054534664) (lf 123709622509781) (lf 123709622509781)) (lf 3227913)) (node (node (lf 117659959279762) (lf 9371981903129110954012) (lf 117659959279762) (lf 117659959279762)) (node (lf 13624713411) (lf 16107044936) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 7674566187574735667212) (lf 123710025179345) (lf 123710025179345)) (lf 3277119)) (node (node (lf 15100813469) (lf 1080981569588297814) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221763) (lf 1144031961552699464) (lf 120410282221763) (lf 120410282221763)) (node (lf 131956832239784) (lf 7674611231267590848538) (lf 131956832239784) (lf 131956832239784)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 14362001415) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 126455917625396) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430150867) (lf 9371981937213971415130) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8191291225207982391364) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 8043591149838238384156) (lf 1187857) (lf 1187857)) (node (lf 2555956) (lf 8486529194683838267446) (lf 2555956) (lf 2555956)) (node (lf 12765696388194831515674) (lf 7231979435594699227144) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 1080962877890625588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 125358687682646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 7674701295563557027852) (lf 15772475619) (lf 15772475619)) (lf 3490121)) (node (node (lf 15235113123) (lf 1144042959487877226) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531386380) (lf 1053968763756265544) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194667) (lf 8191210140623480274976) (lf 7584194667) (lf 7584194667)) (lf 3482023))) (node (node (node (lf 581639) (lf 112155286896651) (lf 581639) (lf 581639)) (node (lf 1369155862660481040) (lf 8855355988668131672116) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 118761551708356) (lf 9372026978707803340900) (lf 118761551708356) (lf 118761551708356)) (lf 2023641)) (node (node (lf 14026940553) (lf 126454307012636) (lf 14026940553) (lf 14026940553)) (node (lf 102816351084699) (lf 1035930175722291258) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701903) (lf 5682263784414951669772) (lf 69825498701903) (lf 69825498701903)) (lf 3227943)) (node (node (lf 88521223397517) (lf 15033761888) (lf 88521223397517) (lf 88521223397517)) (node (lf 98530627489893313900199942) (lf 128658162139236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 125905692565637) (lf 128654404042796) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 9371954907919625748556) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666995278) (lf 7969930278730879074340) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3473789))) (node (node (node (lf 1269899) (lf 1080981565829988363) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 8412724202890844700724) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 972881980969123902) (lf 135804250415303) (lf 135804250415303)) (lf 140204310257855)) (node (node (lf 10182836931262867980292) (lf 8855392004271011168284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11732696719070832541726) (lf 9371927876426256826426) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202699612367) (lf 6125012663782550487052) (lf 140202699612367) (lf 140202699612367)) (lf 3309873)) (node (node (lf 12819112095) (lf 963882481718313036) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964745) (lf 1080976068271767624) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 8191210134026410508308) (lf 131407143526599) (lf 131407143526599)) (lf 3342687)) (node (node (lf 100066833784994) (lf 8633995055385167888428) (lf 100066833784994) (lf 100066833784994)) (node (lf 16040845519) (lf 8412697198885266473044) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 7674737340853250474026) (lf 1974385) (lf 1974385)) (lf 1376267)))) (node (node (node (node (lf 1204363) (lf 954865381221548043) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 8855464070661142249516) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353681) (lf 9371954913417183887446) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 8191246185913173721150) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 1008898685977493532) (lf 647185) (lf 647185)) (node (lf 7986405415) (lf 139650191573046) (lf 7986405415) (lf 7986405415)) (node (lf 15101272279) (lf 7231844327605877866504) (lf 15101272279) (lf 15101272279)) (lf 3195149)) (node (node (lf 1319049) (lf 954857690277511212) (lf 1319049) (lf 1319049)) (node (lf 14161600707) (lf 131955086458956) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062240) (lf 7969741114352389636108) (lf 123709958062240) (lf 123709958062240)) (lf 3178821)) (node (node (lf 2617548835) (lf 1144034163394855002) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 1053962166686400584) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 7674701303260138422298) (lf 58830516477995) (lf 58830516477995)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 15033171975) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 918833285130944564) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 8191291226307494019142) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (node (lf 32439015923739) (lf 116560715481146) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 8191210127429340741640) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 120409073868947) (lf 12483625018) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 139652339056726) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 7969876222341210996748) (lf 15772442787) (lf 15772442787)) (lf 3260747)) (node (node (lf 55528894341157) (lf 8633886968994110799916) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 1144042956669141064) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 7674737335355692335136) (lf 7584194661) (lf 7584194661)) (lf 3424627))) (node (node (node (lf 9740205138888510980100) (lf 119856096297032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131953275011240) (lf 8265096207105371308084) (lf 131953275011240) (lf 131953275011240)) (node (lf 1761367) (lf 666609718919331852) (lf 1761367) (lf 1761367)) (lf 1007707)) (node (node (lf 7674638256168252833928) (lf 918820090991411228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532061) (lf 7822338323837052616762) (lf 1532061) (lf 1532061)) (node (lf 105785658228184424664121374) (lf 6272559594774731063308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162411)) (node (node (lf 88521223348365) (lf 16107503728) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 131956831289446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 7231844334202947633172) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 954857684640268332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989319) (lf 9371972922318135263308) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 7305793449980110340134) (lf 132507192090855) (lf 132507192090855)) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 1080983766665396314) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 8486529193584326639668) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 936857581996605510) (lf 14430134471) (lf 14430134471)) (lf 140204243140798)) (node (node (lf 12147990677) (lf 9371909845535072895004) (lf 12147990677) (lf 12147990677)) (node (lf 140200551833759) (lf 8634103149472806371386) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918371161194654) (lf 7305604284502109274124) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522869)) (node (node (lf 14966579355) (lf 1080976072030158924) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 1008922871206674504) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941351) (lf 7674755343157132083220) (lf 135805726941351) (lf 135805726941351)) (lf 3473761)) (node (node (lf 97318121824421) (lf 8412670155297269645356) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192783) (lf 8634103163766457532500) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 8781505959779352690736) (lf 62129722499121) (lf 62129722499121)) (lf 126455112622182))))) (node (node (node (node (node (lf 286725) (lf 1144008871808172043) (lf 286725) (lf 286725)) (node (lf 11879653541) (lf 8634040091381441675308) (lf 11879653541) (lf 11879653541)) (node (lf 53331750363153) (lf 9371981933915436531796) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194289) (lf 7969885249331675054128) (lf 16175194289) (lf 16175194289))) (node (node (lf 112710479126669) (lf 1144037459110920203) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187621) (lf 9371999930721760002100) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 1071978764957499486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139)) (node (node (lf 117110136283269) (lf 8486511165991677591580) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019321196298398) (lf 14227767368) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332690018385) (lf 8781343810401557757964) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 53328528793629) (lf 1035944473802883156) (lf 53328528793629) (lf 53328528793629)) (node (lf 99739700883462732043010058) (lf 1144030862041055304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974503) (lf 6272613645666841002010) (lf 1974503) (lf 1974503)) (lf 3424613))) (node (node (node (lf 1597603) (lf 1080966174479351866) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 9371999926323713490988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898653840) (lf 8855473100950141190230) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 8191327250706466537534) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 1144006674798854172) (lf 1187979) (lf 1187979)) (node (lf 12282388647) (lf 8855355989767643299894) (lf 12282388647) (lf 12282388647)) (node (lf 1843417) (lf 7305658325498614562824) (lf 1843417) (lf 1843417)) (lf 3244303)) (node (node (lf 14563844233) (lf 12080971828) (lf 14563844233) (lf 14563844233)) (node (lf 1613893) (lf 125358553464916) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 8191120057635816423436) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 11476967587) (lf 1035953269895905380) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 1053965465221333064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 8191291202118238208026) (lf 131407411765419) (lf 131407411765419)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 15435874311) (lf 13221601413) (lf 13221601413)) (node (lf 11879686309) (lf 1035926877187407924) (lf 11879686309) (lf 11879686309)) (node (lf 48933972254741) (lf 8855491120846208843872) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 8781623070961850581072) (lf 2023639) (lf 2023639))) (node (node (lf 5436219409) (lf 10469572636) (lf 5436219409) (lf 5436219409)) (node (lf 12819325099) (lf 126456320278586) (lf 12819325099) (lf 12819325099)) (node (lf 120410617757850) (lf 8191237149027105013768) (lf 120410617757850) (lf 120410617757850)) (lf 3326241)) (node (node (lf 8043618172539877081226) (lf 1080966176425508922) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954875284410613892) (lf 139652607492186) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604253569890156580) (lf 8781623033578455236620) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211601)) (node (node (lf 125905692565667) (lf 9371783753541599313964) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362968260748) (lf 8634031101774372962380) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315497005) (lf 7305766427282834440228) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 92368641532036) (lf 139646433034251) (lf 92368641532036) (lf 92368641532036)) (node (lf 3691421747) (lf 9371900851529957670964) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 882795695173042212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 69826438225983)) (node (node (lf 1269907) (lf 1053928081825792028) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 8043735281518988918842) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 7453151215494289850380) (lf 140202833862875) (lf 140202833862875)) (lf 3326251)) (node (node (lf 4228128799) (lf 123156577386568) (lf 4228128799) (lf 4228128799)) (node (lf 126458200178887) (lf 954875276826345544) (lf 126458200178887) (lf 126458200178887)) (node (lf 15504007335) (lf 7674584206371291693076) (lf 15504007335) (lf 15504007335)) (lf 3391835)) (node (node (lf 1324087979878400006) (lf 1053936877918814252) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 14966989007) (lf 8043744303011894837332) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 7969930279830390702118) (lf 140203773485287) (lf 140203773485287)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 1080962875944468532) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 8634058105779951190060) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 8412697199984778100822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007735) (lf 7305793463174249873470) (lf 1007735) (lf 1007735))) (node (node (lf 112711552966797) (lf 810740302372831260) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170917) (lf 116560447045686) (lf 12148170917) (lf 12148170917)) (node (lf 53332287348809) (lf 7231754255613330292744) (lf 53332287348809) (lf 53332287348809)) (lf 3482023)) (node (node (lf 1761463) (lf 8855464061865049227292) (lf 1761463) (lf 1761463)) (node (lf 5033746499) (lf 15301640264) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 7010483400919983849484) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)) (node (node (lf 1297089471455674384) (lf 1008923975550238806) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 113813212455107) (lf 1035945568885194824) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175112361) (lf 7674566195271317061658) (lf 16175112361) (lf 16175112361)) (lf 3359079))) (node (node (node (lf 1409359877) (lf 13691347020) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 117659824472116) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 958565) (lf 8191246189211708604484) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 8633850931400998748188) (lf 1695883) (lf 1695883)) (node (lf 1107989974220161190) (lf 8855401025763917086774) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696389844703002698) (lf 7231916385199915925512) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522835)) (node (node (lf 50031738724379) (lf 1008905283852566580) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 139652204838996) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 8191147079233580695564) (lf 15772459235) (lf 15772459235)) (lf 3408201)) (node (node (lf 12013854883) (lf 1080990365681320038) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1053967664244621384) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857655943338) (lf 7231979448788838760480) (lf 130857655943338) (lf 130857655943338)) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 16107044875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 7822338320538517733428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486509076) (lf 9371981942711529554020) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114783927)) (node (node (lf 14026940557) (lf 119857237147676) (lf 14026940557) (lf 14026940557)) (node (lf 12550758555) (lf 954865381221662778) (lf 12550758555) (lf 12550758555)) (node (lf 69825498701915) (lf 7969930263337716285448) (lf 69825498701915) (lf 69825498701915)) (lf 3309861)) (node (node (lf 15944730714125) (lf 14228455508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 15369789605) (lf 7010456383720266088468) (lf 15369789605) (lf 15369789605)) (lf 3391829)) (node (node (lf 125906229469349) (lf 123156845821996) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465227) (lf 8412724216084984234060) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 7305793448880598712356) (lf 69826572574823) (lf 69826572574823)) (lf 3391869))) (node (node (node (lf 352267) (lf 1053958868151468043) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 8855401024664405458996) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 882798993707925546) (lf 119311441748167) (lf 119311441748167)) (lf 14093884496544365527102)) (node (node (lf 14161240211) (lf 8412634117704157593628) (lf 14161240211) (lf 14161240211)) (node (lf 1432213954964701238) (lf 8412679170193105797178) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 122610245099727) (lf 8781316788803793485836) (lf 122610245099727) (lf 122610245099727)) (lf 3211569)) (node (node (lf 6375858207) (lf 131952670539848) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1026932871938015304) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 8781415872393642328084) (lf 16577781959) (lf 16577781959)) (lf 3162463)) (node (node (lf 100616656707747) (lf 7896125292435443646508) (lf 100616656707747) (lf 100616656707747)) (node (lf 16040714443) (lf 8634040113371674230868) (lf 16040714443) (lf 16040714443)) (node (lf 1144046262788374734) (lf 7674701312056231444522) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 1026906486276390940)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 8855446056262632734764) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132506252353741) (lf 8486511197877514797142) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007699) (lf 8781532989073698357310) (lf 1007699) (lf 1007699))) (node (node (lf 7527046286980976582794) (lf 918826693429919772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 5682263782215928414216) (lf 14564384981) (lf 14564384981)) (lf 3260681)) (node (node (lf 1319061) (lf 9371999917527620468764) (lf 1319061) (lf 1319061)) (node (lf 14161584323) (lf 17046683720) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 8781370831999322030092) (lf 123710025113761) (lf 123710025113761)) (lf 3309887)) (node (node (lf 15100813457) (lf 1144031964371599446) (lf 15100813457) (lf 15100813457)) (node (lf 129206375243971) (lf 1008926169741606984) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 8191120065332397817882) (lf 1925227) (lf 1925227)) (lf 3506535))) (node (node (node (lf 2483134469) (lf 14362001419) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 128654940913716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 9371999951612480929882) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 8191327254005001420868) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 8264952078723155656732) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 8634103147273783115830) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 7305766411889671651336) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3375389)) (node (node (lf 120407194837147) (lf 1144013272673927220) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 126458199326806) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7969849200743446724620) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 8338730055520019054755) (lf 1144046258022760560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124496039062568972) (lf 1080990361923141704) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742821) (lf 7305793446681575456800) (lf 7315742821) (lf 7315742821)) (lf 3506545))) (node (node (node (lf 1122313) (lf 112159514787912) (lf 1122313) (lf 1122313)) (node (lf 167133284016144) (lf 9371864822732938641460) (lf 167133284016144) (lf 167133284016144)) (node (lf 118761551708308) (lf 855758703843328008) (lf 118761551708308) (lf 118761551708308)) (lf 2015448)) (node (node (lf 11879587985) (lf 128653330300956) (lf 11879587985) (lf 11879587985)) (node (lf 855786745484361882) (lf 1053944574500208698) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415)) (lf 3260711)) (node (node (lf 10805813403) (lf 15302197348) (lf 10805813403) (lf 10805813403)) (node (lf 98531217785703672605851654) (lf 131956697071716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 6051252713483388846100) (lf 56631493189671) (lf 56631493189671)) (lf 3539285)) (node (node (lf 125906229436549) (lf 131952938975276) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302214727) (lf 8486529206778466173004) (lf 5302214727) (lf 5302214727)) (node (lf 13503584177088541573198) (lf 8781623046772594769956) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3506557))) (node (node (node (lf 1400971) (lf 1080981567642140758) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 8486511179185817124916) (lf 12148170899) (lf 12148170899)) (node (lf 14564384967) (lf 999903578733396030) (lf 14564384967) (lf 14564384967)) (lf 140203773386943)) (node (node (lf 12147925139) (lf 8265105201110486532124) (lf 12147925139) (lf 12147925139)) (node (lf 105015911309471) (lf 8412724206189379584058) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699612319) (lf 6272586616372495335436) (lf 140202699612319) (lf 140202699612319)) (lf 3391797)) (node (node (lf 14966595743) (lf 1008918477992099916) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852101) (lf 1144026463994478664) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 8781505944386189901844) (lf 131407143526567) (lf 131407143526567)) (lf 3375457)) (node (node (lf 126455112851618) (lf 8855355984270085161004) (lf 126455112851618) (lf 126455112851618)) (node (lf 8781650092566125297862) (lf 8412724220483030745172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946257) (lf 7969930282029413957674) (lf 62129856946257) (lf 62129856946257)) (lf 1376395)))) (node (node (node (node (lf 1335435) (lf 963872580610506763) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 9371972904725949218860) (lf 129205167022243) (lf 129205167022243)) (node (lf 1080987069898670284) (lf 8634103164865969160278) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 111830139851395718072385586) (lf 8781541996272953114686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 253963) (lf 1026913084487008284) (lf 253963) (lf 253963)) (node (lf 34638307680295) (lf 954863182198407222) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777879) (lf 7305631303900850290696) (lf 1777879) (lf 1777879)) (lf 3244301)) (node (node (lf 1777825) (lf 963864889532268588) (lf 1777825) (lf 1777825)) (node (lf 15235342531) (lf 139651667968076) (lf 15235342531) (lf 15235342531)) (node (lf 123709957996704) (lf 8191102043237306908684) (lf 123709957996704) (lf 123709957996704)) (lf 3195205)) (node (node (lf 2885984291) (lf 1035951070872649824) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 1080983764853276744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 7969849208440028119066) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 11879686315) (lf 954862082686779444) (lf 11879686315) (lf 11879686315)) (node (lf 14698569923) (lf 9371972933313251541088) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 8191327255104513048646) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 117660227125306) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 8781505937789120135176) (lf 120410684874907) (lf 120410684874907)) (lf 3211553)) (node (node (lf 6862900449933387776138) (lf 102265856262202) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289221) (lf 125358956118106) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 7969885229540465754124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342667)) (node (node (lf 10773132750418740527108) (lf 8855247897879028072492) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 1144046255204073544) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 7969885240535582031904) (lf 7584194637) (lf 7584194637)) (lf 3473779))) (node (node (node (lf 1188989884648439812) (lf 123151745351691) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1080961228892078224) (lf 8412670159695316156468) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721043) (lf 855760903269236748) (lf 52232775721043) (lf 52232775721043)) (lf 1007675)) (node (node (lf 1204243) (lf 954848888547246108) (lf 1204243) (lf 1204243)) (node (lf 1482925) (lf 8412634134196832010298) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424395685918) (lf 6493920523659648335884) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195179)) (node (node (lf 10805813389) (lf 17047027838) (lf 10805813389) (lf 10805813389)) (node (lf 118211393151171) (lf 139653412798566) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219110) (lf 7305631310497920057364) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473751)) (node (node (lf 8412526037914533249156) (lf 963864884029227052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731143) (lf 8634112166567665778764) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 7674728331454972461094) (lf 140203907735787) (lf 140203907735787)) (lf 3408255))) (node (node (node (lf 80999653353768227677749252) (lf 1035951068926492768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 8634103146174271488052) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 936857582399258694) (lf 135804653068487) (lf 135804653068487)) (lf 140203706269886)) (node (node (lf 14295474325) (lf 8412697168098940895260) (lf 14295474325) (lf 14295474325)) (node (lf 105015844192414) (lf 8855464078357723643962) (lf 105015844192414) (lf 105015844192414)) (node (lf 9371954918371161129118) (lf 7453178237092054122508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178809)) (node (node (lf 1564831) (lf 963886879764824148) (lf 1564831) (lf 1564831)) (node (lf 12101460473106039095364) (lf 1026937269984591944) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407143297191) (lf 7969930269934786052116) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)) (node (node (lf 11342766245) (lf 8486457131592242069548) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395977) (lf 8855464092651374805076) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 7305793455477668479024) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 128654135877738))))) (node (node (node (node (node (lf 548869) (lf 12080021515) (lf 548869) (lf 548869)) (node (lf 11342749833) (lf 8855401020266358947884) (lf 11342749833) (lf 11342749833)) (node (lf 62127843385361) (lf 8855491114249139077204) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507191877809) (lf 7969930285327948841008) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552868493) (lf 1080990363735162982) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187605) (lf 9372026952319524274228) (lf 3557187605) (lf 3557187605)) (node (lf 1777753) (lf 5460866824533992112136) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 8634085118581622439964) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1597507) (lf 14362001480) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 6051252709085342334988) (lf 53332690018337) (lf 53332690018337)) (lf 3440955)) (node (node (lf 53328528777233) (lf 1080980470076670036) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291179273090748661770) (lf 981902372551442504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175128745) (lf 7010483408616565243930) (lf 16175128745) (lf 16175128745)) (lf 3457381))) (node (node (node (lf 873787397950750852) (lf 1144016568389681163) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1053944578863022218) (lf 8855274923874838855732) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8781623061066245931070) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 8043555121041219354652) (lf 1302673) (lf 1302673)) (node (lf 12819292327) (lf 7896161326730020814902) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 14563942537) (lf 98967321378868) (lf 14563942537) (lf 14563942537)) (node (lf 46734412161093) (lf 126458065109076) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 7305703363693911605260) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 12013838499) (lf 1053967668405420132) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1080987063388209224) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 8781650062872800903194) (lf 129207851638955) (lf 129207851638955)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1053941275965325364) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623812) (lf 9372026976508780085344) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023607) (lf 8781650096957661364312) (lf 2023607) (lf 2023607))) (node (node (lf 9731940489) (lf 112160655638556) (lf 9731940489) (lf 9731940489)) (node (lf 12819325083) (lf 128655343566906) (lf 12819325083) (lf 12819325083)) (node (lf 999919527894007962) (lf 7674737322161552801800) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178789)) (node (node (lf 1286173) (lf 1144016571208810554) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 125359358771296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 8781650055176219508748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369)) (node (node (lf 125906229436579) (lf 11543314476) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713499443340) (lf 8855392030659290234956) (lf 112713499443340) (lf 112713499443340)) (node (lf 1957999) (lf 7969849213937586257956) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 1138699) (lf 963886874261880843) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856315822162) (lf 891802894427799588) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 14093884496544902529118)) (node (node (lf 1466515) (lf 1080949679992668188) (lf 1466515) (lf 1466515)) (node (lf 69823216705591) (lf 8412670162993851039802) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 7674512144379207122956) (lf 123710025195679) (lf 123710025195679)) (lf 3457325)) (node (node (lf 6375612447) (lf 125355600674888) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575865442498) (lf 963882476215304264) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577847527) (lf 8191093040436098662420) (lf 16577847527) (lf 16577847527)) (lf 3440987)) (node (node (lf 1324114368157466630) (lf 1080958476085690412) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16040730831) (lf 8265105231896812109908) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485263) (lf 8191327237512327004198) (lf 140203773485263) (lf 140203773485263)) (lf 10469212171)))) (node (node (node (node (lf 548899) (lf 1144013269854748683) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 8412724198492798189612) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 8486484176279750525014) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 7674728344649111994430) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 837761900137103388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170901) (lf 117659958689846) (lf 12148170901) (lf 12148170901)) (node (lf 53332287332425) (lf 7305541231908302716936) (lf 53332287332425) (lf 53332287332425)) (lf 3178761)) (node (node (lf 12282224787) (lf 9371972895929856196636) (lf 12282224787) (lf 12282224787)) (node (lf 5570617411) (lf 15435874376) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457315872) (lf 7231844329804901122060) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162431)) (node (node (lf 15100813471) (lf 1026938374059753558) (lf 15100813471) (lf 15100813471)) (node (lf 120410416455883) (lf 1053959967663112264) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876137) (lf 7453223280784909303834) (lf 1876137) (lf 1876137)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 123157382692916) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839151171) (lf 8855464095949909688410) (lf 5839151171) (lf 5839151171)) (node (lf 958549) (lf 8781541999571487998020) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 9371720694350722990108) (lf 1695903) (lf 1695903)) (node (lf 20938407988) (lf 8412724203990356328502) (lf 20938407988) (lf 20938407988)) (node (lf 12765696389844703002650) (lf 7305703361494888349704) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195157)) (node (node (lf 50031738740763) (lf 1026919682362081332) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021381) (lf 119861129461846) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 7231979437793722482700) (lf 15369789635) (lf 15369789635)) (lf 3424585)) (node (node (lf 15235080355) (lf 1144040760464621670) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 1080989262411497544) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 7674701306558673305632) (lf 129207784521898) (lf 129207784521898)) (lf 3441009))) (node (node (node (lf 73735) (lf 17046683659) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 8412634130898297126964) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 8855491123045232099428) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975)) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276699) (lf 981886979388538938) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 8191291192222633558024) (lf 69825498701911) (lf 69825498701911)) (lf 3162407)) (node (node (lf 18143888187405) (lf 14362673238) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 139653010145376) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369543845) (lf 7231817312605183361044) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 125905424130181) (lf 125355869110316) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465223) (lf 8486511192379956658252) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 7969876235535350530084) (lf 69826438324327) (lf 69826438324327)) (lf 3416479))) (node (node (node (lf 614411) (lf 1080980468130512980) (lf 614411) (lf 614411)) (node (lf 12282405043) (lf 8412697181293080428596) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 882809988421550142) (lf 122610110881991) (lf 122610110881991)) (lf 140204310388959)) (node (node (lf 1220629) (lf 8855355975473992138780) (lf 1220629) (lf 1220629)) (node (lf 11732696719070832541726) (lf 8855401027962940342330) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202699612375) (lf 5903651734897633214476) (lf 140202699612375) (lf 140202699612375)) (lf 3244337)) (node (node (lf 10805829787) (lf 139649252048968) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 1035940071326974024) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 7674638249566820237332) (lf 16577781927) (lf 16577781927)) (lf 3277151)) (node (node (lf 127005875314855) (lf 8412634126500250615852) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966972615) (lf 9371909876321398472788) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262788341966) (lf 8781505956480817807402) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1053928081825431563)))) (node (node (node (node (lf 1335429) (lf 102259413696523) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 8486529189186280128556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556881) (lf 8634085150467459645526) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 7674737351848366751806) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 954855490448949276) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691405351) (lf 126456051843126) (lf 3691405351) (lf 3691405351)) (node (lf 14564384981) (lf 5903624711100845686792) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 1220745) (lf 11544100908) (lf 1220745) (lf 1220745)) (node (lf 15235326147) (lf 116561923440716) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 6125057699778824273932) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 1008894837821505680) (lf 1008926174573494362) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314784459) (lf 1026940568519524424) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930564976683) (lf 8781415875692177211418) (lf 59930564976683) (lf 59930564976683)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 14630469643) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 131953475846196) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 8781623064364780814404) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 8486313007608072929308) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115755) (lf 8855464076158700388406) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 7674701293364533772296) (lf 122610245066955) (lf 122610245066955)) (lf 3473693)) (node (node (lf 120407060603027) (lf 12215189558) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 128657222615126) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 8781505939988143390732) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531337228) (lf 1144040757645852744) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742797) (lf 7674728328156437577760) (lf 7315742797) (lf 7315742797)) (lf 3359091))) (node (node (node (lf 1188959098322862084) (lf 116553870278663) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132503030833297) (lf 7896161325630509187124) (lf 132503030833297) (lf 132503030833297)) (node (lf 117112082825364) (lf 882780302010253320) (lf 117112082825364) (lf 117112082825364)) (lf 1040507)) (node (node (lf 14027071633) (lf 131951865233436) (lf 14027071633) (lf 14027071633)) (node (lf 1532085) (lf 1080966172667084858) (lf 1532085) (lf 1532085)) (node (lf 69825364451359) (lf 6051198665889813790732) (lf 69825364451359) (lf 69825364451359)) (lf 3309863)) (node (node (lf 10537361557) (lf 15436415078) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821732469624815622) (lf 139653278580836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 6125039689778361270292) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989323) (lf 8634103159368411021388) (lf 6375989323) (lf 6375989323)) (node (lf 13503584177088541540430) (lf 7969849215037097885734) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3539325))) (node (node (node (lf 1663115) (lf 1144031961552699403) (lf 1663115) (lf 1663115)) (node (lf 12550856883) (lf 8634085131775761973300) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 891820486613844036) (lf 122609976631495) (lf 122609976631495)) (lf 140204243271902)) (node (node (lf 14295408787) (lf 8634040082585348653084) (lf 14295408787) (lf 14295408787)) (node (lf 140200551866551) (lf 8855446063959214129210) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194702) (lf 7010456379322219577356) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424565)) (node (node (lf 1302683) (lf 1026932876501614668) (lf 1302683) (lf 1302683)) (node (lf 44535120437257) (lf 963886874261880904) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 7969876226739257507860) (lf 127008828350631) (lf 127008828350631)) (lf 3408225)) (node (node (lf 126456052383911) (lf 9371864818334892130348) (lf 126456052383911) (lf 126456052383911)) (node (lf 1712209) (lf 8486511196778003169364) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 7969849220534656024624) (lf 62129856946225) (lf 62129856946225)) (lf 11275427912)))) (node (node (node (node (lf 1597579) (lf 981886979388424203) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 8634112148975479734316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229322190992) (lf 8855464093750886432854) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 7969930293024530235454) (lf 2023651) (lf 2023651))) (node (node (lf 647179) (lf 1035920283741765660) (lf 647179) (lf 647179)) (node (lf 65425170161703) (lf 1035927976699035702) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 7674566185375712411656) (lf 15101272277) (lf 15101272277)) (lf 3293453)) (node (node (lf 1777801) (lf 1008900885806055468) (lf 1777801) (lf 1777801)) (node (lf 14161633475) (lf 117661971955796) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 7010528436916257636364) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227973)) (node (node (lf 2886000675) (lf 1053965469382164576) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 1144034160575987784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609002) (lf 8191210137324945391642) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 15301640199) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 963869282075738164) (lf 11611234469) (lf 11611234469)) (node (lf 14698569875) (lf 8634112177562782056544) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 8781623065464292442182) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 837755297430192156) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 119859250413626) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489244874) (lf 7305793433487435923464) (lf 122060489244874) (lf 122060489244874)) (lf 3244321)) (node (node (lf 8043492070650799079562) (lf 954865386858905658) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311429) (lf 126458467762266) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 8191246158425383026700) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 10773348923200854310916) (lf 100067101294636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 7305676355290286866468) (lf 7584194605) (lf 7584194605)) (lf 3506547))) (node (node (node (lf 1188989885118226438) (lf 123154631229512) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 131953275011216) (lf 8486457135990288580660) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232775721031) (lf 882782501033508876) (lf 52232775721031) (lf 52232775721031)) (lf 1007725)) (node (node (lf 1812111379) (lf 963856087936204828) (lf 1812111379) (lf 1812111379)) (node (lf 1482909) (lf 8855355991966666555450) (lf 1482909) (lf 1482909)) (node (lf 105785658223678075989245982) (lf 7010429357724455305228) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244331)) (node (node (lf 720662262378037388) (lf 112161460944968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117661570228418) (lf 131957099724906) (lf 117661570228418) (lf 117661570228418)) (node (lf 13208400238163494748198) (lf 7674566191972782178324) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 1008900880974020652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 8855473095452583051340) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 7969876236634862157862) (lf 132507192090831) (lf 132507192090831)) (lf 3441023))) (node (node (node (lf 81000834017446539126980612) (lf 1053965465221333003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 8855464075059188760628) (lf 12550824083) (lf 12550824083)) (node (lf 14967038151) (lf 1071965570817966150) (lf 14967038151) (lf 14967038151)) (lf 1148553160883421374)) (node (node (lf 12147925125) (lf 8634058096983858167836) (lf 12147925125) (lf 12147925125)) (node (lf 139650796044470) (lf 9371999934020294885434) (lf 139650796044470) (lf 139650796044470)) (node (lf 9371954918370892693662) (lf 7674539165976971395084) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3277113)) (node (node (lf 1826975) (lf 981901278274338900) (lf 1826975) (lf 1826975)) (node (lf 12101460473106039078920) (lf 1035944469373550664) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805189808295) (lf 8781587009179482718228) (lf 135805189808295) (lf 135805189808295)) (lf 3514795)) (node (node (lf 97318121824393) (lf 8634031084182186917932) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843418185) (lf 9371972926716181774420) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171696) (lf 7674728336952530599984) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 11543085067))))) (node (node (node (node (node (lf 286731) (lf 981883680853491723) (lf 286731) (lf 286731)) (node (lf 11879653513) (lf 8412697176895033917484) (lf 11879653513) (lf 11879653513)) (node (lf 101553310987325458780586000) (lf 9371999948313946046548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16174948529) (lf 8781623053369664536624) (lf 16174948529) (lf 16174948529))) (node (node (lf 112710479093893) (lf 1144046255204073483) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 8633913996089433210934) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 5682227753418909384712) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 1499283) (lf 8486529180390187106332) (lf 1499283) (lf 1499283)) (node (lf 4765294659) (lf 14630469704) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 6125039685380314759180) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)) (node (node (lf 1297054836638056464) (lf 1144030864859971668) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 99740291233317385855918090) (lf 1008923970718318664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1892521) (lf 7231844337501482516506) (lf 1892521) (lf 1892521)) (lf 3506533))) (node (node (node (lf 1089541) (lf 589835) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 12080185396) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 9372026971011221946454) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7674737355146901635140) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 8412490002516081475612) (lf 1695889) (lf 1695889)) (node (lf 16577454263) (lf 8486457137089800208438) (lf 16577454263) (lf 16577454263)) (node (lf 52232909840411) (lf 7674611221371986198536) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 118757994430600) (lf 954862088324022324) (lf 118757994430600) (lf 118757994430600)) (node (lf 55530505183301) (lf 128657088397396) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 7674638245168773726220) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 15235063971) (lf 1080989266169692260) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1144037459110920264) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139978) (lf 7010528447911373914144) (lf 130857656139978) (lf 130857656139978)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 15704612970) (lf 13221666949) (lf 13221666949)) (node (lf 11879686285) (lf 1080962874132201524) (lf 11879686285) (lf 11879686285)) (node (lf 12544308436063486623764) (lf 8634112179761805312100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114783975)) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (node (lf 12550824107) (lf 131953878499386) (lf 12550824107) (lf 12550824107)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 18143888236565) (lf 1376328) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276495052932) (lf 126458870415456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134604257418382180388) (lf 6051225691885624573972) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342673)) (node (node (lf 125905692598437) (lf 116559775957036) (lf 125905692598437) (lf 125905692598437)) (node (lf 114362968211596) (lf 9371900864724097204300) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856929895) (lf 8191210142822503530532) (lf 62129856929895) (lf 62129856929895)) (lf 3219847))) (node (node (node (lf 106507) (lf 1008922874092453972) (lf 106507) (lf 106507)) (node (lf 3557187619) (lf 8412679166894570913844) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557713788998) (lf 936839990213214246) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 14093884496544902529086)) (node (node (lf 1728659) (lf 1144000075715379228) (lf 1728659) (lf 1728659)) (node (lf 69823216672799) (lf 8634031091878768312378) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862871) (lf 7969660049559096819724) (lf 140202833862871) (lf 140202833862871)) (lf 3522861)) (node (node (lf 4228112411) (lf 126455112319048) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 981896874993221704) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 6494019607249497178132) (lf 16040911047) (lf 16040911047)) (lf 3473755)) (node (node (lf 1324114369164140550) (lf 1144008871808401452) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13893198023) (lf 8412679184486756958292) (lf 13893198023) (lf 13893198023)) (node (lf 1144046262788374758) (lf 7305703380186586021930) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 10470121500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520700901422022666) (lf 8486511174787770613804) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 132505178595533) (lf 8855419057754612645974) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 7969876249829001691198) (lf 974931) (lf 974931))) (node (node (lf 7526974222789667537028) (lf 11275567132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148056213) (lf 119858981978166) (lf 12148056213) (lf 12148056213)) (node (lf 1549291054346977352) (lf 7674476113383164837896) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3211529)) (node (node (lf 14429905043) (lf 8634112140179386712092) (lf 14429905043) (lf 14429905043)) (node (lf 13356277955) (lf 15704342600) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 7305631306099873546252) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244351)) (node (node (lf 10805813393) (lf 1053959971824025686) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 1080981565829988424) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974441) (lf 7453250302382673575962) (lf 1974441) (lf 1974441)) (lf 3424615))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 125356405981236) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 9371972930014716657754) (lf 5839151123) (lf 5839151123)) (node (lf 958517) (lf 7969930296323065118788) (lf 958517) (lf 958517))) (node (node (lf 113260302041226) (lf 810733699665920028) (lf 113260302041226) (lf 113260302041226)) (node (lf 2555958) (lf 8855446061760190873654) (lf 2555958) (lf 2555958)) (node (lf 12765696389844702937114) (lf 7674638242969750470664) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 1035926881616838708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 123159664394326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 7305766414088694906892) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 12013887651) (lf 1080992564704575594) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531386436) (lf 1144039658134208584) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1071985919098699946) (lf 7969849211738563002400) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457393))) (node (node (node (lf 319495) (lf 112155286896647) (lf 319495) (lf 319495)) (node (lf 167129056116752) (lf 8633995059783214399540) (lf 167129056116752) (lf 167129056116752)) (node (lf 117112149942421) (lf 9371999957110039068772) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943)) (node (node (lf 11879456905) (lf 125354795368476) (lf 11879456905) (lf 11879456905)) (node (lf 105015911211163) (lf 1026922976333332538) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 8191327221019652587528) (lf 53332690001951) (lf 53332690001951)) (lf 3211559)) (node (node (lf 1279038238836817932) (lf 14631108698) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687899719) (lf 126459138850916) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 7305604288900155785236) (lf 125909249589412) (lf 125909249589412)) (lf 3473749)) (node (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 6376005711) (lf 8855446073854818779212) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 7969885242734605287460) (lf 69826438324303) (lf 69826438324303)) (lf 3441021))) (node (node (node (lf 1155211) (lf 1008923973604081750) (lf 1155211) (lf 1155211)) (node (lf 12550840499) (lf 8634058110177997701172) (lf 12550840499) (lf 12550840499)) (node (lf 14967054551) (lf 936853183950094398) (lf 14967054551) (lf 14967054551)) (lf 140204310388927)) (node (node (lf 46732801187861) (lf 8412670146501176623132) (lf 46732801187861) (lf 46732801187861)) (node (lf 1432213954964668446) (lf 9371909862027747311674) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 122610245099679) (lf 6051225687487578062860) (lf 122610245099679) (lf 122610245099679)) (lf 3260721)) (node (node (lf 1319071) (lf 954875282463555660) (lf 1319071) (lf 1319071)) (node (lf 44535120453641) (lf 1053954470104891464) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 8781442893991406600212) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 127005875298467) (lf 8486421102795223040044) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 8265123246295321624660) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983758) (lf 7674728333653995716650) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1376263)))) (node (node (node (node (lf 1597573) (lf 102263910105146) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 8634103141776224976940) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178579089) (lf 8855446079352376918102) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 7969885257028256448574) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 963862689703706652) (lf 139275) (lf 139275)) (node (lf 4228309031) (lf 131953610063926) (lf 4228309031) (lf 4228309031)) (node (lf 15101272279) (lf 5903651732698609958920) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 1777813) (lf 94569274867756) (lf 1777813) (lf 1777813)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062288) (lf 7305649320498383061004) (lf 123709958062288) (lf 123709958062288)) (lf 3547567)) (node (node (lf 1335331) (lf 1080983768611553370) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 1035947767908483144) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 8191147086930162090010) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 14630871130) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 139650057355316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 8634103170363527299168) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 7969930297422576746566) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 9371756723147742019612) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 12482838586) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 7969849198544423469064) (lf 122610245066907) (lf 122610245066907)) (lf 3490077)) (node (node (lf 120409073901723) (lf 1144014372185554998) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182403) (lf 131955757547606) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 7305793435686459179020) (lf 15772442819) (lf 15772442819)) (lf 3244363)) (node (node (lf 55528894275619) (lf 8412526040109193527340) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082885) (lf 1080992560946430024) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 7969876233336327274528) (lf 7315742765) (lf 7315742765)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 116553870278667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318323159184) (lf 8043735278220454035508) (lf 97318323159184) (lf 97318323159184)) (node (lf 118761551593620) (lf 666609718516678668) (lf 118761551593620) (lf 118761551593620)) (lf 1007723)) (node (node (lf 14027202705) (lf 139648446742556) (lf 14027202705) (lf 14027202705)) (node (lf 1532077) (lf 1144016568389795898) (lf 1532077) (lf 1532077)) (node (lf 105784551419033653416149022) (lf 6124985642184786214924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326247)) (node (node (lf 10537361549) (lf 15704850538) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821735768226848774) (lf 128658296356966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 7010483405318030360596) (lf 65427854647335) (lf 65427854647335)) (lf 3408215)) (node (node (lf 8412526040113757855906) (lf 918828887084433452) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731147) (lf 8855464088253328293964) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538450182222) (lf 8191210143922015158310) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3359103))) (node (node (node (lf 1155085) (lf 1053962166686400523) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 8855446060660679245876) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 936856482887630916) (lf 14967038163) (lf 14967038163)) (lf 140204243271870)) (node (node (lf 117110136283283) (lf 8855401011470265925660) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866527) (lf 8486529196882861523002) (lf 140200551866527) (lf 140200551866527)) (node (lf 8265145767599913156766) (lf 7231817308207136849932) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3506485)) (node (node (lf 12819095707) (lf 1053954474265886796) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 981901273039798344) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 7969885233938512265236) (lf 135805726941383) (lf 135805726941383)) (lf 3440993)) (node (node (lf 126456052375714) (lf 7896161321232462676012) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750412361) (lf 8634085149367948017748) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 8191210149419573297200) (lf 62129856716849) (lf 62129856716849)) (lf 125355600994404)))) (node (node (node (node (lf 1335443) (lf 1026922976333217803) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 8855473077860397006892) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080978823360118928) (lf 9371972927815693402198) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 8191291221909447508030) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 1053934682251280412) (lf 647199) (lf 647199)) (node (lf 105015642841255) (lf 1080963973643829302) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 7305649318299359805448) (lf 15101272277) (lf 15101272277)) (lf 3162383)) (node (node (lf 10805747849) (lf 1035922483570327596) (lf 10805747849) (lf 10805747849)) (node (lf 15235375299) (lf 119860995244116) (lf 15235375299) (lf 15235375299)) (node (lf 123709555343520) (lf 7305676342096147333132) (lf 123709555343520) (lf 123709555343520)) (lf 3162439)) (node (node (lf 6644129827) (lf 1080987067146436704) (lf 6644129827) (lf 6644129827)) (node (lf 8634058124478226456714) (lf 1026943867054456904) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 7969885237237047148570) (lf 131407411962059) (lf 131407411962059)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 15301640203) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 1008905279020531764) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043744303020015894674) (lf 8855473106447699329120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089207) (lf 8781650087062056714310) (lf 2089207) (lf 2089207))) (node (node (lf 3288604689) (lf 8855274910680699322396) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 123157785346106) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244826) (lf 7674728314962298044424) (lf 122060489244826) (lf 122060489244826)) (lf 3277089)) (node (node (lf 8043618172539944263818) (lf 1008908582387449914) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377182341) (lf 128657491050586) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382426180) (lf 7969930265536739541004) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490125)) (node (node (lf 99517145063587) (lf 7822239236948668891180) (lf 99517145063587) (lf 99517145063587)) (node (lf 114362968260804) (lf 8412670172889455689804) (lf 114362968260804) (lf 114362968260804)) (node (lf 7315693645) (lf 7305703376888051138596) (lf 7315693645) (lf 7315693645)) (lf 3539315))) (node (node (node (lf 11342520453) (lf 128652189450312) (lf 11342520453) (lf 11342520453)) (node (lf 131953274978448) (lf 8634031088580233429044) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232641470535) (lf 882786899080019988) (lf 52232641470535) (lf 52232641470535)) (lf 208915397509228)) (node (node (lf 10109185075051814354963) (lf 1026906483658915868) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 1417373) (lf 9371864826031473524794) (lf 1417373) (lf 1417373)) (node (lf 123710025195735) (lf 7231790286609372577804) (lf 123710025195735) (lf 123710025195735)) (lf 3260715)) (node (node (lf 1302559) (lf 116559507521608) (lf 1302559) (lf 1302559)) (node (lf 126457663250626) (lf 139653681234026) (lf 126457663250626) (lf 126457663250626)) (node (lf 16040911075) (lf 7231862348601457147924) (lf 16040911075) (lf 16040911075)) (lf 3277145)) (node (node (lf 8412526040113757855876) (lf 1026915279751938092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027448523) (lf 8855491109851092566092) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735783) (lf 7674737338654227218470) (lf 140203907735783) (lf 140203907735783)) (lf 3473791))) (node (node (node (lf 95117487743109) (lf 1080987063388209163) (lf 95117487743109) (lf 95117487743109)) (node (lf 6863008549520194945170) (lf 9371972909123995729972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716439) (lf 972891876573773904) (lf 16577716439) (lf 16577716439)) (lf 3162371)) (node (node (lf 14295408773) (lf 8855419025868775440412) (lf 14295408773) (lf 14295408773)) (node (lf 139650796044446) (lf 9372026955618059157562) (lf 139650796044446) (lf 139650796044446)) (node (lf 9371950412022486253726) (lf 7969687071156861091852) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309881)) (node (node (lf 14966841503) (lf 1008922876038611028) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1053958868151468104) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 6051252716781923729434) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 11879653543) (lf 9371900847131911159852) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 8634112170965712289876) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792527724592) (lf 7969876242132420296752) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 11543863340))))))
set_option maxRecDepth 524288 in
private def p26586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf2397c7b10e5d1e163d887848d071f6434147958fb21e523c5c7d90f151c5638a87a68ee31c543b847478e2a1d1a3b7c76f0f491bfe3b786fe8d971dbc365476d8f461db23afc7a30ebd1bf63d186fc8d7f1e8c35f400f8f8e003a38dc7c70e351b1e3e386c68cbf1f5432f47cb8fa6197a3e4c7cb0cbd1efe3e4865e8f7b1f4432f47bb8f9e197a30dc7bf0c351ed63de861a8d571eec30d46838f6a186a06fc6ab01bd003e341800e8cff19fc0074f13817201347894f5b856e059c1744ed3809e3b4a786c6591e1919a632a86688927190c249471980e61c62747c0731d1d39e606a8e78873701d41cd409580de0252048c06f01210e7603a839c874301d41d0422580e6089210ec0730439087e039821e9cb301cc72c422380e6088a047c06f011d0236037808c812701bc0494e5180e2394209ec071027904ee038813a828301c40a04e83862e3a0a7acc0d11ce53c4e78980548db31b641084f578a6e0092372c7b10dc91b3636687c50df60aba7aac0bf049d1ac603481310d6208527a9c4fb09fa1b7e21c84c28d631b7c3584f5181aa107a389c76f0e251cee38a873a8e47008400983468db71b6c10a44a98952396a352c04f0e45028635280a09e9f033c00a8f469e9b035c1f080ae9e97035c7a4c3e3015d3d1e10380629e8b01347664f438bee10227a0c71f0d193a2e0268e8a9e7f0c2c7964f3d809a015400181e29d973b2c05047358f8e1cd279dc073015d0e7e03a839e8e470a5c0f4425584aa02ba351c66309b91a7e050869f0d461f143e0868d0e46015c0028350874701d41d14e6f9cde102a79cc9ab135e17344d94f378b8e2ee279ac0a704bd3a2e1298e8b1da53cc61e5804d06163cc2799c04d1e630dbc1a9405980b20282797c74108110166351869100b11aa635480a09e5b165c1c44685809a1a12795c69f01413ca60ef81e48f6f1f343db861a9e4f181c12f4f25809a00b402a4f238d221bb2790c50708153b2e76581e69e3f198c17747118f461c4278ec60704b51aee05086bb03153c6e11382568dc31dbc3704f1982f60aaa38ec7c10e391ca638a87289e2f180c12f46a18d42028278ac0c904ad3c4e77f81869e23029412b4f0f8d221a6a107c2b7041d3c3621584c909593c2e035820e9e131f6c381c7cd0e051b7e3d186de8d3b1b843b7869c9e0f032412282569dd701bc06482451dd51a1e34387469e0b1f6c3b1c7cd0ec51a9e35380a09d131d743be87e08e971f343a546d98db23a2412746698c6a13343344f0384d60b9415e4159818e056276ec3e5015d1b5606286d48db7028476e86da9e031f1436c46d18f821b4277fc6bd0d231f0434847018fb21c0277ec0ad06051bae36d86eb04a13bee76782509cb7186c32f8e5b0f693be633487d78cbe396c3eb4ef79caa1dfa77ac5411db3186c76c877e9dd701040464ee38f8e1b6a765cee30da1241e0278eea915302dc11982508dab01bc01b808c8d1322a445a81b9120d1a1e05086890d511a0636686d50d021a1c34687271d953bce35180a08d0b028434f86a30d021a1434687231d973b2c02c4ef1860e02841a986a31ddf1f043914eed8daa1dbc3934eeb833a0792739c03b1ce53ba603d824f0d331a64375c7c70dd53b9e03a83df015d3b9605f8ed09dc71f0435146f18d0e1bc2765c00506a5056603781591d953b3602a80a11d9a1a32770c7a30d611ab635686cc9dbf1f14366471f8f8a1c7a357c0a10d5e3b763e386a09db7061c05086bb9d9a1ae209fc071027d1ab63e2868c81e3061c07886bb0f8e1ab276cc7d90f69088603982209d0301d47404ed78d0e1b5276ac7db0f2f1f343cb41df8daa028434386a683af075c00a81de828701c40a14ed3833a078a0a1c0e302853b461278ecf81421ba4766c7c50d3d3b2e01f808c9d9306840f847af834207ca345c68b0f5d3b1e01e8e689d8b0fd41df4ec380e2050a760c3ed09fd3afe1f685169d7b177c33b44938926194a75dc1ab035a18a275cc083078d1bce3e686f29d6f163c12b4eb58c720d3c2314eb38c8a194a758c6370cd13abe2858ead8e961f343ba4eab81f6114a754c6550cd11ee63dc861a9d4f105c304474d8f861d323b0c7610fb21aca752c63f0ced3a8e3a48ea18fb21d8274fc0d304ad3a762318e9b8e921d563ec87548deb1f0c37a4e99803e008429d47198362087a197c32f001e1c643e2867e9d2f0e541df4e958caa19942fd84238fae1f643d4441b8836029c2114e938c5a122421384449d23004c01083429a7334e41198dfe9d1f068c11e821c9cdb0c5c7364e8d80ea0f9c18b83a29d171b34744c7c50dd11c363e2870c9d0f02ac0124e858c56151c0d3c65f0f061f0c3e741a5834a069c3144e8387ce0d72740c3e9074539fe1f880ae9cfb05cc27b476b8f8a1daa73dc63f0ca539e62898e7787c6108273ac6410ca539ce10280629ce3034c12e4e6f8e3e1f143a04e6d80ea0f9c1cd4e6580ea0c447324e6b87c213e6187835e89eb13e405684f49cd303440314e6787c20d7a732c3b707be0e6a731c3e106b939860e981c50049397e32c83810b6a12ac72ec65f0ec2396e3ec87c89cb306a410e47818f9a1e0272bc659070212c272ac7d90fad394e25186529ca303ac09e4e4f886a10dc0124e4d835207da725c659099210ac2554e4989160fec723c34f06f5) (q (ReplayFast.packedGroup 6 0x342e8448d570296342a67accf51b091bfe37f8694a12310841e1508f9b3636bc0a48d3299fb05340a38cfc8f471e8c3ee508d80ea01bc1e1508ba01211126a5c7810f3a18442a04cf59a96053467a5089828e052466e50878c86421624d8652a10706a40f941f9834207e40f9496f930225bc193895e8c1b183430a84629f1716dc1068f8aa10306bc0d88628a0ff01ac353507d834207ec0f9507ba0420b7c047467f809e066433f507987ae0c2c2aa8358a0ef40d41d1507580da0f543be41bb833206ea839c50309b541c63198666a0df05c4057506d81a641ae0b980aea0d30fbc1b150678c0e0f8420f506583460872831c5b9208d41861d483a719bd3d067a083509e0b3c14256505f81aa031c6724f0f879a0dbc7a083568dc71c54371407b9e1e01ea82ec77b0f95416e02480248a6714cc3278628a0b3029c33985eaa0af066c1148210a0ab17dc129505382ea038c088505188da413e1f68362a0570f9c815504d82ee0b3c17d504b8ed21f843b3879b0b92166c3068664a09308342e48deca08f148c2a05045884e121c22350438ab641063c5877ea07f148c3415039884e40e277ac5231de940f6286903b8ef61f8281cc4870cd2111c3a687dca06f128c28c5035887212fa819c43308a140c631587bca05f127480e502d87e217b2815c31706bd40a622890278c3e194a1a4c7830f310d061a08017069140961dc841aa0471ef434585fea043032c04843bb80860eec1888342a03f190c329501d8866114a80dc74b0f0214fc30a84448967134c25950198866115280bc1cb052140562188452a02709b41485011872a130a807c3390a9d4036209851ea017111c804c7510f95401e29585a6a00b0e5425e50038e961334800c7750a153ffe1918450895f132c2574ffd848a0f1a3b2c4290eca1d3422343b187fe16ec1d84ffb8a5e14b40124ff98c3a153a7fbc0ef029d3fd619183be9fe708642d44ff18f7e099438082be9fdf099415f4fed885212c27f5c04f0e4e3bbc76b8ef3000e07927f4c06d07ae1df27f3c55b1fcb1e443554fe38086023a178c2b705e13f861cf83a306220f1a693c0bd016602ec6934f4982e603547a44fdf829a01ea7eec5310b4d3f6e017836b1fb30d4c7a0cf4100ad3f5e30283e50bd113ae2758fd5887212f27e9c17501c604ea7e8c4b71ca13c761018f1c9f9f180c12e4fcd819e00f47a34fcb82c63c4a7e4c54d06893f1e21c84df09793f16088846f024d3f0e09d813f01d612f2375c22903361baa7abc68d00ad15de29c8f568ae315c42bb86289f830c6c18c86289f7f1ca41a846db80d60adc36d4fbd862a0d0a7ddc5e10ce93ee60cc8f250d5a078a7dbc3ef06bd3ed606b8f269f670fb41b24fb18d2e1d1c2054faf8bca19d27d6c01100c53eae2ed85aa9f530b6417f4f2b833a01ac0278ef30d4e1b443708f2a9f4f180c2f64fa5816600a402a4fa387a23bca7d0c4a502613e7e0bf82fa9f3b05fc73f4f9b8bda17ac29885ac9f3317740574f978e2a1b5a070c0e102213e5601580549f2705ec76e4f918aa20d7a7b4cf691da53e3e01d80629f1b0c541a34f8b9ee20aea7bdc3f11ef53dfe1f68f7e9f130c3c1ae4f87854e0a843144f8187da3e027c2c52b0b593e0e0bd80ae9f0311f41b14f7f861e3dca7bec3ed06b93dee33985ec9ef3152c3144f7784ca0aea7bac5f10b213dce23e835c9ee31c043df4f6f86f201727b6c1a503b13cbe3be8f2e9ed702fc0c34f6985260bea7b3c5ad0a5614e40ee4f65833a3b7c7808f2b83c63cac10a4f63834a07727b0c69100ad3d7e32486748dd71bac1084f5d82b6023279fc67306013cf63ae87b49e673a842554f2d818a018a795c2931e530acc17d4f218d220172781c54d0f9f0c3c1a346d9845601ac3e780030db13be6035822903361b6218ac315062618a2776c69100a9139e32484e70ce93ba63eb86649d971f2c758c77b0a151f6605b803304661f3a3eaced70d2a01523e9c6fd055d1f4677683528f9f019c77447cd809e3ca23e4c04f1d951f1e32a8ef88f8b02e479e468180a21a02107c06b041d1f0e1e78f208f8301b479647b980da3cfa351c3dd0d451ec61e68f328f4f196c78147a58caa3ac202ac04d00a9016e026805a80af013402b405d809a01722cec6570b39166e32b859a8967196425944af8cb212ba255c6590955150e31585428a8b18ac2a241e3809e078a03ec06700f9084e0358212842301ac108412f80d204ba098c06902610d56028835486a701441a9407b80ce01ea1c2c06d07090d46028835086b301441ac435780a20d5a0f4c04f03d1079602781e483cf013c0f3438380da0e0a1c3c06d070d0a263178288889718b422544498c5a1122223c62d088d08560358214871301b41c446658caa199215dc65b057512c632c84b0895b196425642bf8cb60afa15ec65b0579111631684448ccf1954333466b8caa19aa2a3c62b0a8d14fe315853e8a8318ac2a047a38f861ee23c7c7c30f1d1d663e187588e5b1f0c39647838f861e0a3cec7cd0f911b263e086c88efb1f14795467f8f8a19fa399c7c50f391c5e3e2873281bf1c5c06f470b8e2e1c2a37cc7170df11b9e38b86e68ef71df43bd47698efa1da23aec77d0eb91d463be87508e7f1df439f47318efa1cc235bc77d0d6d1e6e3d8879a8f231ec43c8473d8f62) (ReplayFast.packedGroup 6 0x1fb443587611fd9473603380691a0633e42c0858d00d2019c42290830aaa33c28e5c3df08414726320857ea38f19342bf51c587be145a8e1c4d30955470631a84d30f8d46fe1d183df078d46f60568300a377133460551b9862246d28dbc7990f06412a8dac4a108a146ce0778ea2a36305dc17f50018ec640020edc01703b546be00f8ec2a35b0c7c1d151a785ea469a8d5c7690fc219928d4c51707ea17ea8d3c64b0cf946963a88786a347191c2bf460f94ae183c52f51a18932120a8cfc6230c3a120a8cec17501c604f2751ce4b1d4641128cdc0d5084146661948bb8a32f1214241460f8c1e298a8cac7510891464e29185b921291d962468765218d464672e90c68ecf1d9c8634e3f89a638fa8c7c6330b961992307ca610c1e29628c6d0c7173135f66be8c04a317035c12f4e3f869e38fa6bec5cb17fd17d62fc85f51af946262e485cd1765461e2e485cd187d46162e485cd18012f8e26584cd17c5431e21490c6a307111423183670a15460631f8fba9fc3104c7f047618ec23fda8bfc5650bdd45f61f58608a2f7171c6015179869e15628bbc0ef208945d61948e92a28345045db5173890a194a81fc639207d45c62468487171945be19e81d10a9d41c62e59070a2db0d1c1e34be797ce122c5bd4beb89162faa8b5c48d090e2c128b4c48d090e28f28b3c1a90449459631f8678a2c705b40ca51618b6216cc61c4ff18cb63fc28afc6550cae2a0a87ac0bd21e93f260248fc89f8b05f47e246db82ce1b6a88dc633223543960619054a0e70f3c8394f0f817a3c3a36cc0b70db13a2e05d8e8a80fb00cc03e460f8b92183a868c16921c9419e2d990d0a06f064481b41bb805a06ea7efc0d720cd3c7606b8f1c806300c47ef44b3885612ca3e1c0c10f8544f605f82528f830f5c3e047b987a61ee2351c16b0d4544de024913ca25b0f2c89b44fb82f213ea890c179224143162d890c49e7f05fc79f507b819641ea7a3c0cf1e8d3f462aa884481d705e40754f2d8ac644b26f8c0371e5937be0bc8fd08e33168438c4ca79be237bc1b58ca6a2bb0e7c1ce8433062211528adc5550d013fbe034806b1fdd45661ff850aa2af06e411b515584ea0aaa8a9c7ab0bf93d7600f801303b53d0634f800100123d02063c0c71eb945462dc853e9fb33f640f4514f81761a028a6c68d1dbe079a3eac7d503cd3f2e0158fcaa2970384093514984523d528a3c3eb0b4617a2340cfd90d0145160ce81e8a28713b481a4045808a04125efd14317be16ec2dc8bd497bf450c62685bf17bd450e2d885b50b662f5a79bd1411e6e2ed28a0c5cb0b922ec2875c32b0652257203dc02900f53b0623a8ec081d703ac875513f8332078a89ec203047215340d181d8a27710cc25f51398c520c5429a8024a26f0c241d38382a26b159c7db51338352087a059c2970f9101ee059807b00a912ee07584bb1d85226e05c805489f70fa425c84fa911714dc1c985a69113222444d81b9111544c60bd8300a25f06840fb50438a46418c2e59042a25b187431181ff1d7607ca895c043011944a62df853e8d9315540f2469b8d361b240de512788521112892c1990f99448e25284f6a24312e409e511f85863a3a83fcf0b0dc241fa88ec43f0c51327619484891c51326e31185a89933326464e8367193501f6119807ca237172c2ac5119833a1f32306c60d0ab1445e6d9836f1b693626291853e992f00241ac4c95992a36240a58d0e992b05340a38cf899270e542d34c899912325464281491925322688b8c890296325a88bc14d028e321a88ac1b90b82151a889c2870a853f6600680031fb142ee13185b721751c6e017805706621c6c3475111884e3ad2887c42708893f6e1838fdaa21b1bfc02d510b9d523ac675887e09d37119474d8444a213076c16d81d89e7b18e479e8eb4a20f109c882ceb50a161d543b95103802a07c2880c00500ad43fe0b182e88d031a040f250fd8c46189c0d950fb844a0b5c10f50f9860e0da41a850f78332079287ac40721e73d843a2471d8e3a1cda878ce8706bd43be2b7907ca1db0c441cd4edb82c63b6a875c4b71d8543a675d81f0a1cf0b6404650e5894e04c2871c31f0c5143861c684eaa1bf022c1e150dd87d6167c18f839ca1b71ef43cd859aa1b31c243b484ac8ecf1e6c3b350d783e6006c05750d58bbe434e32386749dab16fc76a50d18652412e292853e9dab0c9c29f460f8b62132c82586150c1e166c76a8664a097132c2d8904b218d110630a84410a89433e7478f84a19b0e541e250cb8e7e1e1a864c7bd0e7a0ed2863c4cb095543162e385270b35430e29e8590a1831e0c3d650bf8942194a85ec79d0c26111a85dc63b0a4e396a75ec6471d7942e6316826b05ca355a85bc3fd0bf542d6291862b1cb542ce03a8071098142c605580a30c021082857c3ff1d95417682e850c892f125c80f46679caa199a80ac07500e63e14037801d00224052856c2e5209142ae3da90a98ea21112853c34508a940561a383c48923124480a50a59aa6052466a50a380ea01bc20983c2a14301d403884e30981427e03a8071213d1d4e37c8752a13f10cc261449588621254229509d8abe18a284dc019015242668438110a12f1ef434585faa12b1ef4849c7850a7d42263eb86669f1710e427684c49b0b01d40398faa9aaf196c7c54cf599ea))) (q (q (ReplayFast.packedGroup 6 0x10cc25f88ad0c7e29a2456c2d70b1219ec2c188ac834f069c82548ad915a16241bf8a2f0c56476c40448ad8b06003c31786570f7a1e6c3dd87830866162445648b1899a2cca456c37f236a0c8c8258b5523de2d3a455c03f01920232453c4d3182119ee2d98a4e8c93127c28b4269864603b422a400f801e2c9c2c4867b05ae291400786490b060dfc13485c50c5e202459142699d6e09a4317865706fe229c8c185b723fa1efa453c62f13fd19ee2c1800f148a192416b8eb714b616cc315837f14ba19ec13485c514f119ee315837f23aa298a0eac2750c8a18a2063c27505a5003e0ea800f0c923a341bf863f2302031c1d1867b05b228cc5a48b3f166a46cc46941d583aa031e32480c6914b099c82548898652419c133d0a90f0d0756133864903a9099e00786491d1a0dfc16b863f23020b6433a83a30b8a19ec13392028ecf06e448a42678c5a202446780ef04cd19ee18e876684d30e8c18880750cf60bdc05784170c1203241e34267968a2cc47518b3a801f192400780c784ce0b5c063400f8b121924134800f06fe0b5c44482d90caa18b448288fd1156242486385c11cb9222616c89128ecf126c241476586560ca45b747618b822742390c48d06521112134c00f0c920b5c2c4826904ce031a134c2d906fe1d942d987670e4214942d9862d0b1e222448185410efe09a43b047218c5a1c823b3c8b3116e22c43b388b48ecb195c3168901121a23ec53388a684cf0f7c1334761914a47c447d4721921a47c445641d585ae07522c5c5b70f9512662149034850b0a1472d400f8c920b5c0ea800e865b0a2430b854084d33a84863426788260e7a007c14509320dfc324876105ae18b42c580ef1372195475b83a3073e008c010801706220774082800f08262d443b285c103721efc6af8ea1065246345d1400f9d6e0e8c18883050caa03bc746837f018e2d443b2862d0b8206e43dd8d631ac2357c6b286f50e9a0f3c028832d051218641348267088e003c22e872121f11d960778a0b14221d944f140c79d6e031c1cf49b98c5a30cc6278a230cb206e42e087bb0dea1d348cc91d88b1718b41bf8a6f22be2a0c53d89b9137e17043df8ea1218e162c53a449985ae19240ea8a4505ae126432489e70b16281a063c51b1d6e0e8c0638fe0940f03bc316837f140e20242e691f106fe160c4f08a0f0eca2822503c6570c5a0dfc50385b70f7e1e548f78583185630d43b28ba8940f281c506876513bd299e2db919093cf291416b849901de19244f38a670b173adc2c549e78c5a195c2d987bb0f0621dc83381b913cd299e32b862d1d1a0dfc6178a1b18763adc21485b71d460e8c3dd8c1f063a1d343219197088d293e2db89cc948b19241cf89b785ae3ada2c5c3a31fc2104c28d80c7802e031a24cc6570c5a12642d991fa8933195c316864906fe291416b858b0f7e3a840ea8a6d14fe10a486384ab14e2134c2098a670932145a2c5c9b703ab07542c583a2948b195c316837f0742291416b81d523d1291616b91ec937f457c5274799a3ae1e1a37bc4cd0cc9192616b8a45240e171437b8649164e474c86a837f137e271c5928b03163a16dc293863b0f3126fe1bf89bf154e2a9454d85b70a4e18e43ccc34f0b361e643c78558a177187c33c46f78b121bda324c649228629a616286788def291416c86f711a6481c2e282d906fe18b440488ce8def291416b920506fe42ec077862d21aa2d4431f89d116ae17040dc852314d2436c37b50bb8c5a481c2e291d321aa459416284bf084a195c40489cd169e42ec549468384c618ec34152078cf619d430f82c5097d481651992038c5a43541bf863f0cea17144db8a79901229e24dbc5b30b6e26da522c589148947f63ca91ef1649291652282d714522c9c59189c723e718bc8f8518393f247544fd508b8ef61d743a88635084e13348c14a458b12291245ad1ef0b0622d281ac62d2115240e29285b30b061504481877f0f2a47ba522ca450b1e255a534c2890c32194c2428447234a1502522c2d7148a195c3168a690cae18b41bf89cd0b6e1ef43cd85b716aa47bc2c18b4e94d316cc3dd878320ce47cc4e24a458c5a457c8fe89b914f617043dd87830e9a29141948e9314d210e43219035059218a4290853ea3fb457c8fe8a2ea403104c28b51ff8c4e0b4a8edd1db146d47f62d9862d23f71eec3c19067144d47e62c7894a87670ecc8658544a3ef18fc33a4a798cae29e429387bd0c7e1e6c33a85c50b3547d6020809493ff27fc8f88bfca1c70c748714eb7814e3ada8f9c62d23e306e443b51e38b66478a0eac023002e07522c5c0a722fa162c12b51ef8a4e17342cd51ed8b6e16d44da51eb865644a28f4ca4d136e01e43e5873f07660c9452051e78f761e0c89451e587d602ba4f8d1e50b8216fc4f851e5942e170c5ea51e38b6e16d44f64eb79d6e45f2527c62d137229ec52785c30656478603c91df8f961cfc1d941d5863e0c442a7858b03a94776020808ea3b3476414451db8b9a28c28ecc6190891475e3a8844aa3ab1734404517d87be45f237cc3df07391bde37b86f90ea2197c3098448a3a70bd43258678a013402422551d18656443a299c2750a65473e70e8e1706ce383a86dc329161d21de32b85250b6621ae0d385409013195c29285b321b51fb600a83468ec301a403388771012) (ReplayFast.packedGroup 6 0xe047994e9da21e109c74e527b85ca09ac15d52798b9618cc74a45d98bb23f7293bc14d028e33c28dcc61f23712b0e5ad8ac305ca2a528adc3db22b549d61068ac907022b32939c5e70bd20fc433c527187c20d8a6c3c51701aa1462686c62d0f3933de67b814b028e343267bccf7029a361a6a7cd4f19c135266a48cd6a4db35340a48d589a9f356c0a48d4e9aab0f6c9364d499a9205246aa526f99be335c67083db033249b618383690fa149ae01081108d37165c42f4033806608cc34d807ca4d300b402b434d80a20d343be5267803a0d12932c177059e3f0a931c3e921d94986840821ca4bf3c8c127525d8d7e062a92dc5bd0b72277a92cc0e70221495e09d92538026494a92ac26b05793be60bc813a9d9f01ac0348cf28d3b3b3c872421399b6335477c8cd88063066c11782130d3a00c2929c021068927fe06884211be2106c1ef83c493cf27fc4f35251835207c2927c3e7062e0d92926cfeb06a6492e004800d0f9949261888a7aa48f0f742eb51c589c612fa270c4e1238a12f2922c3cb0811490e02481dca483188c25f84c3063e29ea3d1c7a31d5148fe1f4839aa47b0ff419385fb218244a291dc6e7052e3bda7f2cfe50ab145f61e38421071e0f122eed17d0bba169a91cc2e303c20aaa91bc7910fbd3bde8388ef720c548d606183cf1da148ce02491e8a46313b47ea49778b7625da7a1c0c31e8501660268058a45f0f4c18583508363088410e81b10b4d448607191208bd7168c2f5522d8a5616a2915c5db0b5148a62508e7aa44f1d2c3955225954e1562911c0bb00ad3fce2988ff2a4430f6c0cc87d0a43f0dfc2d3521d84ca0af2825c5930bd1118e2138462830f02e40c38eff00ad3d5e077844a8cff00b433f8f56a087420487d46e78c66410a178c16705e1022e04583c48b3716cc2cd40b78b661b9a05ac5b3209501f605b807c806302d40184af18caa2bc257ec65515f9486e3228e5289531964254513f852e44fa3e8c5550fa21b2290cc375005e015a90bc6d30d26015400181e49a9718ac6a55215808e0d0a909c63f1ca548462f080aea41f132c3d2520d8086011c0ae520b815a17aa904c5a91cb215fa859c06f00ea0f127a9c07100ea130a062c07100ea02a47a990b28123031404845798af218a2903c4c70a3148162668ecaa40703ec0c8849f0a320574075845295fb196c32b8afc95e3196432d8af0a3f747ec70751afa35e08728f4c07523d11b7e36f84c123fb0f8c27e51fb9c66198c71a51f1814e095a8f7c1a3044547b60bb8ec2a3d30c4401251e38b2e0842700c31d073529a653484c29bfb0fb41af4caf995e37f41b58e00826704cc25f51dba38618a28b4d169126947660738628a3af029417f50098c5a40228eac21d0b59470e1388273004909e613b8278a37f18248ddc0a70bdd09e613c8024a2d30b9449c4be597c62f926b2d1691aca29528dcc62705553fc63178ff097df0ff47234be597ca134c5f74f4180a23d028dbcab905ca2a2a8d9c3fb17c146660b984fc950718b45415197833a1b6a8c8c4c70a2d463621d839ca30f172474a5027a04e114a8c1c0a5060146060c8851ea2f30c3c1b0459b8a4a166a8afc429084e303a4c4c4271311436e2148427165937362e391789a7334e46e64c2f985e1efa3adc7910eb53c1631a84d308563c1433250d586560ca45b350c78b8e21da85ec415081a02ba484c657121142a61998454a123008c0ec4e899d121192256c619095929d62638a74a0cf06fc0e4802490ef1704315879d0f7e21dc3d587950bfa08a4373503da36e1b9a77dc0c30bee3bea800c32b06522dc25b4c32b16d13cce799877e8ccf199c3d44b6986522da27ffc6350856134c7828ea89fc3459475184f6954b461c5528c449e1b1cc43c34ec5a07a3aa2757d0bf0c3e3aba75bc329178d1bd637a85b10b6e16cc50c4eaf81f623ee25084528f13132c47d46e78a4a16720d3c657034d08de0dc9115046e1b9c3c44ea39d4a0fc48b24e8d89e20e342604e5d87d6438c1d14e57947a06e44ed49f1a3c627c2725c62b10ed36c619591271b5b46942a343af87fa0eba6b2c48b1475358e31e84649ac3029c27e458b8cae162a6afc5c5098e47da619cb5f1631297e1bf8ec494af0dfc7fa460f9496295c52f83810c1d30be75084ac985712348018e92983f0c941fd848d1d5e449a608c4cd231d1ece3bd87b296bf0ffc1fd8b10967f0c9481a4aa78f161ea2552c5c718812a0e28587750e9642f253dc3e9073929e61fa84c70a1529d62e2867494df188433b4a6d802a008c1a14a6987d213f2533c06f00ea028c0559090949f0ffc2008a38948b3c342649000942f0e7c505c3e907d647da504c5270b8e1672503c0a709ed27fe4ff8e1f0a1236c24ffc5050a0636b24f3cdaf1c3a141c71149e384f609f401249bf8a5e06ca4dcd1bf078926de1e280cb084124263df8ea11cad240e26490011c9523ee2668b2c916710ac8e144998cb21262456c1b91d090e8618883a08deb1bd42de85b9142d1bd662685c11441003e45988ad1466003c4568589086612fc162916505ae1bd43b08b508deb18bc5af86550f761bd43c1843316a223f44e881b911f523f607684a1203923ee14486170a8a12847ff48b7885612aa456c8ad116722cc00748b5899646ea459c9b707460c748dc48ad801e)) (q (ReplayFast.packedGroup 6 0x4b4467252dd82164b5a96cc10b25b2049c06892d719c94b6e7418ce2a5b3417c96bc3cd07960f446708ce319d6159c92752d1a5a24b560688126a5a34b44093519d87924672969c1e30d5a0172968c10b02120f2482c92cd99c246761e9912599c6416e03a80aea0b3398c93880170b0e018a350c31520b5174e792805519aa009c0d0802f004a0c5466f42cfa24203041858051079601b43508cdb059e1cdc3a28ef302be058c0b2816119ba33a466885d3255e447a2e9c071079617c42fb8ceb1f3a41642c98389094a174c8ce46a187ea0dfc7e683c120c2081c4ae42cf9dde48bc16784fba59a33a2167c3cb06163bbc1a9922f08b21b4427d816302c23374668807120a60a4c1528cd70aaa3b4c6758cd90ce63e7416791d689f70f2c1858eef245e1164060805100da1df435086b90dd21cd427d8cd51ce6062c05280a70a0213dc252838307fe094a27dc05100da0f2c060877d0dd21b444a3820109f6335c675913f224a094c66e85510be23dea967c06d1e46334c06083cd00a205943be8f2319a6141c0b280c1259d030e1e6805101860fc41f58ce919c601b408c8cd302ca141c35d52cf8d72062a966c45d223d4b1e791805119b6030c01680570d1a1c7c76f92c719ae06647e481e319d60a4c1f883eb19d2338c83a922f02d211648298cd0a58f3c8c66d80c3005a015c34b87470d2a1bc4346871f258e15449648ceb07e20fac6748ce3245e4b2e22e811b19cd4b2666d80c3257217dc841825104523362963c3c901863cc467183eb19d617dc005c00b08154b1687c8cdf04023b1a961c2b306054b062c9905719b144ce1038cda9eab02f402b4f2386de0db4642812519cd13ee7aa8f231909133e2d1913280170dbc1ed87b11e620d5c0058ce3099e13ec67452b583fa440e88180628dc7084437185d0a2cf0fa49415133a2660b5c8b3511980d6446225bc04902be05940b1816119d2337466883e30a2211bc03880e309fa13dc8298671096e0a840d292b4a57f1df43e6868d0006226a949c1e70f923b7c0009292a4c7498c95e90e58dda439295ec55507b63bbc36883532577003436452639f92477e642912186da447e08e8ce69f93030c1b7915a9f2f05fc1f180d11e7619cc7ce80750c023e6a797c3b719bd3bee3e69125033a335488f8cd88f3f057c0b085d599a212e489085d381c60b6476144fb879a13ec3cf87331dde1d041a98f43060a003418383a50ba6337a27dc5f701860f342e885d50b26198477d83531dde1d14205850109f633440b38cdd054a44c277dc15f060a3a0425c8cd102ce337415283008f87198427e45d387d201d42fb83cd24c629ec25c859319a23f240b3816119aa337466985d319ae15542e88f9703c9174e0af85f701860a9405780cd190a3c8c375925119b1002e1858ce3060e337c005800500120c142fb80c3079a014435480a10d4e3cbc3a387151dc21b841d2840b0a02477c2e885d30aaa198466b87c319d2498c27d84a519a23f240988cd50566415c66c8e59044e3bea3e1c0c30bee102c28187c319ce334c09280591909477e185830718ae31642da91dea573336c791c0c306de456c66b85f703f633540168f2300ad3d562fb80c30402081466b8cd50aaa43dc36886ed04a50d36034812902f64adc642811d0232339c669836d06d205846728cdf01a23d6476383e31f9a3cec66a820119b633641148cd7017e3d54483834d0dd14ade0bd805306e20dac1b78ce719be339408d846f07c614447e284fd09ee004c01080e501ce19c43148549068a0edc26152b5862a0092959c555060e0f6c1ac52b185860b7c10e521187a202f42fb8fb100b942762b2909ca1e702bc9088fbb07c61822660d0f319820dbc71750f386ce0dac66549c1811a0f1a238ca9305ca2b02235c47108d618a24dec9bd13820b944ea447b88ea11ec75d4d7995220b9455f43ad890218a21d5c3ad1af20eac67243ad875a0e9c67150a5817a43cc85252af879a14241b6840aa55b0f743be52ab874e42942cb87430e6a0e12922c047020942961d392449aff00f40314d53831a1462484c0e902751d9e491876712a5211e251849b09e920de00a8023068d1ffe2da89088fcf1f9c3ff482b8152028c0ca48218cb6195c4104813a54a188c7a947e78fce211c41b882b102633ce106807500de01cc03880791a4233cc1c0812b10411fde3fd929d0fed0ce619c90b2818b02ac0624d4f85b6095a404c62b1011351e8528d469a0b34146bf814b1aa5341e0a58d06992b32546a752a981520bea7d6c0a31f594a9e039807105ea031a952c07500e616b213fc023004209fa951c02108764a862618ef909794a7e46a88d720e2234294ec07300ea3e1294dc52f0386403a94cc4851cf53d7e2768f5ea52f15fc74185a6a52b141c0b2818a947b29ac2008a3c9e473c8c12941e9833207a276cced90a7d4a4e3468054a5230ef47f1528f83ee0822946c5232129069e2d981a6a51703bc47b469d81861a72944c5310b514a1e29885e30b510a7e2bf90e9053e18a2942c46d1d054a0e18e84b507454a0675d829f03e149fe19c8450a4fb178c8fb525f87e20fa47ee5129887238026d4c0bd017236a2744d25f1e491c7631a8e891d510cc621386350cd213342438e8881230c241c2871d066100de01b80909e6710a4292832b2252) (ReplayFast.packedGroup 6 0x1814642811919a64bdc66d80bf02fa33a495692ef261b01a40ba8cd0a55b0f649568ce0a5df18146428f5919aa043466b804f02be1a9c76b810d19ae05ec89f8cdca55b0f741ea8f1d99d63c74671460582be02b4052817502fa05bc6688ce919a601a405c860519b6181c95686b90316140421052ad821a335c027815f20ea1df467183dd07b233ac6708f1d862e44d2302c16f19a602e40ba8cd100d205f4674815f015a0294302818b0a0210840868cd7009e057c2f88601227a33ac95686e88c0b05bc66980b902ea3344034817d19d2043466b804f02be1ae435f877d242e0f642a8860519c108e611c8f1c9f4308941d182b31f4118161ea92ee821b043430292faa61702b405284208c0b1814984c0bf01764c1e66981191909181608686050dda1a44983910384023212302c10d02f6337412781fb044e440c399860519aa08a466c81a91c9a087c0be85510ad2164c6748ceb0cc6491a881c68d260e440c6425307821a07fc0fd8cdb19aa4c1605d8f248c0b04340fd810d19aa181497d530399be39ac6704605a2063214016829302be02ec02a868d0e1a05ec66e82e981763a24174822704521812881c2010219181666c82b31cb104360868c850212440a086c10d02de334c05c804d02fa33a40ba8cd102f633740af80a500aa1a3434a86911e021bc408481f124a2065c0d08cd919aa45247ce820f19b60f741e7822704b633ac3028ce4821b02a4016802f19aa337c0d081f303e2193c151810d0d414c062b781f2a5ff00b466a5103814a440a97ec76d0e494be611c825aa5eb3e2466f4f4f87de0d92177c17b022107f60fe92f519c907f67e68cdf05520a8c79686290232334c1528cdd25ca0a4c06081fd0ade0bbc1b38ce083fb07f47a781f285df15442b7856919c233ac02883cd060e0d4c3928eef0e223bcc17782e900d2198c1598cd101d633a294ac3f5040207fc0fd8569190a336c6938cd5005a4be4670836f1eaa1a3434986951e021c3435f86f125fa4b1c1f88cd3252a33a297ecc851a4e336c2f685e90cc2164c82b8cd91c9a0a4c1528cdd05d6093c15982271cb14be6016856907ea0fbc27c92f919be164c1ba8f550d1a3c0438b905719b2451c67183ab07960c241c252fb83fe336a97cc3ef0bd14bde1038fb4a5eb08047da52f39cce005c03152f18402018a977d02b19c54bb689a8ceaa5d7018c00880aea5d3062c66952e7856e04c248bc24b0452245a972c16325c70a9466e52e1854a04448ecc0e523b11ab635680569e530f2c1e683cf19c63384674847b249d3c2e1148f291e154b7e22c8110a5b305946698119258e3212884c4c309fd3e9e2c982249dff0dcc4ae4e658aa23e9a3b5c0cf015d0bb6330829305660bd41768cdc89af0dbc1b88ce50a22339a1c1c0b119d2135c22e8ce70236334c0b2876b06d60dbc1c18cdf19ca140424f84150682153466a818b1dfe3c923b5cce909ae1174673811b19a6059476f857b05260134058876b19ba0a9466b877d000e078a3b5c1650e1a15ec0838293009a02c40528f5b030f01a40008cd105d2061c159814502750e0e67484d708ba339c08d8cd31dbe15ec02680b106d60dbc1a78cdf19ca035c1c18ce322120edc66e841b1eb6146e3f885851089135e674857b009a02c426b92d906de417c66992df02ca4b8226bcce90ed61c7c280819319a6059426b84a525c60d44917830719c6337c732851aa5c7064c6698165009a02c41b5836f19be339473292e1a0ea338a96fc7330ed615ec05392d906d60dbc66f8ce5062239941db841b0c0212941ce85f119d6164c3518cdd0ba20a942aa8cd6a5b3042c58252d781620172968c57b0216035c67280b1014e4adc7c48ce11e620dbc966c7290d2e017295bc0d719ca034c66980b1014e029466f906124320dd434686970e2e1d1c8968407094a140428384f719d10e0e0c08053024e02c405380a501b20e0c670847306ba00843ea81108707060402980d907ea013403680b118ae31641e9830b1fb6337c7a4868d0d261c7c76f87170d7e0d641a984591eb63374884905319a24adc0b08ce9031613241c483830b6a4322884c293054a079c66b4f5b82c61df27a4c18100a6036409380b111363c94013800319aa12dc2a687cd19ae06840fd9108899f0a9466e82a3055215ec0838109052601d41f580af01623d24673811b19a63d6c2678cd89eb7058c03580a11db61c440a28f5b05d23344159813aa29b168c87d4f9d80d63bca7a4c0b107d601d40298485024e034c66d85d30d2a1bc412985f10ad2451c2f4907d0f8b164c109457b82120f242bd92d9259a042c1e48363021646742bd812725ae33942b38ceb07ae0f746718ce900ea3d222bdd19d190a02641e4810b05261f1467283cd07960f446708ce319d63e249278cdf0aa215ec90c914d19ad1f168ce8c8501320f2408581090faa33847ce83d907a60f6c6748ce319d614443e2807509fa13dc66b864b096a0a8c31480af21ba167c2b9841724e51f561498f8924e20d7466f85510c9e3f0401782a30faa335a8cec11d25a11f16029809f07920fd4085810905263e7466e919d19a6049c28884fd0cc20bbc38786910da21f128ced05f23394b761f286730a2213f27cec10b02120f241e983d907b6338c6748ceb00ea19cc7ce84fd0a224b62968c11925ba)))) (q (q (ReplayFast.packedGroup 6 0x1b6c098829d053614842db84a88833013c08685930712129435286290b421062352c66d08fe13fa351c0990166038c668806902ce15cc66b804f004203940738019021a02bc1d686a90e76061477080db003e33a43518ce3094e434415b8cd921f616842c9862907120c2c67084811e9d1a8e668847b0c9b12fc1d1447b809e164c2d18419a32e33621d6c41919d20f641ea8ce119c63d3c23d83ac883304342808ce1079a339420c83d319c510663268417083229ec86e85db0c5211fc27e450188fa3d3a0c2c0990166038c66881670ae6335c027806901ce039401080a10a0233a40c283cd07963384671847d0ae2493a0c2c02101ca039c04c80e319a2059c034857319ae013c05980a1003204341e4850119d21bbc369801f19ca3d2c66d82530be2061467083d319c619342a88907229a3362326c5e90bda167c2e7c66d0c5114061ec8ce1030b15c47db40b38032043405880bd015e0f94672409981c633440b3857319ae036c00c801f021a33ac05980b1017a02bc67283e107c60f7c6708ce919c6155433184a70a02117467380990f421ce492387b9025f164c87d8cd8813302f467283e319d20f7c67184a701323b843b6812f09b206142bac11b19a5140683c92fd0d4502ce67580e319a2059c2b98cd7009e01a428085cf0d4e02847798ed70eda3bbc05984590aea33842aa8359001a1a922bac45901c633440b3802108fa11cc6748ce70cc641cc7338ce48167038c668806902ce15cc66b804f0b9e1a9c3b78ed7004202cc67485750aaa0d8467045758cc615cc66b801f248e164c87d8cd9228a0a4c2ba40b38ae6335c0718cd100d2059c2e780211f6633842aa80b28b9f0f741ed83d719d23384671847d249d1406675857319ae013c07180210aa2173c32686470c9e15d428083d107b633947318ce08a03164c2a88ceb19a2059c03486a701421dbc35f85d70cc633a492f81670032043405784fd0a02064c974457581c633442b98cd701ca007c87d8cd9052e15d22e7c55119d6038c66881670ae6335c07380e5003e18a429890fb19b244642bec02107ba0f441ed8ce919ca338423e8e628aeb059c171804f00d2082c15b914505a62a1c36986d10e223bcc2e782f08ae7041c07380e5003e07dc2b98ce10aea15f4314457381ce039400f81f70ae633ac0f880e319a241dc1008c852266440c0b48ce907c633947cb92b8a26702ec97d512d87123e9e1598fa6a20715cc1008c8519d60f6c0288069225941de00f81f12206006408680af0162039c072801f03ee15cc67583db00a207c40718cd100d241dc896cecd005a44060fd8cd4a0ef006408680af02d205846748cd320be41b495c5043805a3f1e83e8cd49f2f07fc0f845798ade07da2b9c5730af13e0633785a10c511a1e33a861d0b4d139e22c85030a0e339c669847302323384642836f245d11ee1f5859f20ed11ae8a38cd8835b3e0423d8ce9035606b42358ce70352008c00a835f19d6336403580bd014e0f9c67185af0b2e13549788c8489ab140c1e8804d06f22e8c2738fc71e6e2ee45cc840b09aa1a1a7c0c02306c13dbe7b78ce689f7335c0cc8ce10d921b5c36887291f0213ec0ef8ce5223e02f466b8ce103321b2436b87470232334c93792af0bee3f3466d4f8187b6155402792b306b20d5c66f8009007a3e0467481df224233927c0c11919a6059477980b1017e44cc0314d5581ae081c0868fad1dba33ac7e68cdf1eb233547c08cd7033235547a68ce09aab355488f4f8181ae07f495a4f619f3a33627a3ccd70aa20464642837107b639bc87b89071de3335411c8cd89cdf1b5c76f87290d1a0d4c002805a909f0dbc05e83db109e05ac0b28cdd19a63bc42a88e6e9de30dbc05e83db1de239be737915b03fe335a737c0d3017a097c08d85f119ce11742818e6f06ad3bc62aa8cd7122f07fc15281f4909f0dbc05e83db00a201ac3be868d122e213c2aa8cd703f249a466a484f80d60f6c02880bd0d521ca43be868d06de213a48bc051017a1aa4394877d0d1a0dbc2a8884fa2021ec212dc0bd00a204647e68cd319be05941b38ef0842302f40868551109e32141b7891719ae07fc0fc908321ae07cc12d8cd519b20fc41f48197044e00b46758ce30b2e08447b086dc922f15441e680bd00a204342aa8ceb07e217a47bd859319ba3cec0578cd900e2067436d8cd0909f043408c820719a63eb41678ce30e870fa43b5474187d2168c8dd92830cda410a0efd11f01a20f8c08681df19b6081c97541df9eb2335406883e302be338408c8cd3017e077c763820119ae1d046758f970c0233742108163227e140492e47418232334c0cc810d0d921b443768605a29214ce79d8cd883bf03441f1810d224a057c6708cdf06d2046466980bf049a3d6466a80d107c604340ef8f3b0402245c66c41df99c20f4c03680510232334c66b926f19d63e5c66e816303be44fa0afc15f0a6603443024533802e3d1c66d811919a602fc18b8ce300da0c3c66f83190042043467283c107560f2c08e8ce70a120dcc203884f0e861d0439a877d1eb644b40b08cdd094a33447c0847d022214cc8f6460588fa41620afc3ed1ee504363028ce5021a0f3c0be8ce8821b181467280bd261a05bc669810d19ae013c0af80a10d7e05f46748507031502f605e80c1260d497692e86d28c0b) (q (ReplayFast.packedGroup 6 0xd4c7378729120e1a5c66c805b04724bfa14ec02f060e043402d868d0e3e0a9c14e8352869b04341f280d71fae18041a6841f08420a9c1eac49d20290eb60ff90d6869b0f9430083039cf617b2180c04d1c9a44bc66c8cd500d600b476642f19f6a339215ccf010b8a04341788cd90b2e0ae4670856f21de335482b8cdb03fe07cc00d81ad1e9a3392178c3d705e20a9472642f18e3e04342a8856f0ac615b4670830b06b2116497042b99e02165c15c905719aa07ec1528ec885730f5c38b830b0b2e0e143dc82e30e661c7c66d89170aa2175c1a983590ba2134c31a83fd0b7617fc2118ea8856f3b0c66842a781ae3b7214ec0990036004400e807519c60f4c670856721e1083e2a88c9682631554097cfeb24960d62087c3e30a2213da071c3e119c9000e001805681b7488c001c00303c502ce0018ecc8133038c66880210166083c670809902d23dcc67440998032043405980af01b6334c82f812f19d60f44058809919ba15cc66b80e319a201a414e8efa81b704bc675857d01c633440b0829d021e338c0978ceb0032043405980af016215cc66b804f00d2036c010801f01421a9c770876f026244642eb8cd90b263e8214ec20f19c202cc0108f908263038c66881610166083c67080210cc23e442b98cd7009e038c66880690032043405980af01620284770820f19c2043c671809919ba039c07280db00421f2488c829319b20c0c1598131094a0e8c2d28629090215ac1b2420f821e338c0978ceb0032043405980af0162026466e857319ae013c0718cd100d2039c06d80210aaa0f6c14e8cd302c2028435382b70f923fac3e68ee10ede33a43268293001a164c1ac85d709a619849618130821f04bc6758019021a02cc05780b1013233742b98cd7009e038c668806901b6007c1eb810f0cc2083c6708555053a334c0b080a10d4e0adc88c8ee10ede33a466c90d11f4e175a14ec0b10232417c791915b1909083e059802106ba043c330812f19d60f5c00c810d016602bc058857319ae013c0718cd100d2116423e8ce902d2129c050876d09b9043e0978ceb07ae006408680b3015e02c404c8cdd0ae6335c02780e319a201a406d820f19c20a74087847d060633a415981690d5e434214ec20f19c204bc67583d706fe006408680b3015e02c404c8cdd0ae6335c0718cd101ce036c01083650aa20a9c8848ce8841f04bc675857319ae155415c412f8032043405980af0162026466e857319ae013c0718cd100d2039c0728021053a0bc42c9834d19c60f5409783ad0c5216841808cd90526043c0ce8ed30d9e1b4477187351de60854096820e825f043404c812f19b90f5608680e501ce026466e82f1069a338c14e85510ae20ae4670434d8b3e04bc31442f1853a02cc07380e5213a17ba15cc019021a02cc05780b1013233742b98cd701c6334406d83d3054e33a415b816119a6046482f8f230d02321215bc04f00d21f24353924d05263b5c1a642a7809e01a40b487c901420a4c77083030566434214ec019021a02cc05780b1013233742b98cd7009e038c668806901ce039406d8021003e198433786730c5233a40b4818519c60f5425380a10d4e1aa4770876d1dae1cec86884dd0566116410782251ed23362107c5930a620e247a7830b19c106162cf864c825f19bc1538300816715cc66b80b3025e33641e4809919ba038c668810d030a33841f683e707de33a46718ceb02d2165c7954185830a33942b98cd7016604bc66c819d0792013c0718cd100d2036c62b8c59041e33ac1f883eb19d2338c0b484a7259e0c2c0508ef30d521f347708eef0e76154c2ab90d1245e0e2415c845f0b2a396a107c19d0792038c66886c90aaa1b5c88c872902d2083c674830b05370fa46714185816604bc66c83c9014e026466e857319ae038c668801907c23e4c1f18ce119d633a42aa8169223102ce2b98cd701c6334407380bd0166339467583e107c60f7c6708ce9098a338c2aa84a7030a321405d80b919b6334c08d8ce706e23d1c5cb4185817a339408c8cd3017e355466d412f879215cc66b80e319a204bc0b4816119d2334c1f883ed07c604646758ce119ca32142aa8f230d0104be1e4857319ae013c0718cd100d202843538ef30d523b8476b8eef0e7604bc675818507ce0f7c6708ce50aaa4aec107c3c906a61ec48ef418581c6334403483c90ae6335c02780a11dc21aa439d812f19d63bcc77786a71dae026466e80db003e338c0c282250566434467483ed19c215541858353020e0d320c2cce319d60f24034804f0d521cec7798eef0d4e1dbc2c99007030a129c67483ed07c633846728555061617441a983fd070906161e4802100260e241c38309074a0d1466f412f8792036c00f83ef07e20fac6708ce919c6129c868830b225902662b98cd7009e038c668806901b6007c0b3809901660614770820f07920fbc1f883eb0d5233846748ce30e76129c868830b056e04bc1c4420f8132039c072909d0032043405781851dc2026405980e319a2059c2b98cd701ce039406d8021003e0eb4351820f19c611ec87d8e8119b21294973420f80420264351850119c202cc0718cd100d2059c2b98cd7009e03940738019021a02bc1d686a90e761a9c37081850e223b8406d801f18ae0c2c20c90fb0bde3364330866d033a0adc178820f0c52) (ReplayFast.packedGroup 6 0x4347aa80590d1a05a40b5871f19a23374240847909ce11cc76182cd08a643d431483a50a920d02184c3f506ea0eac85283091eaa171c346871707090f5e2a8810d03d102de05b84a7071102460718cd70aa23c5c675855519c240ac0488ce51fbe39ac1e24091812208ec12b43ad86f2140c7d88f54812302f478b8ceb01c6335c2aa8ce10aa240ac671806d00a2321466c85970122337c18783611bfa33a42d584d505e311cc67340918b2e0fd41eb802f06ea0eac1848091255614f47ba42cf833200b47aa81bd04b71b2c34a41e9815e00741af40e383fe0bc42a881ff2106336408681e919d6435c0718ce100a23214796836f109e33a41f485ad19c6165c0ff896883d307fc78b40e380a2321418b80e283bf07a401686ac82bf08a412840cf81a24bca061c69d19d5014688f805119ca03440ef8ce901863d6466a811919a6043428280cf07c2355466d81fd0d821bc430240cf8232334c0af805119ca077c6748505042633ac1ee845919c2033c01e8cdf21f20da4392875f091d07f6984818a819f084c6758f5919aa0344031820109f5030e08c8cd302ca077c674405182be0464669805102ca33a423e8ce1059e1e7c6714051821a014466d8207019e3eb406181fd19d20fa405740c382be04646698ce3059e338423980c319cd07f6263805119b63f3466f8119040e3eb41d683f502be04340fe8ceb04b611cc673851d06e6258a12dc3cf098e014466d8fcd19be0eb405e83f502be116408c8ce106ce0c1c1a887251dde1db43a284db0816172c12d811d0a3a216a0fec3eb0ed5057e08c811d19ce057c0fe8ce119ca0eb41b6846b19d2147422e8b8688d704340fe8ce50232057c6708cd3059e338c235805119b601d43a1446b99a604340b281610baa33a20fec15f19c202640868111233a0474673811919a63d641098cd519d6077c67481650a0a11740fe8cdb2612062c27d86bd1dde4b120fec21319d63d6466a8fcd03fa49ba0afc11d19ce0464669815f1d0633a40b280c319ca034482c40c399c60fd40288cdb040e3f3466f83c120c23bfa028c3ad023202f41fa805119c204740af8ce90a3a0f3c08c8cd303161ae441d88390ef90146890811919a60f3402883ad017a030c00486ba875b04646698509223d030e08c8cd3059e338c04c83ad19be00f48f48197079a0fd4086846b1dde1b441a8845902220a4c08e80c303c6335a235c0bd0d7a062a1d6c11d06ce046466982cf19c60f3402880bd19ce14241d6818b19ae1af436086b9257a1bc43be924d04a633ac03585510be211aa230c13b19a10eb608c8cd319ce14241b383f501870464100851f12c5000e6708cd7000633540cc80c319d61b2436890e48007014405e83c9014e0264086926319d60fac1f88ce319d201b418592cf075a1a9c3be8ef31dae1a34777835125be0a4c0018e7319090eb60b28cd302324b2c64292cd245d030e12683eb19c60fc467492cf00da02f41e480c3190a00b4963805906a7059466942b5849a33ac1f58ce307e233a4967830b00da065c02880bd079202640868c5718b207840d081a919aa336411492d90d4e3bcc83f86e11dde415c1a883530b324b7c230845f1fce0ad4971434d82d64b8a18bc31707de07fc0d69300862f07e408683ac80af04341f6805703f20eb202bc3ed19b6015c23e836480af0c3c66f802f062e338c8288ce706f20fb405e834d00ad11ee66d807303d607b498482a519ba11ec10e82271d123f1a23dc29326120264159827521fe1c3c34882a90ba507e60fc81ff03e9108e7e28ce883f307e466a802d01a6334c06b8ce5009a02c4972805503fe1a440f990831e523d8220cc1971e163362204ccd5014e336c20485e9228e4b02204ccdb19aa02c405385f10816102428183a519d20e743a092c0835706ac15181f687ab4c2479043cb861e4c2420585f725d90d3634b87470d1a1c5c1e584f919be418401790a506123d0c1c285f1209633aa176d02b1cce0c6c2d342a786e20ddc981429d8a56153a11cc02d2612015c3468f01021a415c299422d8ad2435a109c23919b618041f283f5021a0a74051905f01a2334c642821319ae0a9c1168cd906060bb40b2816319d2337423792dc85db4c242e28c5718b20bb466f802f11361a54378824f04a616f484b42eda6120a4c7dc8cd50346013404c804923d20094671830f00da33841e992931da21a9c2a882270e2617b4176821c860702640868302845b08e41fa829d20be034464283e50c02084c66b82a70132043411682930607126c088422d8472336c98485c507ea315c62c8ed31d161b44376824f045a425a153c3f5053a417c96a421399b6334c984856920fa17a466a85931e4a084c3468e4d0e1a0a4c97282e925c50a7666d860107ca043414e80af00e633641538cd70ad20c0a153cce70c020f9415389070aa20c0a153d3090da23b7c376868d049e08a466a8f59190a01741bb837119be33841879134853b18041f28421083e336c08685110a2a33a466992ad02ca0a9c66b829d0aa217a41ea80ae854f336c984810d0ad2435c79d81fb0f8a17a214ed309021a446429942398c020f9406b834d0aa235542b48567190a335c670804d083e108411c8ce70a2214546748cd3255a059405c8fdb19be0edc671806d257d08e61b8829d19be0edc67183d30616))) (q (q (ReplayFast.packedGroup 6 0x154434880b319be0c3c7db80c2816700bc1ba8f54813f084c0018ce100a232140489309016e15447358cdf005e027c7768736813f000c67083e1016e15441af830524e2027c6718ceb021a02cc79d8cd901321f04252847d19d205940b48cd319a2054c09e40b7813e338c675800319c20f8408680b31e7633642cb800b19ae067402c8099120e1b3c36b8ee30e6a1c5410a85d1056617c420f83a5070e129409682b68167027c671806d01660244984809f19c601b40288c85009a01640018ce10aa239ac66f802f1d9902ce02c80910016335c0288c852612013405987cc813f043477340718ace41a202cc00319c20264086857b022211f49568ce8800702640868003013e016422c857b0221000e0058cd70006339402b809100a232149848099021a1a041b88ce700e202dc149811108de046c1a98ce8816f002c66b800319ca015c0288c85012201c4984868106d6337c1b88ce71f72335425b857480e3002c66b800319ca015c0488051190a4c2404c810d00b2116408882932525015e2aa805680b301c41e983d919c60164674407180063394048800b19ae4c24098805680b3000c67283e300a2321402c836b09ae3cbc20e405980063394048800b19ae0144642930922b6015e1098cea80070d2c048800b021a000c299800b19ae01446428091079a4c241b786810aa23f24675834b0006067402c8cdd00ae3e0c038807519a2338c0b4830b19d219cc2f783d50b261b7439b8215025a0e2202bc06b079a0144642836f01224c24026805680b3002c66b819d00b1015e3be805680b30144642836f0122002c66b930925a6002c14b8cd6801704340058ce51dce338c05b805919c102de0058ce5021a0f84057801d0ade399a02cc00b19ca0244086837f00b233a41f18f3b015e33641098ceb0b2e02dc1f1809100a2321421084d7047244043fa40b78426336498485f10dd616ac66a81fb0ff501660058ce501220144642805906e2084c6738ceb016e05942ba40b786160f4c036930900a232140268099021a3bcc3538eef0e2602dc1ac92df054a0a4c78f8cdc816f4c240288c85009a3fa4346855120fa3c9466a405987a601b40058ce501224c240288c85042633ac05b868500b2154482140b780a232140b58cdd0572015e346805c801702441268051190a015c67080b70aa215a467592b90bee002c9848051190a037c0138005005e00b43d88cdf19aa1c9c2a681a10de207641138250801717dc1e68051190a0dbc984868d0d2e1c7c3a3800a816f015c6708091049a0144642810d20fa335401680df0d2a1bc496480b703e60ad486b40b780ae3384048824d20fa33540288c85005a037c34a86f1259233ac98492950be2057c66c8e4d012209340288c85021a3cec23d92c719a5015e048930900a23214026856f21de015c66a8ce9005a0f3c05b81ad03ee0d348158ce300da3b3205bc56f021a0fbc0f4409180a2321466d80b7033633940488cd70ade0c5a048ccdb0122043405e8cd50422336448386cf1dc608b489280bd19aa084466c8cdb0122241c3678ee3045a077c05b810d06fe02bc3fc85610ace16bc67585970ff508b60ce81df19b602dc1f383ef19c633ac78d91e28423077c0cd8ce519b602dc0288c85021a3cec97c913707ce17c466f8ce3005e0dd485240bd8336339466d80910179077e0cd8ce519b6024410181ff19aa335c05ec0bd0d1a3b7c87b40bd80a2321405e8f248337336c05b809100a232140868c5718b20fd4109860707c23f7c6758f3b084233640cd8cd7033a3c9c10181e519aa1b3c36b8edf005a3b8c38a868d1136334c73c851519d2339c956805b06ee337c1db8ce30b2e478c2e882312045066e0ff856f21ad02de0cd8607016e335c0ff825e816f066c30380b719c2014464281df19c6084466f836b19c202dc0cd860703be338c1088cdf060e084c1168cea84230edc20f41df99c2066c1098ceb0c0e02dc0288c850616077c05c8cd3042208b61ed87d124420674778421180a232141b884210a2a339a0efc06d0336084c6758ce107b6181c05b809100a2321404c810d0d020dc42108ce709ae14546748cd302ca1f24097829325bd066e05b81df033633620efc20b03be338c6708051190a33941b780b7021a084466b81ff1e5a08b405785af0d3633aa108c09100a2321479887271dae241a0efc0b7021a416a0cdc10d1e75038e7ce86d1228902de0488ce1016e47c41138091016e0f240288c851e2e3ed412f8ceb19ca17c411d824319b233540cd884f0dc633a42cb829a816f02ac0288c85021a080c0ff8cd519ae00b405b8ceb21ee1b5c76f87290d1a226c66980df19ca3d2c1ef8ce919c64b2c83c40df86de3d5205bc051190a00b404c810d0426339405e8f0f06de4b7c14981de812301446428099021a315c62c80e319ae02441018cd5005a0b3467085550aae154c67582130c063f3c6728227017a0dbc1e68211059e3d54674868d0d1e1c7c76f87170d8e44fc0dd8cdd05060bc41f58ce300da0c2c917867f08be4b7c355861b05261e6c06f8ed3016d0bc62aa8ceb0aa204342f485931eca08ec66c42cd8aa20b346728fdf1cd640ac1e242cd80a23214048820319aa00b42a883d707920fb41f383ef19d2338c675830919be0c3c1b084eb059a0de417842cd80da02f40288c850132) (ReplayFast.packedGroup 6 0x37c71b43039b0e107c28b43018b661d82178c8cf0b722352175c4f3098212f40bb861f0cf90ba605784f10bca130425e8fc30c3e188c8d3867d209a16ba167c5e31fb90b36315862d16f50ae632191290c510ade291918f246e446a15ac5ed0b4d0ace33385fa81b7172c06d42a9843606ca153c4ed08724012152c91b0b1e2812151c5c103721e04379832c85370264311901084a3121c8e8424f8aee16b211dd00117020c9c5e242398916132476540918a56026414e90cd0346010411f8090846315a40fa422d8c721d543c5860c842b1f6c3818763095a0af2109c13b028205e425e41fd83fa083c4ba42119f820d72107c96f03fa0c944b241fda1d625ba0fcc0431f1907c632d879c83d3191c33c41e785f619e20f2c2e51625030e10680c283bf1eec308853e835b3f041b041a1887a10ec730419d947a29920cdc0230439063e1ca8faa830f14e404c416b803e004c0ec416987fe17ea0b3c5db0ced059619d845482bf09b409ec0fd052104c616a82fe825f01d48f2412d87be0ee41cf410d80ea0fa483540e383721b9a06fccc106ea331a06dc5b90a4617ec860853e81b3170c8f040c38b62282205ec5c70bf502de106927a816705fc27e409f843216b204cc3950b59024604680cb1d2e087a02cc3c500af032c04640518c4a1874155400d879e05ac3be400b8772408400b86f88013010c8f440078bce17b41f585ac800b0e3c7ee40038006042c003400380060014069800700a20024001800501a6334c06b8ce5000e11640588051190a02641b783cd1e8205942114009824e11cc6704005800e0014670847319ce002c66b8051190a000c058800d06f2339400482a70d7e154490b400d800e0014670847d19d211cc6738051190a336c00180b107aa1af43a2800919ca0f3c281840708160f2c83085f71e390026003800519c211f4674847319ce336c00180d519a6059428281fc800b002c66b800708b20164346871f1dbe0244002805703ca00341aa40058012339c003845900b21a3438f8091245e338c66d800b19ae014464280030162456c67586970e8e3b7c7808099021a315c62c8ce5079a43e48a7835119be15442ab8553060a0014006830d03c6102414992330346336414a82970d5633743cd8f3f1eca33a486283ac80130164346800b19ae01440038459000611bc674800900ae046c06c409180b21a340058cd7000e11640288c8506de0dc46728ce700ae11bc0048ce880b3014464280030162016402e83710606339a02cc051190a336c0058cd7000e116400180b105260164674846f19ce0dc402e405980a2321400183d900b20594669905f1e46037c06d80051f7e1b5a02cc00301620144642804d025e015c672836f0d3e000406f400b800e042c0058ce108f2120475d85788017001c085800301620144642800b0d1a3c9466a81a103f607c2005c71f000e042c22c800b19d2336c780810d00b23374004855120fa39340fb841919a900261ec871f000602c40288c85009a0d5c1ac836f0012417c1a9877c80b30f6438f800301620144642804d02d61df410783008017001c22c800300a2026423b847f1f8a3aec82f8f2303ee0f342a88356800f000c05880a300a2321404c810d022215ec0058ce100b2336c0038cd7054a0aa41518cdd0ba61a3434a870d07061bc4127809119aa06843508cdf1fb6154483e4091844e0a4c00180a700a23214086822905d2336497281a9043a334c15981930f860baa003c05919b6002c6708099021a04442bd8293000602c40538051190a01340f080910aaa015c6758ce501b20dbc0c9818f00ba0f543468edf0706078c27e80070ce6192c7798cdd22aa059c230409180b20144642800b19c2026408681110af60a4c00180b11fb61a040f3929319be0dbc76f809b20be1a347a48cd280b3002c6708099021a04442bd8293000602c40288c8501ae33941b7805919ba0a9466b805d0d1a3b7c1c18fd90006029c2aa8ceb0ce6399202cc00301a6334c06b8ce50016338404c810d022215ec14980b100a23214026816300b2335c7dc8cd5012215442aa8ceb0c06080c04f8cdf256e48646718691228e3d8204fc54d0b21024600180b100a232147dc8cd501a6334c0b1804d1fb6337c89b80e319b1016600180d319a6058c0058ce100a2321406b8ce506de02640868111052602c402681f90aa24b4467192d7099e1a343488ceb0e1a061c7d1400b81320434088857b0006029c0288c850016046c7c4805901b24adc96d40598132043408880030162029c02887d51909002e00180510016417c093400b80a232146738379013204340888293000602c402e87d30d25000e0288c850122000c670809f19ca02dc00583ed07de33a4675816519a6046c67383790a064842005c0590016335c04c810d02220a4c059868d1dbe3b4c29940b380b2027c672800319c2014464280b325e9016604f8ce5000633840288c850122002c66b9309021a3cec66c80590aa2241c76f868d08e63dba02cc09f19ca01640018ce101224c240288c8508e611f46738ce906f2140c81583d519c61d1420383cb20c102de05b8cd900e60434057809126120144642804d000633841f38ce307da33a483a86e9013e33941f7905519d502de04f8ce500b2000c67080910016335c0288c852612013403591191de6)) (q (ReplayFast.packedGroup 6 0x3ccc6af834883d307a410682df13bd126634c86e3059e1262371c61f1c021a3c7d746dd82f6079a34dc2c325191a6634c8e6d14160e6c18f869b09331264580469b8c7e18a42f191c91d4a161c94046998d322c0434d849985861bbc5858b030da60cac94c84988d3714c42f185ae8d33082c36e82cf0c7e3a948b290810b42131c10e862905b6421c16f82610d322d9c5648b7116d628e434d88d88d330b0c37786d3059a1b8c37b8699058610a419586f9061a2b5237cc6f905860c3456846f985861aaa37bc2c311ba236c47288e10ad6109c81f46e38dc6237a377cb9516ee2e6c5cb90d50d551b7610582e30dba18fc93082db059e1bbc5b38ac916e22dac34d8a388ddf0b3436986f7172a2ddc5cd832b0ddd1bde36982cd0dc61bdc34ccacb0d3228ea37bc32b0dde2b5434c8a468ddf0b0c3df86ab0e022b447bb8a428dc71b4c567869914811b7636e821d036206bc7c046dd85c6082c16682c3042e0b6c95888bd11b223944578f770e0215aa369c5bb0b7e2eb22cec081078515ce064825c85870b0c32a8b12858715cc31f91730c7e167416181668b3b18fc369859d0dde131c27186dd0dc60b6451386ed245219745848b0111862d7c58180ef15051bb616c929d0a561bb404846e3a4522c0c1618ea50bc6167437182d70dba289c5888613138a2c2c58688c3037203bc83191a5088d1bce1ca809924ca1302377c2c322c91bb604c833d04360b1c30d46eb8aee18a2371c2d90b3915ce32b8b0e8617138c850830b05890ece2f18ff2858b138c33a42c38b3a0bd41d98f3f0da6195c3088b0f1cf6121416c82d505860b144618a2722760a6c5818b01128e03bc2b9858d16150ece2ce8657161e1b4c73d86db07662c02370d1eb234a47421d9c657161e167430882d905ae0b5416188c3138a289c91685ab00f22c2c1bf81b9076612841958b028dbb0b542ce46db872a0b0c2d546d7872e0ba2369c659160d1b4629b923e8b3b196c55b41e98c8e07a433a82e30b8a0aec30b859c828f0ccc22840f181ba02fc0b0814701e11b3e1b58dda8d97149c6e646c9884e0d32363c36b1b710e2610683888d830ca429191750d7b46948a846bba0f60572357c74f0b721aba35cc5bf0a46479a357c523212502f62d880bc8d5b324c31190048d5718ac8c942d18c520b4493046a982562912353d2610b591a963528ac907fe2b52352c3fb08022b72351c0cd024a35fc22b469f8b7642da1a4c0b50692166a34ec17f21a60bf20a6c14d1a8d052e34e814b0292357234ec003028e344234dc5b90d3304ac7f8414d9a0a05340a38cee8d2f198c70e469180ce01b467d468f896a0fa4700468582563ffa054c0a902611a0671b85f71c0519fe72784548cfb0b94563466f8b8e26c2333c42b163d186e314860d887a10ec01246058a3e05cc28b430b8cf2146418585168be719148b9921b119a421c46485f5118e109c461860511a2160c46a84010be6443c615874b11ae1dd42858581098e233c93e83cb11a517ce19485f28c0b181446a858f111d181690d88cd210e23242fa88c711860d3c213840106f60c8c1948325119e23142ff88d70c0a1e4c8828639098e13248fb88cb0b8a02442ac852711a5181631c84270eba119a2ffc4190fc230422fac645217d17ce2c088ce8bd716ec19383ae8baf0d3c64a45d58a72085c2d445d3954a310a2e8c0731cfd16d65b68bc106522f4a2ccc36f229d165e4538c3a8b2b132c2648b908aff3a5c53c90048afb14dc1cc85ae8af7359c6b585f71ad1117e22f8409238515e606b84208aeb01ac0338d1e8ae70cac3cc91ea8ae30f0c89583be86f71224749922706f515be3b9850a8ad716ec3df45618a463b522abc64b09c619e2108c2110afd154e93f8623201d14ce245842b09923cf2288c5db0ce914262dc90b483e318ac2dc81f08a0718ac0d3449581da125203ec07d0d3222a2280cec713fd13ee008926689f330142da8bc489d705c40f344e787c23afa26ec5c90b62425a26dc021002e041226bc5f51ada17cc6b744d595ba16fc57d44cf825610a486c9254896f012478144ab917612ac46b44ad9d224912255c2e5117112a67b887a6894f172c0b4448f9a1a1dd4316832507f61234804850f029a4322240c62d0c5e28a223fc62d0c5e249a23ec5b914a111ee5e185b1178911e621c9163032a13bc25f4473917e03bc51244719fa6450a237d25325410a263a9828888d711c45aa446181ca0bba22fc0e902811176172866888470b943d240ff89a62d3207ac0f501fe0092185c0d506151066244908a881718d437b440987224a8a203c5b924f10f7605d8da887b30fac2f5417580ce3b3a0a1c17502850f5e065929087ab18b485543d38cae21da1e5c5b311490ece2df83b2875b195c86343ab8b7e36c211bc5c1046d0e7e2e09156871316cc81e4387970a2e742668b92870b12e474040df81be33041b8836d06d232fa06fc0df070a0ddc1b98cc4870b389c1bc8cbc81bf037c71443838c3a18940d6435f8a16297c25543599e1a39221abc4cd22150d563ce84010eea425c53a850a86a713c47dd43518b7642ba0b4c5bb02d107be0f781b2869b18b4805434ba4360442184c329061245d2196c49d1d660c5e92c80e108a50c3e24f8eaa861b04ac617430b87ca41ba184d1a50a7d0c1e291855881bf) (ReplayFast.packedGroup 6 0x27923e4c7c9171a2dfc2438ba28f931f248b8848918291f265f58bf68f472e345bf8bb920722e8a3cbc3291b5a45d22abd0510641138e31687bd0f0a0ca429f861520690c3e8a08bb8858b2f5460d8bab0f460ff4192837a854f0d3c1bd429f861e192c14f84e3058a13841f5839d054e008409d429f85ea155a05ac7810f2e0a7c05a47c595f61b2c57b4713834e29220acc159011a105428f449189221c4a3e1c27304e2153c19a833d00490cee19c929b067649fa3b5c2290ed51c4e24f84570f861a8c3894667a1b6199a3e1c49f08a6049c21b818d02211ca632b85251db10afe4d285b9135d0aee1fd8a5084d72efc1ff8bf282573a040074129919e2b04393872904d60aec15f8b5505c604a40958b3b238a138c85d47c197fe2f0c2b08b7e8b6f16dc2d889d28f73100405e47b188022f2a3d1cc47069e2eaa3d0c1a717051e7e87d82d28f332ad45588ab30d962aa218cc361063211420c2c62303091e562dc8d888f2700b444d47898cae28ca3b9c1a7175d1a46034869088c30a8423041df8c56077a11cc65904711dbe32a87a2841f0e94107431f817e3d6a0c2c31f03091db62df923c8ed702ec74446838c5e1a0a3b0d1cd02e91b2e31c86ca8423187c108475f9c5e37fc2fb8e348ddf02b4377444f8c520c5422792148ea7189c21b843520ce0a423a3c46b0b8226f23a2c329064e2b620b2d1b7165502de5098c43155e311405b8af481ef189c854827101ee05948e146678cce2c72275c4eb0cf10c3621584d306191d0e0bd914a8e8316c44bb473b8b92312a2cbc8b50b2d1ce60be817b0cf11cde09b84c28e6b03bc51947339a9249dc6838d808cf7196c32b894086030c0433d8b508e5327345a880b715811c9e4e68b51041a2b02392c61308891c7e1928bd68e2f0b5417e44f9814e097223dc47b0b7613e238ac65b0cae2b120e0c437038107363eb840a838307340e080248e27049c763851e8e2329ec007470f8f122d1a386c3c7081f105c20780ae8e07029c0568194861f192c17c830e8df303bc1a646f78c1a1312368c65b0da1165e2cb8c28836306c42d546efa032495c89d4333814a3582179c4330c51040e17980ae81ef040c07b40f58676114c228833301e90cee21a8e4f01ea0cec22b46e3878612f4040860c83f30efc0fc83c28daf05fc05740f781ee0092369c2db02d51b4632b8af88513109c0778289088d1aee95084f68d4307240af469b84f218a210ac2e5241e132c09582148d33326c25f46478b8222b230cc3990b4d185e1c384cb09a62e1a2ecc37f254112a609584a88b370ba492d8bac83cb2a240f28ab68b0b4204111457f8c5642522b5c4f703cd13a6350829088e349cc33b41a79cf612840d343bd9f3e3a9431f867324e50c3e274867885d718fc8fb82eb03cd0c0e4f081b914850846311862704210bae05685e881f7480c18780fb093e064422b851f0a32010c1de80eb0d750b3e0648092834f0e0458181a7059a0b0c5858b110b72484c58482cf11860b5451380ef0f961d448229087160907a60f485ac85d317042dc89e4859f0b640d3c381034d0a9e27191c5231a130212ac265084e18e429183d4831f176c6c28395054e063c17582551d4e0ba20c7c5db072a06c40c742a7814e02b436b41f186562c020d3cb03162215ac2c28303156e069c16682c31cf612145858b090b7207c43de87cb0eea1e143a88471138a0b3c4a38587161a1aac1d68323161e0a9c74b857f219a2c1421280cb011a03f42dc87bd0f0a148c8318639036a396c130829088e3230c16d8a2708e203bc8228b048b0b2c4416f82cd0586496c58587bd0f0a0b74167456b834e0c2e31f84a3061513867e184c086072c4427085b9034e0b341618303098e138c3ce87750ad62d8c5bc929922b115ae16182cd034e0c0c27184e10b7213b43dd874d16022c248b591d116090c0e16681a709c20c0c16185b923ee17143ce87ab160205a458444e1834e0b341618b7b175a2dac369879d0eea138426384e309da2e7c5c4848722b113861618b6b0da62eb43ce87ab23ee17141818169173d0c0e25184e306160c0c30f84e089330cac2dc901b0eea1eac8ac8d5f02d1069e0d383818b1e251a1a4c4a32301069e58181a7059a2adc1a4838116222c2c92d82c30f7a1e14167c63f138a289c0dc91f30a82411c5878521161a39ec16785e32412126c7414381960e2c44166834916160b341c0812b0b7210a416187bf061a1c04263916505c64874513438185be230a1a4cb0716162c442dc842905861ef43df87851d421c041a4812b061a3fb4263837f23ee45942e282e3212e0af41fa86171fea14fa1a4c2dd11850a7e52b859a834f2c0458181a7059a2c2c14f8b07065616fc1a4869b0b062ec214fc32b0b7e18fc2ed829f02ce47dc2c782e302fe0e0410582fb093215ac3bf87870e021d4415d8eb30c321214222456b865616fc6c4896689332b345688d890f0e1d4494c912687033eac368922a853f3af42ef86470a62176473686e30b0a0a7a0f4c6e30c51069e5808499059a07a41c08b7721aa069c5cc438183d20e041a48b02870307a424c8bdf16fe1d9421482c3253240d20f4c49917be1a641668b7b17562e541c08429175a0b0c2b587ff1cbe1c043ca812b098e431446f81e917511a665698acf15962b341a4c32b0702))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd41a683d306461fec204819b0cd608343dd874d089210a4213915f181a464c60543d3816e0b6c16e83d30daa01841e391cb07890f4e16a8587210e040415e8afd05b61bd41a680ed016e0bf41e983bf0dde0dfc18787a310122c2a1e9d08701e60e9e9858110869b07944de846b02ca122427142bd820202dc53382d505b60b7407980fd0aee0af436a806122fa23641a642bd816e161c16a82dd05b6040407e80f3057a299c2bb820911be04a4011834d8b1a1fea162c1e508d605943a384e2857b39344548816825322ac12e80d7078d02de16d82dd05aa16342c388d1069a2bf42f381290522189c130862104e6194c2c284a10682269484380b7144a17641d340b791a22bf417e841b134a09ac3df878b0e0239541a086ef0daa049494f8d0b057a02dc4568aeb16461f1416240b7883602dc3fa86a51c190e2625581e5137a175c56141298b0e0d3416d858d05aa03b4843810102520e243e687a3138a2c2c18783d287130b7416a85870b1a03b408081290682421c1a685e705b6234420d82fd01fa0254377811f024629a4827836113ce008c1128389016e22ea377c85306c60d84053802312c90d3616d858705aa0d3452f426b8c5609ac46b434d85aa0b6c2c68587210e1bbc46882fd01da04041a08a6505860b345858b030f761d341a68a7922d62c2253cc2c31c1e1b241958b6494cb1634080834105aa0b6c2c390870dde106c17e80f314ca008c1b08853024629a68e78a691c1a0db47054a6986d20dcc70a4a6585aa0b6c2c380fd11be16862bb85a100e62002377c6ef14bf0a44312827111bd1bbe076810102510e861d092490dde45721adc05f04110c6e815897706360d6c15a41a9814e205c12e81a90411295e6f48dc1045e34b2522c8db12c9290626f91a08e4f1c9c6f645418a4615648208540947b2b945fe8bf9209227e2335c2fd041a1bd4493866a917f22fc5c04927924e46146be48bf917e27623fac3290e8a0c9c45a8d5717851d9631387f4874f0bf420d830f144a38847098ded16062c2c3b283a724ea275a512c1e505fa0c3c5818b0b1012384c1958b6e941b072c14e44418f7a402481a8785088119ae57e879d0fb62cac5f2866a941314dc46cc19b11b1236e05385ec8b43179c2d088da93bf0814429420d8c5608324decb39151a0b9455d4927981245ec60348cb8caa3ba2387c70f11951e6e3cd8546869b0b0c242849b08960d342138b6506562e223cdc92720c60cac2da479987320c8232fc62b0a062ffc8c98c04825311ac4de816503ca2b0c31583291b121e1c3c187510892184c3dd40c38dea2bf43dd865f0f7a1e3c385879b02522ea45d58acf13be030c5d6412982521e62464ce4b1d0a21ac46483290a462ffa502cc71059a314c1bb8c6c8f8318ac3dd8e4b1d0a1e0c3b287c09387148c592473f8e8e2794561420d8c5a31a41068bf88bd7149472588c88a4b18ac3dd878310d6411c292890f187a1f042478bda84d718b41358c6e8753179c18789c51b9237b41178d34816f2bf4315865f0e161f2c39f87bb0f0602dc45785eb1a5a3624706850307522f6a2abc6250c4e3a0c2ab8360934b07942358ac3134a26c22f5c5eb115e36245e648c18caa196c62d88c115be01e44e149ff814a25924f9c623254a393a4f6c5c113cb148c43547d99b8a34cc6fa908f0fb126f62dc85bf15462f841728adc9363148c29f8561134f0ca458a49a58f0a40c24bcce1d196e0dbc70b49179d0a11aa137c26f2386066c48b486b8c5621aa4bbcfb7205606c24bacb5307fa2c5a4b7c0a504b925a617e81490956214a4b3ccb706d6385a4b2c25d251d250610e825a924f151c823832b17b9245e31288d92385241e20480c50049237e10e881691bb0e6495048db8a6e200474385ec91b30e4c2d648d78c5618b45fd473b8b8e1cea469ca69097d234646885bd0b7616e44f648d191a228642e18bd691a316fc2e089f28e1f1c3c61884c91849232e3878c4091932eac5d88bb71dee2ee2461cadb15422f544f690b917b122fe54d87a116fe42b456548bd96d22de2456c8ad143122ee5568af3186e28348568c3a915b22b455a471f8e3e2fea45ccbf3064a2f2a45ac327065227a2457c32706522ef21c4c389047630e23e6c7cd176d22b66288bfb189a42e457d43899872174c57a8a130712310a454ca670aed21de5dd8b7307fe2e9a30bc0490c2d214e43b885306d60dd470a48779c1a32c41b78e0a82933254644836b19ee000c43b81491a99229e87682b4914b0dd41b78dfa90ef35641b58d5a90bf16cc2d889a690b7216c1fd840112f1216e4cf83fd12e52166041842090a732cc1b38cb484b73a0c12d47d39d0641a4803430f8fa60c3a2d7c29d23d23e1212dd0690b5d06ee12d81ba902f001c2d448018b5216ac03a85768ff7011c1a347e990be214c40b88010fd233cc42c46cf8a9a185a2cac6cf0b29185e84883468b2b1fec65243878c2e0e1c2ca8ba68fa32e943e888e48ff732841b38ca28dff0ac437f87fa8d9f1b3c1ba836f1bb11b3e3678dde805300ac0148002909f322c647836719191ffe655836719591f4e79b87d28aaf155c26247fb9a4e3e947ca80028ff3172415947f58c4a0c823ead04f20d247da106cae5041a27e23e9d18917751f4656a8bbb153e08545cd47cd97762e0454f8ad52172) (q (ReplayFast.packedGroup 6 0x16349148341034e046c24282db08aa414c8fa8149118e233446288cf09322352109ce7b090a16340d392290682163c909841b0faa18fc2c982db050204fc21b8093042606d40df8203040a08741ec8149075610c46578ca70dfe1b64427443188020ff447443d98e060f62109c2db0c7e484c73d84850b1a069c914858f11a20a4422186270c4a09c4139805f0d4e08741bf88010b8a084c22f84e3165210c427189c288bf2cec5a28b3112ea240a22ac2db052209c413989ff0221110e16d82910c4209c40fb843704ba08220f4c2db052206fc0e48443043a07a4229c6230a6e429a221c61f0c3a115492991e920ca16b221bc0a5014e15aa218c4e30eda2c521d5c8ff11e223b41d5890a883f33dc936800287b339f427543d385f611c21cdc5a90b5614dc1cd413f827e05dc0bc8678826713cc09943a9987216fc5e743a1937200fc02b808d077e029c8d643998396404c506804705aa04040798a6d043a16ba1c1cd431a52324469f8d3b1f92346218ac31522390d963068798869b0c9419488ea826309b478c8130868b00741a390b2849f00941cc824e8637200403985770c320092098c26d02620aaa189cef724721b9a178c1bf0c1a237483342cd8ea619fc3148e9909d10b16291855a85630fc415a426b8a624a5a12dc5b90b82287a111c8d10f39084e32c865b1579083610685bd0b822d4a106c9d30b7227320d4cd791699066e315928c82b3326488b83750d8d0506870839505690226044804a82530e0c12d40d78caa138a06ac3a108dd001e2c78006818717042dc8a12816f05bc18b405b8a721682003c2d505fa02dc2c380c303ca001c2c6849700b6035425186530c3e1884229829103920814093834702de49aa06ac2db05ba0b541478047094604041a087fb02b2066c1d4405b8b1a0b6c16a81410946194c30f862108a60a440e48214800f0b5406181e50b0e02dc17e82db0b1a001c14781bf0426128c329861d11be179c8f7830f117e384c6b984431c49001e06182db05aa07942c382fd05ba0a0400385e7061e37247098035138a016c65d86d5040e34d41198df880b703dc02d400781860b6c2c6859b05aa07942c380b705ba0bc4329861f0c4218c42288291059a001c08f8519098e1f1c58940078ca6187446f81a9056a001c2d480d71cb2147c73882088187161c05b82d505fa0b6c16e8129036a06fc0e5826b01aa2bf437a8223092e0ac410688c901850af6273836281ab09ac094828b0392072c0df8587016e0b5417e82db057a085424b82b105e208141a680d512cd08567c68215068109ae094828f016e12748134213893a115a094c0b7058a02dc24b858702520c8c2c682d505fa0b6c16e804702822bf437a810106821fec158802300420c4c188819b0812128c109820d02b20f0c20a80c312ca047c10387d904d60c6c57e850323263082135cafd04d60c6e244865e84d7309c55588f715da12a460741418b1a0b6c16a810102820d02094c0b7058a045416a82dd05b6161c2c680b7092e09ac158812905fa1bbc938831b0a2a28141a6834501850d367058cb106e2383a1a2c5e701aa0ca44938e24863702dc24b82f10a320c260be914a85e3128c05b4129816e04a4162c2910c42394a094c0b70b1a161c16a82db05ba09ac08a849705620bf43778129036229141f28539056904a617e849705621bbc00383df01ae187472940d78b5204a472c841f01ae0822094c5a91cb204a410442b188d62b0c0b28747137a148c18440078b3e001a135c49d2051001e1ec8006828328243fd40f78d261bf415840d586ee0da465940bd864e269a05bc2d505b602dc0da828f037e072c0e480bd14ce0354111858701ee050413582fd0bce22b4393873b16a109ae37a8afd119103de72788fa81ab02f405b828b0392072c0df828f05b60b7416a858701ee03547c68215868e187446c40d5836a035416182cd0b362c2c3de8785042a094686680571d2d08563e8906311c22b4454e8b97176a08545d040d5836a050415e82fd13be4c2c02b917d219a03540688af1027e237c0a4852105e221ac467414183ca11ac56181650e8e411c19489170f0e195430987510e422d3207bc0b7037e072414789f311f502f605b81cb037e06d416a82fd05b60b7420d88d1017a2bf411185870bce050407b83410bd622b458588bb147a100446183251c1903de16a82dd05b602dc0e580bd051e06fc0e4828b0b0e03dc27d83451c9e0c54328845282831cfc23540f7a3ea106c22a90190cfe10d421b8431028202ac41587e906ca08144b440bd85b602dc0e588d105ba47d420d81c9037e0a3c0da82d505fa161c05e80f704a2230413587bb0f060af44ef8b0b0f362c0a15ec977063614dc4a0425191a207942358ac3134a05944d886550cb6421c3c38b4d15be2bbc3a8825081ef27cc22a40bd868a14dc46f40b7816e299c15e82910c4a1f0c1a682bd052202dc53380f70b0e188431382d505b6161457e827304e20bf416e86f5058a0834329848507a6014c36a84ab064600f4092845f23d233d41e187bb0f3a0fd439687ab06fa238c47280bd11c112ae1e383c52616034477343d3857a0a442c382db04e609c44ff9098858b45cc162434d857a0a44138862505b60b542c388de857b16342c382bd05aa2bf4080908701da02dc17e82db05ba) (ReplayFast.packedGroup 6 0x14f41a0841f0be509e608e853d0b4217d413c8209036a126c2c3830f0656411c3c282d909d718ac3de84378caa196c21a84ea861f121416c85470f0e1cc474286550cb610dc5ad427992de080c328858704f23ea48dc427985b2041c13c896f1d86045c08d857302b909e62e185f512de042c126853d0b42001c31582d911a60bfc155811704ee08742d682790b6a08ec2be80bd15fa1e7418791528b87236c12e45b584ba236c2be85af95fa0a8e31587c10a060a8a2d6c53d0682055c025432b8a7a0cac2da42059f3208142d34099a00a324c04c9011066605e42e842a38fae28cc0dc8a210546288a2d0c58f11a1167e3158ef4854728745088c11140506c61c781b084d31e0415182692229166e2e089148b331e043a584450896185488943078b8a0c1a2c9c53d0ecd16163a887208ab714fc6c48615088a2f02195c32b164900f601e83468a8307740d18f6685630ac42d3453b8726009229bc38f036214d61c783e5077d14ce1ef919a8437222c2d4821b0049076e01181da89f713ec85a449f893e147a05ac5c5016914962dc85c11375145632a8659133109ee13d82a889f70a0c43544eb8e8a2b22274c65513c90ea62dc83a88307060c77244e788e229f42dd8a4c89ab127c6a9445584ca0a2221ac53d08a90aa629c82a883df14d40f7418587d606120a3c435028d12a605186e285d70bac7b144998cb214ca1e6c3cd0b31047e08f86a286af18d41ab448f94a62a042b0871288fb16e426a44718b7e11f222fc5bf0b722f8222ac32b064e1e82229c8af1171110e13f90e2886f2b5c5778adf17de2bfa1d7c69f075e171490f43ad875a2d8218dc74b063510be32d865715cd0f660a68c891f721cca0f7c27703dd0ef65318a6114aa304452c43ad96b62c6c5898bef16710eae1d589bb0b8629421d5c5bb0b7a26d21d0c65b12890e661718f76869b10045d383fd17a1085e48488d2813f0e54649809f056a0fc405684e081d30e546498099042e009430684c3200a03a42e741e5937a07941a78ac2831b06340c98f98824f049c0b78110865f18843138a40853f0e5464982b511b60f942b8410d821a0a7a18dc7250f390be68f8860883f3105c0fc42bf90be0afa178cffb0c35006e00d801d0a750bae0038f6c859b006400e843e851709c427b8257015643ca138c0a5140d085644e85c7113d08161c780ae839307242d541eb8292251a0e4c5e5015d06fe1d485bb179506ce8408224827b2f742df8c48826316ec2dc8b1681ab10a44c440a9885e0cba018c32b0d71001e2c3908705aa0b7406a8007027a06fc054810101e6191435082db04da08842c7858d006204c40f581fb120e299c0d941318c8a04c2054c1bf027a001c322858f04da0b6c06a858d0062404c0e481fb14ce0aac05491d71f1a0be40468204837f04f406a80071cf6045c322858f04da0b6c2c68031202606fc0e48a67059a3e34138828a827b486c003c00701aa163c1de82ea81ab0bc410a8031027a0b6c50486450b1e0be435080f31152035409842f98b1e00c48098a6705150bc690d813c842b00c409e82db141209b42c68e7b24521a8410a90b305160a3608b90128517041c833426f8c72057a128ccaf114a1ffa09ec2db000e18fc2c780312426299c09e86270c4a0a34145826f0d4e017c1ca8442827b001c90992290c7e163c2c6803104a2072409e4251842a0bc4128843685e302348be429fa17a0f0a0d9cf8d03660094138d0e300b207e20d9c02303d60e840d94205a1c60f120f4c3150a9d00c616e803083970ff43d8403185aa00c20afc34f0a8100c68438030815309b480981bf0396072416640318062001c05481171d6502a60af8031000e09b416d82930502404c0df81cb039247d43228eb3035a07ec10282ab1fa602a41668341023617cc6448149055a00a4886415f83d20a3c018800702be00c400381e905b6163c322813101aa03cc02d41e98062001c809826d0c8a07ec155817b05fd03560f588de81271b748b24031a10e00c408b8e7a806f315463b836f18e900c616d81e9006209b432586a12026405c04a81b5037e27c401b829f01aa163c73d87d5040a11c40d38f8d020e046c17c813b0292490430d88210a4a1faa01bc03104da192c3509013245204fc16d8095202e069c0d68f8d1cf60814229403183d20b6c049827113e2035490981a7006206d417887150f8100c60f482db044239ec242809304e203549098341034e163c4f88455006e0494178803104760ca445a832717860eb45e040318a060c6c32d8c6318c2317c62e803118d50c6e271865e85e327c436888cf16462d142478b1681ab10cc06a901884e3072c80b86270c421894139854f25420c441ce924907d619d2049c58f03d20b6c14092290b1a484c73d863f0faa285c1a081a708360f6421b8485027e024c12e87e704e206d410281490dfe0eac4638431069a32fa138c2db052209c43b2896500be470a109d1f71f3e3a920f4c58f03d2084c80981fb037e1a84325826d020e0aac178831b05f23dec03a84e083d3084c16d839903d2404c35080950c9604fc73d87d5040a0d040d3845382360bce0a485f283d31a84325826d03d2114c17941e984da07a2109d2290b1a1f541a0821308be017c10282910c4e189413882731ea611be1b2802488bf484c2c78e7b0faa))) (q (q (ReplayFast.packedGroup 6 0x7619383590ac1006e90d90870b1e00d42c380ab00ea01cc29e801d254e3e6c2fa80c50b560b3400d81d4803b00d405180ab0b1e10842c3807500de007400880070a7a08ec2fa834707820a0c0f0886710ba1b0443741e1905e08e419481e0850721a443d832b03c108ee315880b1102221443988611046148c32d8265093221e484f886d065208ea01ad21b006908ee244823a84b7109c244888883e316e427141cd8b72100428587b30bf506de32d83548187195490240358b1e00d2054c34f0c72443c74e874f098e1e441838674806f073429f4035a10e161c06180370bea001c0f881b70b7200d419482c304722e845c38a3f084e18e40544239961a0a0c582403596420c8c1d28b2504720b0c5ba88571476215401a42398c5619142dc8b25080208e406d8bed1cf612141aa865b05ae2b8211cc4010c5619142dc8b25069e122c07180bd04722cac3ea82df06aa196c63d825b05ae2b8a12dd30b05ae2b9c8668395010a39dc27041b7818606dc2fa8b28839343341ca8e97010a090498581c883e317d4061858703e216e432280070a7a096c19481a705860a145d08b87147e27745d384270c7206e418982610b3d0a1616185b90c561ef43c28b0d20c6395c141c2c30a7a069c2dc862b084e18e405e80a91491096e2fa80370186161c59081f10646001c5148b1d164a148c2dc862b0a7a02f43d0834f0802038c11c89c7163e2cac59381b90faa43341ca886b18ca01042a040e381c61ee2111d0cd0a6e216474b41f1965206de1948b108153148c27d40358a4618e42dc886b006a06dc1418509085a02a2085c427050a1b2206dc6550b96425a061d0870bea036c2c380c3000e042c2dc81e103e21aac32d82c30d820b5c57441f1974229cc609842709123a4c271874f0ea21844305822283c316e431581ed0d561f2c3dd87510f0607c43908445090e2e2a085c0db0b0e001c0858ba5182e30fc53b84270c723a4c29182548217001c2fa80db0b0e030c29e8b59021639ec0d3848505be078432e825b14d6109c31c834f1d26099e3a4875508cd096e291825b0a861e1c3a88e931eae23da12dc283166e08ee213863907a9078600381e10476196c16b84728217148c085863304b6291c5c78427090e099a12dc27904b629aa13cc48d0c660d3c2668e9c84b712342cc875702522cda085c52317762a1461384270c72095474940c3a10e001c061810b0b7218ac12d8795251a1e1c32a861305861d4422286c1090a39ec60c425b974229cc6098a0f03721e5a085c0070b7218ac0f687bb0e9a1ef43c286ab1d0a454418186150e41030e003810b0b82030c29282e904b60a942468523084e18e4133d10f04ab1d3c3a882238f0a088a085c1e10c22184c161853f0f0e1d447498721182d036e2fa858716522c842dc86450c56095420080db1cf612141aa861122a21e1c3c0877b0f56142c53a85fa81b7095408580da84ab0b0c3558b7c81b7100412a80db164909562008c0317da1e542458f0d1c8d093622086110c26099c2a2423b8a4618ac29f928d0f0e184c8ca42238c5614fc2a1865d05061ed20f8c61522a107b6308861305861af4390413d891a04f46c481cd8c2616143c3413d8c5640241438440817b19542e581cc806f17d401b823b0b0e0cac2dc862b0a7a02f416188bd0f7a1a2c0f88b63094e1e82071caa70d9500de07180370bea001c29e865d0b7216fc1d48471178a2dc424681ed1cf60b5c24d858708fa2f2412a813c83db16e42df8b710bea2f14246853d000e11c422f8587027a16643ab812902162f22094c48d084e133475a40378c8a106c29e85f5068204a473d81a7090a126c2c387d5049a047401b41298bea161c843841b0a7a0d040f6822302523a12111c65505860d3463b4129800e18ac3dd874d0f7a1a2c39e87850d56140c29f85210c2a088c3e4827908920a1c094427997820ebc5be42238a7e185429084450ab62df41d78bfe83db106c29e834103c219541618c77236631120f0c62b0f7a1eec3c2874d1b122ecc6118e931801038e0718eb28253359453940e38bea088c24d853d01c6069c32581ed090a16843ea8201017a0a8a071c49b0c8a07b40f084850a7a1684003862b040204a411d832b0a46038c161886b0f761efc3a68e5504f206e41de8031147109e64ed89d923a2275a071c8b506520c9c5e380e3149504a6154812904ea06b413c41298552396413c81290b5d0aa631582c3251a27843238a4284f3106c29e83410c5600dc94687bd09c61e1452e911513f5088e24d82230a7a069c24285f50b0e047405e87d50a7a069c325841b0682168413c42a38a7a069c20d834104f300dc126c62b251a138c600835517e9088e24d811d0bea161c32880070a7a16841268209036a09e419582230a460b8c4359155086d09e66a5872b090a3a1432a83ac849b17d432881070b0e001c13c853d0b420b3c4b78203049a09d48aa811b05c6045c15182238446195416184351d6d088e1958523047618ac29e82230f7a21ac3ed878520e2123c21a81b913e90a8e29e8341009606b420d82a3006e0b0a151c53d068218ac74282a3251a0aa42bb86eb0d12186c728841e849b25bc167824d020e001c242853d0b4204ec08b811b061e08ec195843709d6148c3c2868b10d617f42e5848f16722cac14386c8861f) (ReplayFast.packedGroup 6 0x17cc05e8b571462072c59240bd84160c3c05e85b10e6a135a05ec255017a1be40ce430f8b962f8c0ef82850bf23822186c24907890226183852d0a96041c08e811701120092183c335067a0992181c5b109ae241451980ef17ed0ba647c80e312250b8e6538ed30b29099e1a1823b04cb041c012423b8a5e070c2a7422d800a00344a941cb8b621be2006d0870b1e00320e4cb350f722cba074c52b22de03a2006c58d243600145a985f50392106c3228005001a1dcc5aa8e7b090a161c3ea8b31039608b461a8bf308a60a9a116c0d7169e0d3c63d813106a9003600282930b0e08ec5cf8c35037e00320e4d21b01b60b7c00285f50b0e2d4c00280db052608b43b98b55166239ec242800501b60724538890117e630d407784270c720d3c1338446839310045a780e316a20b5c1a7826503920c8c1bd8b2284cb099488384c9167509964778ae50d522fc2116c22d04ca08ee11d8b3084cb2e7c61a8c3722c20032116cb310cc208ec5388b9f12022fcc61a80ef0912109c2e5834f088e1d3c3a48791045a446c2cb8521013d08ee58586610476099206dd21b01b50b3e4c889b3135625ac79c8e3f132d0b362bd8f391ad50a8e927927105450a7e295829e855f2bc44c5893f132a226418689a0855314ac40b42a3a2f20efa146c40f0785088e1b18e3a8383051c2a981c124fd036e06d8223128d08be1178de68447036c111800512a616244ac422381b6088c914908712a211fc14685811cf612143228401129624544aa894d0b7a441c1aa84c70cb6474c49c428d800a254a111c0db128e0014111828d168a16245a5428d844617d414685890b022d845ac8b29146a212c4248129210e2cda094c48d02510a36322800516a6160c3299087090a2cc4132ca2f16aa20f441f8b4f164604a626684190252441c3f087570eb2100c1fb86690e961ddc822850d01de3b6a111c0db12a2421c2fa82230802036c2c082a3051a16f413242a3891a122c58e428d8902100412d895a84cb271c4e489d5139e1334883424d899a0a12111c00512a6036e002858f01b639ec91490870b0e163424280d7034e093453e8a19187230745fd8c49084e0d3c31c828d185a0a8c26391f723a645942e28afb05c6196c1328d57189a0aa47f285a10a420e5450486f323aa1fb411142a995f6196c59f86f9206a2f5c485832304450a8e31c834f17f6444474e91070eba0c8c38f83f50b163a5c626428d8c720d3c21384c9183e444474e8bd70eae1d6419187630eee0d7a126c58d000a161c73d8485168a2d3c06b8b311646069c2008645069e18e488384c723ee17144e685bd06aa17ec308922481b71634126400d8b9618cc32a8b210c5a036c4659089080a20e441d82af001a1bea145c62d0c5e28ea142c50b2076463a12dc65501b622c476542558caa036c3878eca849b421c00285f5168a0014585858f000a161c5a98005049a16f450d89f9142a17fc500424d800a08ec06b824d0caa2d52126c4011d962d542668b30847712345f342398b6e27442de8b5c842f012c7fd413d921a04f453f420b8c5a18bc52a8a3314b2298452e80e314750786313821683ab18b40ea41df8472249c5f288ca83ab18bc30741b78c8a0cfc22683370d35063e2e58c4e827b03bc5fe40d78c5a18bc52d4005a4360012062c99104b626ba00dc51512fa22544bd893d061a261a002c00505b6006a04cc1a71625006e00d85f50132160c84380c51642266c4c5892b12c6148c31c842722ea0ca412a40c58036251c2fa80990b06421c3228653090a035c00d80c512aa00d44a640c586520314494893304f224ba062c3290b321d5c0628993135a109c1a7863908cd031619485990eae2554094894c8133421c2fa800500360264062897f1316258c4cf832922ea16e43a7874d0f0a077a062c01b0a7a035c09e80c5034e063c498899122ea096c3a489af0e02178c94382d71d4a082c1cc8942831f14f40ea81a6818b04f4062896d03aa26ca0a0c5b903da02a2062c13d018a256209ec487091a2582062c0c5128d035e00d894a815340d430a857e800b02a406b8005210e17d40a0813c800b02a429e80d71cf60b542428109034e421c2fa82dd0c8a18ac11d818f0b0600140f0862b165206dc55c40058dea2344298927d0bc6001464984f6831f14f400d85910036191429e81a71cf612140c785c100360b320c7c62b1c960a14194824d0b7e0a2c0c78a03006a28720c7c5db031d0a2e4f7803513d50a164fb89fb13fa00742ed89e9031f47dc0c7828a847702a406b81419cf606d414640d78bea191400d8653090a035a054c01b0c8a08ec2fa81410b06421c054853d034e194c24282a30b820b32054c0a9027b272c2e082a881530a1409e85c1138e273c4ea80a9139104f616783290f2e28ac09e8b32859f2cac2748b2481af251c2cd80d6859b252c3cb894c8283006c32281410ca50aa65848b210f2e2cba0a0c485028218ac4a5824d054b252c19489468547246c48f803512310a1616189c513da2c32141c6550741035e4ad80d7129508ee00d8592847318cc31a8be883c30ca412641418b72170449041358996264a04cc01b2185016e09a805b013104d60a0805ba02204d402d415f8372057a0eac1f1065207b2085c6390215031632a81f081530ca413c40318c5600c201ac3290151)) (q (ReplayFast.packedGroup 6 0x12248884183898605c687e860c829b0864154414b8272093a06dc63f01b616420a4c5b1230d04fe2668eb1081504b61f186d681af18ac06b4129894a13d2083c4c9099d02665888107144e18bc00282c31512251c2c685871616026458685b90f7e043e2e586371caa1e2c83882970589042e0bf8f3a821304048134107800e251a082c6410b21036e944925104d503560668d7e818b278c16940b98342476a02ec0b900b902d616a80bd0b06160416e8e7b0522189c3128273242602d475291a323ee1a741f6928508da1aea05ace7b090a069c31f85e30cf648a424d8953016a03144c240bd8462084a05ac62b0b720d540f88b2081630b64110409f8b120b742c781d6811f104c05a86088113029417d407f82e205cc8b24059814a097a028d16912b501361528952809718ac316898080534c2c08781e68037413c8348674801b0f942f64009803e004c0ee400580121fcc2c68009000a2102004d087001a160400482dd0035009e938836320d20be200dc009001a0b6c00d8e7b022e1f5473d82db0b12001c2fa864504da0b5414881c503a615342a5861b0c52041c08d813f087e0c7490d811d00960efc8fa81eb0be5006e0068009004e17d407e80f31ff60a3c003864504da162490d80f30a9e113c18a829f0035009e90d8645001209b400682910a9618a421281c503a6186c0d68653090a15342c482db05aa17d4132811b1fa6047487190cf00960efc8fa80270be6052443b8028804f2bc4013404b80b2106a013c239004e34343ab87ab00962c1459981c9166d012e31a846508ce1c3c1a78386804f179c27a892703be2f94641401b928e25644aa8951129a038c4ab400d8012001400389528013486c06d82df045a1624843822d0b02191432980db045a002411d852f001a06dc536400d81b608b4004800d090a1914011836104760c8c13b81c30a5e007c00a8227000a0a4c94d810500360b5c0848629062a04ec2128e8d01d2082c02584c7096a01441e18ec71cf215e41259083004e2284026889880a30214057404d809a0b0c05e404d8802142c3ba874b088a2c9c21785b106a9012e2f491f680371214322832303d2027c31482d715fa109400d8b21169240d42d88b4a80370c8c02584850212046c00d404b96222d8459b8b2904f22d6200dc20b0bce3f4c57e804b003602f2025c3b70dbd006e57e84010646006c2d88a33164e11143a7874b0e5e1dd41be850b009a131c27083bb00521d84174890f025223d200dc25b206a2caa004c22d0b02421c0048e7b023a006a022c41f192a0d9c014c14b00a2362a00dc0db001a08b42fa8089001200a432281f3020e0b5c084813b1cf612143ea82930096011403b81b50836006c03f893b12c2257c22a892480ff052442d823f0d9a0b8a03bc11b1cf5012e06d800d045a17d404480090052041c16b81091cf612143ea841b044e153c14e85f31ff6082c08d8117009601fc12f80af12b20f2433d810b12a100a60f98e7b0a9a047401440558802441a028c14b19fa3542014c10705ae042409d82270be612b41918e7b090a191400282930236009c0218fbd054211fc8b284c700522c24161895d06a225aa014c85b12aa252c153894c804f3224014808e803711fc44688911126228444c865b0b760d52004c6450ca6036c16b800d0012036c11685f50112041c00d807703e6009c0e8823f23ba09947fd80a723ae205c1b191b915fa2564190820b06fe1d043de873d12920ec44a84027801a08b400481f30212153c17f805080373f4c08b811d020e0034322811b090a002406d822d0bea022400d8027016206d40e8805505e209842ab85f30292252c4b082891249015620d829303aa17cc2f38c890e6600a4121823d07ba015434686931dbe1bf476982ad059a03bc23d81df130d02c610b854e804f3f4c08b811d020e003408d84850012022406d822d0bea14ac3e9829d03a211bc4ac85f315e205241458b09070e0d444ae401b801a07ca004c6450ca6036c16b811b0bea02247488fd30036009c7f1804300120ccc37b40279fa60424748864501b608b400681f3004e07841784027895a089c0028293004e07442f9808f8e6605340cc81bd0d8a3b7c0f1401b823a003408d84850bea0224423808f03aa179c57891790646006a047c0d5045a14b400b8fd3001a17d404484ad03e6229c053808f0a9a106c05840d595e23f4c06d800d045a17d404484ad22f20c8c20d826703a2010c0f9847f0162179c00dc2cf0e82006c06a903481630a4c29588a7014e097c2f98c8907ba0f62044c0db045a0c1c75980b1011245bc13282d70812153c0848fe11f0e0c74186410b817a09440ac87f10fde060a05ecb0f16062c345828a270b62149c08540b1801a036c11685f5011245bc132830705ae047408d802122de121448388470c8a042405e8fd322de008448384db0a9e02c458481cb04c209149388765025a0bca122cffd164218b42f381b506260c0c15741cb8396153a05ec54f0f5e0c3c17f82aa81633f4c8b78021120e153c12a80b1048a462c1e340b1861e098426d8305036a0e940028313017a49c43b2838b025a1084058832b0be50ba648882e911cd0cae64481490e36107a189cb370be628d41448b28817b2bc433385e7017a256a187c7d307261d9212ac54f0c8a072e871830c817b) (ReplayFast.packedGroup 6 0x6e405cc58d107d02d616f81570c7e01b4033806b1a421a4411080b522ca3a9407587190d4d02d6033806d00d6348434880052099028e331884c81030b7c04040939a3635142aa8d3c81030b7440284a300ce01ac16c80fb092e1ff40498819102a206c24480810b02207c1948236812740dc263806700d63fbc38287070eb21b941cf8833107e209c41681990b022112040c2d9102a206c0348067108a0af41a78d3b02ae367a03bca2d0036268203ac0750a7501c671d92711c81006600c92528097195408780e8808b31fc061403b922203bc60140298326105424f401ba42639ec08e8005003500962b38f7d23ed006e31f80250052006c13980f3052204ac7bc401b9cf6009400d8181022e3f12014ce7b01b6069c0b080070316121431f805d00960afc4ab865706aa2542012d1650c7e0b5436e401b85ba058404c818b1cf6126c242863f02c2001c00280bd022a00ec00d82d5016a03f409080f300ee131c02285c500e20fc40ac8421083642c4014808105b610241108093004a470c4df4045800a0b54109401b851e39ec24d863f008a160400d854b03a6071401d8115000a046c16a8e7b0936058431f815900ee3f1484d802904e6186a022c03b051e0112049c953039a254203bce7b0936058431f91f703ce01c49858158808b001431f82d500ee024c00386d31f8900ee08a8e7b000a062c24d805d02c2001c092812305aa02d47398f590076028c05280a70426061c03880b905b637c40b5813b0956011421881fd1b6902e673d849b042601c40b0863f0b02152c05c810907a502d60b08007052202d4312854f0b2104561918e7b0316126c242805d000e04542008b2105aa2afc4c581a10cb6109c2de90348343001c16d891c822b001c02e8e7b0936062c191848505b6045448c891d1236143c7568e92822b16f44a8894b0a1e04543ba418b82c2001c4ac40db82c2001c73d85910936178c06d40bd800e0b5405e41878c7e15aa0b0ce7b094205820c1c6030425058600385830b1239ec242863f0936484c01ac94d006a2542082c1051ca5006600f801901ea1c8a0afc5c102bd052e505839c827302ec8384035928e252c026895312aa00d413c895a820718ac0814047808e1c4209bc1631ed504b619c81c0825705f40de41158c5a0c6a084c02306c9040e2d98728820316c43fc404980921b3a07cd08701a7128c90d851f0a320c24734801302fa0442063c589013103162f183b3042502ee29185b90b961f6c3ee87df0f021e3c345879522360d9c2fd40819d2e032c866407b875206fa039cf39036e19ba02ec4a10211014e2e4813e808f003c095404381be11448198ec0807f0fec1da90cb0ac100468f885dc801f003c16b82d50b1e16240eb400f8b1200140398011081e01cc02980bb00860b540078391070a0e3401f8f3f05a609f42c185ef09da044201fc0530176010c16a800f07220e140399167007e3d7c0238671058218a42c18e990221011e53782d2807f18242c782d7007e460c12b403f807e0f1c3048fcd00e6014c05d804305aa003c1c8838505b2004416980c504fa011c02e80d31f8901761e386091f9a3dfc088832f00f500fe03980530176010c16a800f07220e1416b82d907721b5402e803f0c12032445590e70026031a01fc2d705b21b540088f3f05a6031413e8081007e031e08884df00f711e47e2405d80860ee402980bb05aa003c1c88385071a004413a80c705ea040c02e8081019207bc327861b0abe1822039c0530176010c16a817d001d010e0298011008601cc20b813700f604b42604073881e010e16b805301760b6416a83c30ae2032402186090bbe48c42e283bf0646163c039895312460c0448a894d0c72057c0d340739352247c49789a30cae191a021c3c305ae014c05d82d90ae2032430480730ad2010c25e90fd0951010e1e183bf0086014c16b80bb05b215c4064860900e615a40c181390aca37bc164913881770e54409829b030e16ac0a581371f32103c2ce40118022427c1a2407b826e47fc39b4073878615c402ec0c9237d014e2c782c700a60e5402e916705ae0e34039807b0176087c303906d1e22420431f8643093e13f205dc395071a459c05d8609076e46d205dc719213a18a431f85ee80f70b64029839500ba459c16b839100f6029427284ef043e0054840808d002a0d1c1e38651034101ee029839500ba459c16b8391071a01cc10f8015210201ec336917e80f702bc2078609019245b202ec2d5001d014e16584c3086610ec02983c3078a01741a3405385ae0b641658053011a15c402ec0150c02130c3118c9321f5014e16584c30866187c16381f8809f13b48b2402f81f2072473d82d500a200bc08a8cb6805f07240e18e7b05aa01446ea804f00f637d405d81131b5e24d44ad87f1111e0a640808fd31b36423c0b0802f0d1a1a4c34a877d0d7e1bc40c5825309a20fe4885402f80a6226c02e8793005e371470783d7096e25e203dc1131cf60b5402881c90502070c6ea8daf037639ec02881c91a663f4c847807b203e089c0e5cf1101c106ee77588ab1b8a089c0dd8792836f06dc79c41c99cf644c20e1ce7503e906f623b9258836f172c2e489a8836b44f418f86e8835b168c11041a19cf605f48fe41898d860622074c62b0b721efa048c0910dda0cd407482e08333)))) (q (q (q (ReplayFast.packedGroup 6 0x26205ac375013102ce1b7809881630ca404c40a1814217342e38c508147311c39d8c488143063c626409f8c5a132c04f40998702026204fc4290edd01b60368a2c806f0ca42468037015101562f884c900aa026204ec6af221d026e33c83f10ced025e37a879c80cb122c1ab401d800a252c581801d0b1a2c8a00ec94b003a161c592401da3f22ca400e8b2b1296001c5148a8b247604e40dc816505ae271a00ed1f91652484c73d863f1642006c5148481090a0014545894b0b0e098c2c69087164a2c0c5918b1d003a038c29185b9162a2c9c24c8355163e196c55c82d7138e01942e286db1d49020e0b181370d7e020a000c0010369024e0008f448123000491a408380020282040c3f10ce602ca036c099149e0aea035c67d16c101a68de80b280cf006c38b40658c72057a02dc17702f2459201bc3290c22197401b403f865216e4315863f091a07b41aa4035968200fc4a78035163e2d0c73d8587167a1b0424d8b2c809f0014547403fa4522d0a01acb43018e069a011c22b046636f2008c5e70bda053477e400b9cf6459424d921300163a8c0be84f680170c2c9148e7b0c7e013c8b28ea5090a131c2e2800b0b123af401a400b8132006c73d84850c7e0c2c4a889590802073428587790d1605a42fd85bd0b621fdc4a98949122a255c16f8090800716fc01f40018022000c00087f1001648a4426400b8022000c000800b00d2019c2c78587109621142e58023106a3c140a784951065008e008800300021284005806900ce008c80e40038022201400187fd00ce01ac35a86e5073e02e43f84011800e1fc2001c003245201a403680650d663a8438080111fda12c4215908710c90046001801b0022201c7f7805a80cb000c00d8001800201a403387e5100a3fdc4164003909a004441a806900da0b5c843800310661c243b484b280b70b5c40e401180220b5c40840118022000403480670fca213400d88051fde1c2435b8ff7029e23f4416401180220b6c16b9087000201a403387e5100a20444198fef0e121c2c35b87e31fee117441685f5101d0046000806900ce1f9441d82d705b620444028fef0e121adc7fb80111059008e076814e8023053c076902e801700043f2400390223fbc16d88048003020416c800500020194034806d1022213441d880f05ca1e9c384870b0ed21f8c25787a508ba20d42638fd5106500060348001098e00440028811101e1e9c7848422800301ac00580030002019c0ab8d22801720ec032800300162114011800100ce01ac002858305fa34740a890251b4e141c6f5402380460042005d0870015008e0118005101d008e172881080230194426400b8aa2000c0008065249e20ec04d887502ae15d41a7886280070b7c058800102ae0b7c03281ad0006002c008883b0002019c6a28d41109610041ff85f71a56087412c896f002a161c25d91af00b62142008ce5900ce160c04e8845043a024c01189768017000c2d282df035a39640008067012e002c2c188452056024a005c2df0179000e16f8001010602d400580030b4a06b420d8c930285000e2d2806523620b7c0d680670b12160c42282ed000612ec10e82d1003e190c05140038b1e027c72c814502da087416e801502aa39a400180110aaa34bc6878fcb191900463b38d148017169400082df035a002c304821d0b1e007c0d780111e223b0c25d86ad21020ae4051c6450221002e05a80830b4a0b7c000806500d201ac41d80a3043a09644b781af000e12ec31486430c82002c42285cb10062094075880c8147019441d91b100ce028c283884b0bee054c68440a380ce028c69840b582ae0002041c00102ae000405a806705be20ec0d68083035a019c282849b1a8502f620d930b192646ba05ac0651076213404dc4cd1065020e0a98d128017221c266887080030b7c00581ad05be002c05882df00d2019c0008d011b4a025c6d1809d0ae6365c2fb884a8003002c16f8e59010605140348067016a025c676815d000233fc282883a8003000404d806900ce048c7898c86812f0f7c04b40b580d2019c299858302b621148158cf11a06155467c408380ca020c034800505fa203c408884d05ca366204ec6090b1e3c52041c00b0b4a0b7c032883b00d2019c2838083109618242c78f151d3e33b2041c3ff109a20a42658c931069002e034806b02ea364c04e800b016a3644041883a816b0ee41ef86990735020e0ba806900d6020a005c06b00d23654032800b110621f42e485cd0a3621fa005c06900d605d416f800b0106364204ec06900d6364c1f5817500d201ac0ad8d831076141c6c880978772032c20e40838a0e056c6c1406585be051404b809d01360194034806b0cc2006c31f80b5141602f4041916523ee06b40ba8d93000a0224221906f1b06030c00583a31b22129428384d90ee20622061c17500d201ac2ed90251b22141c41d4083817a02d416f863f0186036c75280ef000a020a077c06b00d2006c0b387fd1096204440280eb8b7a3fc2041c01b088605d407584f314f6020c09740eb9cba09fc74040db800a3e7a061ca0b0c7e01a40338e59044216942d18ea502fe498479d868f096a020c27b8cf11a0611d48e38fd119f102f605a80bd0972050a05ed16502ee001417d40b585be006c034806d00d602d46c7821d034636343fe88050fe2) (ReplayFast.packedGroup 6 0x2f665d8ca90bee32d205dc00703850126024801d20720242024c01b000e256a017c153000a00bc24b801b0946394c32082d500620bf4024854d057a028e05180bb196602f470b40bb8212045465b40a39c1e32c40618e0a8093125c0188e530c82128c002801b05aa0bf402e802f000e041405182db0826012405d40a3868207f47078cb1018602e470592711c19019600d800700b601944d6402f800a125c015805d094600bc003809101e6252a03bd08705aa00c4002801b05fa0a040948153007232e46e380771bee03dc98240778056001c00282db039500e600d8007007204d44c54039800e0a0426484d300ed00ae16e805d00620b54002801b000e0a4416d86270c4209cc8438e531fa6028c01c8051005500e6788811080570b6c0038915003604a414886210ca6121431282610c4e0b6c018800505aa0bf40038281050600e40158987114624dc4c98107128900ae2658d9d1ae232e46e38df7005608d40788c7320b9028e051803507d246647e240398036001c16a828305022c8455f8899131601dc31686851aae267409186a712e60dfc07d80d88063001c0a6803101a23e3c0318039052218847298500829b0b7402e80071be2001400d82d505fa05347c780631afe005401c82db052218941e3854f043a01440fe8a5712290536843814c829f001400d82d505fa001c0d48cf511310536066801b000e053407c8332829b0474066805d000e001428e814f029a0556590802f01e6262a0a6c00500360b5417e80070299053e066811d0a3a029c05280071be2001400d82d505fa3f4c088802104e60d7416d829102d616041c4814f19ea23320a9c2d5000a006c003805082a3160c80f83628137079c17d809a829f39ec0a6c05113cd052e71c8e4101863332086d0a3048e04320a2c0b31c3d050e0c6900c827f443c91380ea827718e42f886610b960ad41bf80851166134c8d540fd884a03f209cc0bf224d026e891809b025104de249801c826702141df409f8c66148c04f40178ae2005c18889c0825f01e407e412b819e04fa092d183237a1082091c08523aa028c07e801f1df1020604280aa80ff1794040807f0d0d02661b3809882430db404c411586d60262084c3690131038e1a78098819f122c04c40bf891a0262057c4a509fd00d625f80348157130401a40a3898600d2044c4c50069021e1c68034810b0e5401a4081872e00d203fc4f1006901f621e803480f310e401a402f800e00ba039c005038501be001825c80cb1544039405b8cc206da01fd2a5040900de20080988047028c0118d1f04523492011c023045d00c67638e690072047422b8ec70016160c06786071eb204746f88589006202642f88037069e00fc245848912322c8420981fd00f100fe6e78e291c0634ec107807c806f268c48f89830652122469c40318016160c08e8589006e104c0189087166500c62c4803f0062421c4c640318006407c4c989710caa00c201fd08712f500de04c9087123625ec4c6898b0b8200da005c2d7210e002a007c099137a07940b28c9d08d5002e001800501320fd44ad80510016046407c400b92a2019401f4003800a000c16c800a800701fc002800b00de003c02d92130b12163c4a98915111e2544001894880ff160c2c7895480df160c2c789550b1201bc2ed801b0b8a026402d858f210e0c043b3809104de254a037c0050c7e002c08a82f7242619d403780ab210a13da037c63f0cea016c2c780050016045417b9213210e09c412b90f280b7001416b800b8c7e421c909800b0426178439c81868017002c75292a900b618fc1a980e28017484c05f806f00fe48c42c7805b0016020492c90530989016e05f806f00fe016c27984c080ff18fc00d8443029501be044806f0b12006c2c781d70b0607d4846810905c2021403f805b026605c49068087078d02162c782fb001501be037801b0c7e042405f83530b120224846858f0426180c09080af03ce0214146870d0496459c7ae81a52465048631f873881131804109406f8b12084c2c780bf003601bc0ed8f5d0296022402d82df027502267c5858f2426002c04084c080df163c084863f06a60484037800b01121ce405741218306092a084c109022b163c0054109817e18fc0d984330442089400a843b0b12084c0848241068e18041e34109817e18fc0d984392426084c040904d0876052c26040e3811202ba05fc63f0a2213cc17d8166814736f468b822b1b7d01e60718dfa800701e404c83270005028605080a2810702fc041407580ea401a07ec4bd006903ee192809881e7122404c40ef87f60262075ce47013103a62b1856d0c51010e04c92130946192424f8605023e010a071cdcb046634da06fc0df013102ee04c82bd01bd02464188005151a25340038a2b01c62cdc01f92130b1a2ce404c858716622ccc2dc810f2476172c09c80bb0f5206e417385fb012217f201fcb2f007e2cc42c6894c807f038c59b894d000a2a3401f801d245203a201fc0e3166e25340028a8d007e03a659c804b0b0e2cca01fc0e3166e00fc04c40e38b1e253205dc0bb231d013e1fe8098806b00d42c7894e806b253c01a858d1676013c5a0865501d2161c0878b3c806b00d42c68b3a80eb175403a40db8a72007c00a85d504360b82063c3730131030e1b88098817b0ddc04c40b986f2)) (q (ReplayFast.packedGroup 6 0x134018807712a22d1c2c6813f01622d12018c0a10936013401887d5094200740488427090a0234002800712b228d454b8b590b1a098c31e80e316a631ec29180b107a901de01880a1093601343ea84a1003a02440038481090a001403b80a9027e01fc0588a9281532d3c058814080ff109c071813f00aa31ec19180b101f628bc58b8263009204cc5a840778062028424d804d0faa128400e8091084e001c2408485000a16344aa8923126a038c09f805504c631ec19180fb0092252409989568063013405084a1003a126c0488427090a023403b80a900fe02ac018407f800a2a5c03f8b608157001403f824d152902a602680a10936024403b84a30169013605084a1003a126c048842709461214054804d0156161c4a8404d803a00142c08587009a254c92883cb250e255a055c091000a02ac213807f0b0e256a054c005015202ae2c38934815316040558c6701421604250801d090a02342c38959009a02a44a940ab8142126c048863d0942007421384a3011a00140038297052a02ac2c3892312b22544026895303da191c0818915018a255a055c0a10936024425184a1003a161c05540af96aa0cc45a240ab92b60cc44a840a19cea028400280af092601140488e3701c62a5405d80ab1bc502ee2498005052e38740bd8316815f007480f80ae815702ac05080051c9a08040fd81ff1be6332c6e8876b1c0902be05d80a11cf602340028007012202f471b80e314622a5413180d9015e17b472140af800a2a5406c8b590122109c2e480af06621c748c88b46815f010463f8c81000a198c173829705ca358c7208de30eae414c0be80e11c9a1edc6d080af1af637cc0cf80dd0d61036600291bd1c3a2b0c14b8de320a606ac72682d2817b41a482783631c8639048de8696817702ac0508c811cf602345ad8b610b1a2d5405d809101c638dc8bc80451c5e02c400e40bb8926007405880a98b7202a2055c0a11cf6001449a80731bc60a5c8988e1c8143028432085871ca6254406780bf026e0242050ce7b011a00140508493092e007405f8b4d12a22d2c5488b470b1a028e0258b448143024406780f3003a028405180ab016b16344a840ab800a1634248860501c1028604880f3003a033c00280e301422d1a051c09101e600740228e7b011a00140038c7918f60254050c605062d02560678a2d16962d145a68a91168e0adc31b85cb04c6148c22d8fe4811f04144a8408d800a000c2c48583210e024403b858f011a033c0798951003a127c0898490811b02444aa80e31c6e45e4022804d1c5d01de00284850942128c00e842700ee2a4c5aa8b4500ff0194266856e80ef109c058910f0e9e1d2439780eb000a2d6c5a380651529014e05080b1124d003629585810b12401c158800d0a2d01162499179063100c62c6895a8053011401880530926127420986052402131c2c7900d028e160c02090a30b1200a407a80770c1217140a1866514661f6c047892c80ef104c8518603021a036c2b8804705c1014e49184930122124c01885870082011424e812d146a28c451785cb01c616e42918559056e1e3c26387ad235100c60228a2d124601fc2c780cf099a28d401b80310256142c0298a310b8a1dd45198fdd0ec601da03fc493012101de1bf88b7010901b6249811f01a50116491806d093a163c2c68e530c3e114419180451462139c5178655033501b602284930942163c002806d0836198451686550122133406783570a16390463f8775209e38dc0f2879d05ae0eaa022c5870b02160c2738641092612847298a2d083601b449480cf0089019e058809c80cb1d542668d6280bb13744ac4059883e325408a8c88805701fc01540498c76171c29380e31fc901063198635166500e601b824c806300dc142402f89a6132c479402b936e106a00dc01b1986333404c8cc88037006c05a80b31c55006e71881151c71004e01b804f12e5001e002908700ce016402e905302a600c40248013015a05bc1b180a3022e00ac00382dd00ee01041248056800f016400980ad06c601240188153000e32c470680b31c15001e00d80590062054c00980ad06c6001c02480a3022e00ac0e7816f02fa0174829802f00723c1c16e8076803700c40a98059002602b41b180070092028c08b802b02de05f402e905305aa00bc00d8f1120ca041c01c8589055225642f68065017a045470d403986c6001c2c8803903f9004e024803100b2017482982d502a600bc00d80070222038492c801f00260084015836105b60b740ec80a30b12046c03b8095011a015c053833311b60efc747864d0a9616a203bc153005e006c0038cf5029e225c45183311129012602e804902220384391854d0055012602c9179000e01748298153005e0294056817d009216241a080771a9e00e203bc05d068200bc00383b705b602ac30b8076807300c400d86090bde020401c8cb9028a3862024c05900ba054c01780070b22153401580ed022e01240aa4059817601748298153005e006c00385510b0600c406c80ad02fa05bc985805901ee16040838f89068203c401c8dd7197237dc70c83cd1c3d03c605680f0820f054c01780071b563834708850712a103de02e8581000e0132078c081006a482c10840d98c8204440709259002609cc015862905b614a417540bb800e3b2401581170175) (ReplayFast.packedGroup 6 0x13c4a4901f0a3e0a8c03180b2801b02b405383f51dce040400689568077407c00080910026254405480cf099a00c473b8e22805b004c80f80010122254426680ad014e06040ca8eaf003a121c7624023a61602aa00ad18b0155004e0008e7b12b5003e009841b00610006002901f000200c400785870b1e39ec048803b024a4c2c8fe8015168e2d6c54a80cf099a388c14b8de50402452a00ac0010062163c01d930b0122161c93880230b1a39ec00380e3007a19542e5802d01a210841f28e3d18fa005201ece7b00760004018858f261647f40488587169a033c038807f20a6496401a403b801e00ec0be85188077194c3188091000200c42c392710046003c2c68e7b000e452c196834b040e007439180f3084e00ec5ad8b4f1462210c32a92070e3a16e405886f91d2a37fc6db8e2907b6020a01dc091065a007407980010062003c8a58f5901c2194c318861d0b0e49c4011858d1cf6001c071803b1aee373c1438a368077481c2039279029204c45a8840d027500b6007914a804739ec2c78b61152e18dc0038a3504c616345a9858716b20004018802d004604945a5803b0926190c00e80bf0162027c8858e0f00f2131c735848280772d2c985812516c22d64938809123fa038c2668e18804700b42c7858716b20004018800f1cf6125c938809101c6146401182fd1c2e02940be832c8047161c2c78b59000e125c04880e3000200c4938802d146a16345a9800f07c60c24030805f1eb2081c16b82d900ae274c01181b90216370a016c0070b1e39ec5b086550b0e2d642c68b530a4618ac54b8637146a098c0358297005a125c72980910c3e038c2ae878d0f6e109c00e826905ae274a016c58f1cf62d842c38b59000200c49858b4b203e49c404891fd019e0312000d01f000a0fd4007858d0b0e163c73d80010a3e02dc00c802d16962d140258a90805b006405b804107ea00dc04880e3019e1334019802d152e2d4c14b85230aba1d6c2344033a37a01a4111402d8176413c4f3400187ea003c2c3858f0a3e0004063801996b200dc5a340018b1e0fd42c6800f0a3e39ec2c380050646006405b91791b76030400080331c2e058c7e68cc70612080c71d8dcf079e00b404940339cf6163c2c3858d000a0c8c1fa800f0a3e45e405b80191b7600047e687428003000471e902d1c76141c5a38b4516962a443ca810f0efd000670183f507a21a045a588490a0e000471d80691c2d00660618090802b0254048400f800a00ec2c3858f1cf60054191800f0bce14d400c400f802a0c8c01d800f0e0639ec8de808d0b1a161c2c7803307c2021c02982d9007a01dc0848e1a810f106c1ef808b05b214da01ec05305b201dc7124033802a00ec73d808d0b1a161c2c7803100323fd4815838f0131006604680150b1a013200ac03b001e1c0c046858f1cf646f42c68587000e006401983f5016e028c0778037163200541f383ef07da437c8fd8e71106e490c3e781f706b5005601d800f0e06001c2c780330b0e16340468e7b016e028c077803716320fd400c91bd030200540fb803d0bce0fac29a90df248639c408c8208807b195406b803d098e0fa4286877521be025c16c81b0807b0fcc8fd8341062200f404384cb014102de5a6803716c100ce00c803b001e02342c78e7b030216342c380311cf20f941ef83e100662cac5a6850f0eea1d2c89380fd088900ce051850f0eea1d2c0198091221e0072019c12f233e132c09c85a7124e391200cc08d014a421c048400f807602b42c6800f00324262007c191011a007400780b101f6046401d808d0b1a161c01980df081a2c5a007c1911cf6161c2c6808d092e024405286530c3a188401d91bd015a383c08c9053022200cc00f80df001e0f941ef85a70f3d00ee00280b7007502f603f8090816f124c05b403ba10e02f4002858d0b0e163c73d80070075031e0718090818b038c2668e3a80770d8c08c811302de496482981110032037c1fa919b1cf2064401a80c51aea02447148e3301c6134c01d8a80818b024400e80b1018a038c5a740c580e235dc269813c817b00142c685870b1e39ec0b780bd08b203cc061832d0039030e06780a3169902f60488493092e02f405180bf0039028e5a58a9101462d1a05ecb4d017e2caa052c0f30039018e06686530b1a03547398ff88067407c759800706c2008426d8126802b02f441b854d002a02f441b8a6d0186029416b90e70b1a162412c80c5074a14f40fa80a5002a018c0cb827b0bce256c02d83831c0e00cc6e940c5803a03cc80f80908187031405e40b3818602cc05c81211965031641b80a5002a163403180c4818732d470a80c31c39031617e8031018a02e409080511965031617e8051016732dc0598e16817b029400a80df00c639cc2c68201017a09ec17e80bb203e003a05ec0df006208042c782070bce026405e875f1c6a38a46ee855516b102f62f381211bf638b42fb892701e602fc2e98497012102662f38099018e014c71e40a5800a029205dc0bb1c2e387404c8e0e817702ec70a81091c1902ee06381211c150296052801f213102d632c8ac3033611aa055c0310153256401b89508143052c0508cc90242333a050c0b9016638ea046c113204d01fe26480fe80ef0594058846a809b007405880fb162d00c605084850942126c251801d0122))) (q (q (ReplayFast.packedGroup 5 0x5600084a1001e005400e8b53016202dc5a580010942007424d8485000e00a4019928b033900ce31a8427099a3a6a014c0010936121422580910e92109c01440158b7200dc5a2400f800204742c0802b001e071c00084850942126c251895101220074054895512b200c402a824d074e01f44ad80e5002900b61b08363004202b408840158c7e3de2007c00f0b1a00042518014801f16040158001005a1634295829d022e19444ac849b0946046c007833d23b23f14177811100ea459405685ec805b1604016858d03e900b610489590b62255a015c02b0b1a0832015c9150b7a2562014c065152d009e00084850022009c00c8b4f0162002a013c4cd0072038c0138b5280232d1c5a280111521009e0588e9c802f000c0008485000e035c00e842700222d145a98a2f00aa00dc1318031027e0c8c0098b510cae0122009c003083602140154011884e000424280070a4602c404e910f146a1d3c3a487850d0619746c4400d890a2a5454c8a930942000c00e8067152d002e801910e8003002c73a901f24e2001400980011cf602444aa80e3001a394c30f80110122005c079801d09aa0c5a00bce3b09a6414c01a40118016000428980f8801b02444aa80e324e2254406784cd00e600cc70b8de1052e24d2005ce750062002c80f8001000e024448a895501c6003405489510b12033c0eb8953004e373c0dc8922801b001c80f800101222554071800b122a004c02080311ca60d2430f861d001a02e4079801d008a010c24f802901aa00442c4927f12b2013c4a4401183ae254c0dc8c9e801b46441a4895501c62454006859103ae254c291801112921b8400e8045005206e46e7401186924034900817303260b8401f8571002e011a006c0e30b122564027918f12921f7493f875908c60072005c005203e000473d8e750122002c4aa800d02a2038c008801d01e600b2008c00d1cf60004009901f1cea002c0a880110922044c069402d85ae0bf40288e168023255404880e312a2033c2668033005900360008e7512aa002c80f8091002639ec4ac800d0b960d8c0718e3d0b220044016ce1705ae0142006c00b203e00040488e751cf60b5c17e805106c6033c0798951011e007419d806d01a63d44059400b85ae39ec8de80a7203e00040488e7500a2002c79a858912a6181c006804522f2007407980b11c1d00360598d7f0175002e73d800100a246f4056901f0122004c00583e507de0fc41f5803120a6496404484d31c46048470c400b9cf6000402880ad0026407c73a8041001a18240058411005a452a006ce7b000201448de80a70026407c73a804112b200ec082800d0062) (ReplayFast.packedGroup 4 0x15e4929801180620064048801d0022013407186391d3a141c6d940098b1a000401080150946128408d8117001e00247e282ef0051006e0008651004200b400784a30942046c08b905312de13e492c81110af2039439180310c523a6409991230036008c03780bc8047006c0648eb900b20f04017818523ee02da010c0010946161c0108023022100862c3802100021284003858101ae1904829801f01ca039c314909d005614c475283f50f3e2bf44ad805d12ad0086320800f08c20bbc0738629000216042508723004205ec251811b022e414c89882fb004a161c2af91f7005639dc16c80cb00b2223a015c001094602aa00ac02b08c20bbc00f80e7002900ae00084a3005619042c390e90046496201ac09100fe47047658b4c805707d400084a30942046c08b800f0b1a00ac7e280298222459498580288057007c0fb4029806202dc0208091004e007200ac0e903ed0026003858d00120822007c11d0001002e0078001001618fc39c849b24b204440728629002a14c42c382be802b002c31f8739000200ac007849b02224964072862909421c8c9098e9905ae026c0098031026601ec01b8c3280170004251802b05be000424d84a1001e00ac00a82d7001616e400e846b015e0242005c00f0002121400e8b5301622d2c5b0800b0121)) (q (ReplayFast.packedGroup 3 0x842c88651005a128c250811b022e414c005800707ea4c2c92c8111003e039431485490a56256423f800d07a60b6400e80110b8a47dc73b80cb00b20852008c5fb212e1eac32b87890e9626744c79177113d00364ac90532262256c3cf804100b6014415940098002194401084a30942414c0058485000e163406b8009002200341fa930b074e496407287230c523a6416b801323fa020432c803500ee02d2009c09b00250036018858d0122008400084a3003218e4250801d004e02dc00b800c80230004010802d0946128408d848508360d0400840098b1a0004010802d0946128408d8485001225bc27c801b0222) (ReplayFast.packedGroup 1 0x5000e163c00084a30942126c0038589000612144ad801d012225444a980b10065001e000849b001200ac0048001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26586 : (runProg 6 (evenMask 217) (s26586,get4 s26586 0) p26586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h32 h46 h64 h75 h76 h87 h94 h96 h100 h116 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s26586 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4208 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 Z1006 116),Z5279,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2047,Z5780,Z2047,Z2047⟩,⟨(R u116 Z2910 116),Z7713,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z286,Z4664,Z286,Z286⟩,⟨Z1288,Z5411,Z1288,Z1288⟩,⟨(R u75 Z2235 75),Z6675,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3318⟩,⟨⟨(R u76 Z482 76),Z5036,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2454,Z6929,Z2454,Z2454⟩,Z3589⟩,⟨⟨Z758,(R Z5151 u20 20),Z758,Z758⟩,⟨Z1879,(R Z5669 u100 100),Z1879,Z1879⟩,⟨(R u124 (R u116 Z2694 116) 124),Z7294,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u87 87),Z5307,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z2081 u100 100),Z5807,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2957 121),Z7790,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4918 u20 20),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u75 Z1379 75),Z5458,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6810,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3384⟩,⟨⟨(R u76 Z585 76),(R Z5070 u20 20),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1706,(R (R Z5610 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u65 Z840 65),(R Z5177 u20 20),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,(R Z5688 u100 100),Z1922,Z1922⟩,⟨Z2758,Z7388,Z2758,Z2758⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4448 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1110 94),(R Z5357 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2145,Z5846,Z2145,Z2145⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7843,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z343 7),Z4978,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1474 94),(R (R Z5515 u32 32) u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6859,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3473⟩,⟨⟨Z650,(R Z5111 u20 20),Z650,Z650⟩,⟨(R Z1759 u100 100),(R (R Z5629 u32 32) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2582 u52 52),Z7028,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3689⟩,⟨⟨Z894,(R (R Z5222 u32 32) u96 96),Z894,Z894⟩,⟨(R Z1973 u118 118),Z5712,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2790 62),Z7531,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4504 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨Z2206,Z6319,Z2206,Z2206⟩,Z3211⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4997 u100 100),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5542,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2429,Z6894,Z2429,Z2429⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R (R Z5129 u20 20) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5651 u32 32) u96 96),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u116 Z2642 116),Z7088,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3733⟩,⟨⟨Z917,(R Z5253 u100 100),Z917,Z917⟩,⟨(R u71 Z2010 71),Z5751,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2859,Z7614,Z2859,Z2859⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4299,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1017 u92 92),Z5287,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2053,Z5787,Z2053,Z2053⟩,⟨(R (R Z2928 u118 118) u128 128),Z7731,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z292,(R Z4904 u20 20),Z292,Z292⟩,⟨(R Z1313 u30 30),(R (R (R Z5431 u32 32) u96 96) u100 100),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2244,Z6716,Z2244,Z2244⟩,Z3328⟩,⟨⟨(R u76 (R u75 Z525 75) 76),Z5043,(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z6935,Z2472,Z2472⟩,Z3595⟩,⟨⟨(R Z780 u12 12),(R Z5157 u20 20),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1897,(R Z5674 u100 100),Z1897,Z1897⟩,⟨(R u124 (R u116 Z2703 116) 124),Z7300,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4427 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5342 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7799,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4932,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u75 Z1387 75),Z5475,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2313,Z6830,Z2313,Z2313⟩,Z3390⟩,⟨⟨Z599,(R Z5079 u20 20),Z599,Z599⟩,⟨Z1726,(R (R Z5614 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u65 Z849 65),(R Z5183 u20 20),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z5693 u100 100),Z1928,Z1928⟩,⟨(R (R Z2767 u118 118) u125 125),Z7439,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4457 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1119 94),(R Z5362 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2161 u46 46),Z5854,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4982 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1479 94),(R Z5521 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2402,Z6866,Z2402,Z2402⟩,Z3491⟩,⟨⟨Z654,(R (R (R Z5116 u20 20) u32 32) u96 96),Z654,Z654⟩,⟨(R Z1764 u100 100),(R (R Z5634 u32 32) u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2589 116),Z7055,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3707⟩,⟨⟨Z904,(R (R Z5238 u32 32) u96 96),Z904,Z904⟩,⟨Z1977,Z5722,Z1977,Z1977⟩,⟨Z2827,Z7538,Z2827,Z2827⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4572,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),Z5386,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2214 u11 11),Z6457,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z430 65),Z5005,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5552,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2437,Z6898,Z2437,Z2437⟩,Z3545⟩,⟨⟨(R u7 Z720 7),(R (R Z5134 u20 20) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z5656 u100 100),Z1820,Z1820⟩,⟨(R u116 Z2646 116),Z7113,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3739⟩,⟨⟨(R Z943 u23 23),Z5258,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u71 Z2018 71),Z5756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2874 u87 87),Z7652,(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4371 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u23 23),Z5294,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2064,Z5796,Z2064,Z2064⟩,⟨(R u57 Z2942 57),Z7773,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z296,(R (R Z4909 u20 20) u100 100),Z296,Z296⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5436 u32 32) u96 96),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2269,Z6727,Z2269,Z2269⟩,Z3353⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5050,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u65 Z1692 65),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6941,Z2485,Z2485⟩,Z3610⟩,⟨⟨(R u76 Z797 76),(R Z5162 u20 20),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1902,(R Z5679 u100 100),Z1902,Z1902⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7338,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4433 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,(R (R Z5347 u32 32) u96 96),Z1083,Z1083⟩,⟨(R u121 Z2112 121),Z5831,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z7809,Z3018,Z3018⟩⟩,⟨⟨Z334,Z4944,Z334,Z334⟩,⟨(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),Z5494,(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨(R Z2320 u46 46),Z6848,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3446⟩,⟨⟨Z625,(R Z5085 u20 20),Z625,Z625⟩,⟨Z1735,(R (R Z5619 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u121 Z2544 121),Z7004,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3658⟩,⟨⟨(R u65 Z856 65),(R Z5189 u20 20),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1948 u46 46),(R Z5698 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2774 62),Z7458,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4471 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5370,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5861,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z4986 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1490,(R Z5527 u100 100),Z1490,Z1490⟩,⟨Z2409,Z6885,Z2409,Z2409⟩,Z3501⟩,⟨⟨Z680,(R (R (R Z5120 u20 20) u32 32) u96 96),Z680,Z680⟩,⟨Z1787,(R (R Z5639 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2613,Z7063,Z2613,Z2613⟩,Z3713⟩,⟨⟨Z909,(R (R Z5243 u32 32) u96 96),Z909,Z909⟩,⟨(R u7 Z1987 7),Z5737,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u23 23),Z7557,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4611,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),Z5397,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6585,Z2223,Z2223⟩,Z3256⟩,⟨⟨(R Z461 u12 12),Z5018,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1579 u23 23),Z5565,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2441,Z6919,Z2441,Z2441⟩,Z3550⟩,⟨⟨(R u71 Z739 71),(R Z5139 u20 20),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1827,(R Z5660 u100 100),Z1827,Z1827⟩,⟨Z2651,Z7142,Z2651,Z2651⟩,Z3757⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5264,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u71 Z2023 71),Z5762,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,Z7668,Z2878,Z2878⟩,(R (R (R Z4139 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4383,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,Z5300,Z1058,Z1058⟩,⟨Z2076,Z5801,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z7779,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4914 u20 20),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1350 28),(R (R Z5442 u32 32) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u76 Z2275 76),Z6785,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3373⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z5063 u20 20),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R u65 Z1700 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6967,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3632⟩,⟨⟨(R u1 Z814 1),(R Z5171 u20 20),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R Z5683 u100 100),Z1914,Z1914⟩,⟨Z2738,Z7365,Z2738,Z2738⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4441 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5352 u100 100),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z5840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z7824,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4953 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1464,(R (R Z5511 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2336,Z6853,Z2336,Z2336⟩,Z3469⟩,⟨⟨Z644,(R (R (R Z5102 u20 20) u32 32) u96 96),Z644,Z644⟩,⟨Z1755,(R (R Z5624 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z7012,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3666⟩,⟨⟨Z882,Z5204,Z882,Z882⟩,⟨Z1954,(R Z5704 u100 100),Z1954,Z1954⟩,⟨(R u62 Z2783 62),Z7469,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3837⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4484 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5375,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2189,Z6031,Z2189,Z2189⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z386,(R Z4991 u100 100),Z386,Z386⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5532,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2425,Z6889,Z2425,Z2425⟩,Z3517⟩,⟨⟨Z689,(R (R (R Z5124 u20 20) u32 32) u96 96),Z689,Z689⟩,⟨Z1791,(R (R Z5644 u32 32) u96 96),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z7074,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3719⟩,⟨⟨Z913,(R Z5248 u100 100),Z913,Z913⟩,⟨(R u7 Z1995 7),Z5742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,Z7605,Z2852,Z2852⟩,Z3881⟩⟩,⟨⟨⟨Z267,Z4640,Z267,Z267⟩,⟨(R u121 Z1277 121),Z5403,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2230 75),Z6633,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z478 76),Z5028,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1598,Z5573,Z1598,Z1598⟩,⟨Z2450,Z6925,Z2450,Z2450⟩,Z3570⟩,⟨⟨(R u71 Z746 71),(R Z5145 u20 20),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z5665 u100 100),Z1836,Z1836⟩,⟨Z2657,Z7158,Z2657,Z2657⟩,Z3761⟩,⟨⟨Z997,Z5271,Z997,Z997⟩,⟨Z2038,Z5775,Z2038,Z2038⟩,⟨Z2894,Z7704,Z2894,Z2894⟩,(R Z4172 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4251,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1009 116),Z5281,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2048,Z5782,Z2048,Z2048⟩,⟨(R u116 Z2911 116),Z7714,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z288,Z4671,Z288,Z288⟩,⟨(R u28 Z1290 28),Z5414,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2236,Z6705,Z2236,Z2236⟩,Z3319⟩,⟨⟨Z486,Z5037,Z486,Z486⟩,⟨(R Z1605 u87 87),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2459,Z6931,Z2459,Z2459⟩,Z3591⟩,⟨⟨Z762,(R Z5152 u20 20),Z762,Z762⟩,⟨Z1893,(R Z5671 u100 100),Z1893,Z1893⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7295,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,Z5309,Z1074,Z1074⟩,⟨(R Z2082 u100 100),Z5808,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2961 121),Z7791,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4920 u20 20),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u75 Z1381 75),Z5461,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6811,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3385⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5075 u20 20) u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1712,(R (R Z5611 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6979,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u65 Z843 65),(R Z5178 u20 20),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R Z5689 u100 100),Z1923,Z1923⟩,⟨Z2761,Z7389,Z2761,Z2761⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4449 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1113 94),(R Z5358 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2151,Z5847,Z2151,Z2151⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7845,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1475 94),(R (R Z5516 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6860,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3475⟩,⟨⟨Z651,(R Z5112 u20 20),Z651,Z651⟩,⟨(R Z1760 u100 100),(R (R Z5631 u32 32) u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2584 u52 52),Z7033,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3690⟩,⟨⟨Z897,Z5234,Z897,Z897⟩,⟨(R (R Z1974 u110 110) u118 118),Z5713,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2792 62),Z7532,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R Z4511 u100 100),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u57 Z1239 57),Z5381,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6371,Z2210,Z2210⟩,Z3231⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4998 u100 100),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1553,Z5543,Z1553,Z1553⟩,⟨Z2430,Z6895,Z2430,Z2430⟩,Z3525⟩,⟨⟨(R u7 Z713 7),(R (R Z5131 u20 20) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5653 u100 100),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u116 Z2643 116),Z7090,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3735⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5254 u100 100),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u71 Z2012 71),Z5753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2862,Z7623,Z2862,Z2862⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4304,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5288,Z1023,Z1023⟩,⟨Z2055,Z5790,Z2055,Z2055⟩,⟨(R u57 Z2938 57),Z7769,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z293,(R Z4905 u20 20),Z293,Z293⟩,⟨(R u94 Z1319 94),(R (R Z5433 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2247,Z6723,Z2247,Z2247⟩,Z3335⟩,⟨⟨(R u76 (R u75 Z529 75) 76),Z5044,(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u1 Z1672 1),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6937,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3596⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5158 u20 20),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1898,(R Z5675 u100 100),Z1898,Z1898⟩,⟨(R u116 Z2705 116),Z7302,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4428 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5343 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7800,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4933,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1389 u92 92),Z5478,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2316 u46 46),Z6831,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3410⟩,⟨⟨Z609,(R Z5081 u20 20),Z609,Z609⟩,⟨Z1729,(R (R Z5616 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z6989,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3653⟩,⟨⟨(R u65 Z851 65),(R Z5184 u20 20),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z5694 u100 100),Z1931,Z1931⟩,⟨(R (R Z2769 u118 118) u125 125),Z7453,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3827⟩⟩,⟨⟨⟨Z87,(R (R Z4459 u32 32) u96 96),Z87,Z87⟩,⟨(R Z1125 u118 118),Z5363,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2162 u46 46),Z5856,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4983 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1481 94),(R Z5522 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2404,Z6874,Z2404,Z2404⟩,Z3495⟩,⟨⟨Z657,(R (R (R Z5117 u20 20) u32 32) u96 96),Z657,Z657⟩,⟨Z1765,(R (R Z5635 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u116 Z2590 116),Z7059,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3708⟩,⟨⟨Z905,(R (R Z5240 u32 32) u96 96),Z905,Z905⟩,⟨(R u7 Z1981 7),Z5732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,Z7539,Z2830,Z2830⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4575,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z5387,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z6463,Z2217,Z2217⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z431 65),Z5006,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1575 u23 23) u32 32),Z5553,(R (R Z1575 u23 23) u32 32),(R (R Z1575 u23 23) u32 32)⟩,⟨Z2438,Z6900,Z2438,Z2438⟩,Z3546⟩,⟨⟨(R u7 Z725 7),(R (R Z5135 u20 20) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5657 u100 100),Z1822,Z1822⟩,⟨(R u116 Z2647 116),Z7117,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3750⟩,⟨⟨Z945,Z5259,Z945,Z945⟩,⟨(R u71 Z2019 71),Z5757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2875 u87 87),Z7655,(R Z2875 u87 87),(R Z2875 u87 87)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4372 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,Z5295,Z1048,Z1048⟩,⟨Z2070,Z5797,Z2070,Z2070⟩,⟨(R u57 Z2943 57),Z7775,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z297,(R Z4910 u20 20),Z297,Z297⟩,⟨Z1341,(R (R Z5437 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u124 Z2271 124),Z6732,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3355⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z5053,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u65 Z1694 65),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6945,Z2489,Z2489⟩,Z3611⟩,⟨⟨(R u76 Z802 76),(R Z5164 u20 20),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1903,(R Z5680 u100 100),Z1903,Z1903⟩,⟨Z2719,Z7340,Z2719,Z2719⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4435 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5348 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z5834,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z7812,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4945,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨Z2321,Z6849,Z2321,Z2321⟩,Z3451⟩,⟨⟨Z629,(R Z5087 u20 20),Z629,Z629⟩,⟨Z1743,(R (R Z5620 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7005,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨Z859,(R Z5191 u20 20),Z859,Z859⟩,⟨(R Z1949 u46 46),(R Z5699 u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2777 62),Z7461,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3831⟩⟩,⟨⟨⟨Z141,(R Z4472 u100 100),Z141,Z141⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),Z5372,(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5993,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u71 Z368 71),(R (R Z4987 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1499 u125 125),(R Z5528 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2413,Z6886,Z2413,Z2413⟩,Z3503⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5121 u20 20) u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1788,(R (R Z5640 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2629,Z7068,Z2629,Z2629⟩,Z3715⟩,⟨⟨Z910,(R (R Z5244 u32 32) u96 96),Z910,Z910⟩,⟨(R u7 Z1990 7),Z5738,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2849 u23 23),Z7563,(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4612,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),Z5398,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2224 75),Z6589,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3257⟩,⟨⟨(R u76 Z469 76),Z5022,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1591,Z5566,Z1591,Z1591⟩,⟨Z2443,Z6920,Z2443,Z2443⟩,Z3564⟩,⟨⟨(R u71 Z740 71),(R Z5141 u20 20),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1829,(R Z5662 u100 100),Z1829,Z1829⟩,⟨Z2652,Z7144,Z2652,Z2652⟩,Z3758⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5265,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2024,Z5768,Z2024,Z2024⟩,⟨Z2881,Z7678,Z2881,Z2881⟩,(R (R (R Z4140 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4387,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,Z5302,Z1067,Z1067⟩,⟨(R Z2077 u100 100),Z5803,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2948 57),Z7781,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4915 u20 20),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1352,(R Z5444 u100 100),Z1352,Z1352⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6786,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,Z3375⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z5064 u20 20),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u65 Z1701 65),(R (R Z5607 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6968,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3633⟩,⟨⟨(R u1 Z817 1),(R Z5173 u20 20),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,(R Z5684 u100 100),Z1919,Z1919⟩,⟨Z2740,Z7366,Z2740,Z2740⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4443 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1104 94),(R Z5353 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2126 121),Z5842,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7827,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4966 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),(R (R Z5512 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,Z6855,Z2339,Z2339⟩,Z3470⟩,⟨⟨Z646,(R (R Z5103 u20 20) u100 100),Z646,Z646⟩,⟨Z1756,(R (R Z5626 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2556,Z7018,Z2556,Z2556⟩,Z3670⟩,⟨⟨(R Z885 u20 20),Z5205,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,(R Z5706 u100 100),Z1957,Z1957⟩,⟨(R u62 Z2786 62),Z7470,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4487 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1231 u87 87),Z5376,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2190,Z6067,Z2190,Z2190⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z387,(R Z4992 u100 100),Z387,Z387⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5536,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2426,Z6890,Z2426,Z2426⟩,Z3519⟩,⟨⟨(R u94 Z692 94),(R (R (R Z5126 u20 20) u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1802,(R (R Z5646 u32 32) u96 96),Z1802,Z1802⟩,⟨(R Z2635 u52 52),Z7075,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3721⟩,⟨⟨Z914,(R Z5249 u100 100),Z914,Z914⟩,⟨(R u7 Z1996 7),Z5743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2853,Z7607,Z2853,Z2853⟩,Z3882⟩⟩,⟨⟨⟨Z268,Z4656,Z268,Z268⟩,⟨(R u121 Z1279 121),Z5404,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6635,Z2232,Z2232⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z479 76),Z5030,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5574,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2451,Z6926,Z2451,Z2451⟩,Z3581⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5148 u20 20),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1839 u52 52),(R Z5666 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2658,Z7163,Z2658,Z2658⟩,Z3762⟩,⟨⟨(R u116 Z1000 116),Z5272,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2041,Z5776,Z2041,Z2041⟩,⟨(R (R Z2899 u52 52) u64 64),Z7705,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4176 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4263 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1012 116),Z5282,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2049,Z5783,Z2049,Z2049⟩,⟨Z2914,Z7723,Z2914,Z2914⟩⟩,⟨⟨Z289,Z4700,Z289,Z289⟩,⟨(R u28 Z1291 28),Z5416,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2242,Z6713,Z2242,Z2242⟩,Z3322⟩,⟨⟨Z491,Z5038,Z491,Z491⟩,⟨Z1659,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1659,Z1659⟩,⟨Z2461,Z6932,Z2461,Z2461⟩,Z3593⟩,⟨⟨Z773,(R Z5154 u20 20),Z773,Z773⟩,⟨Z1894,(R Z5672 u100 100),Z1894,Z1894⟩,⟨(R u116 Z2699 116),Z7298,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3780⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4419,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1075 u87 87),Z5337,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7793,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4929,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u75 Z1384 75),Z5464,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u76 Z590 76),(R (R Z5076 u20 20) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1723,(R (R Z5612 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6985,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u65 Z845 65),(R Z5179 u20 20),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z5690 u100 100),Z1924,Z1924⟩,⟨Z2764,Z7396,Z2764,Z2764⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4451 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5359 u100 100),Z1114,Z1114⟩,⟨(R Z2157 u46 46),Z5851,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7850,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4980 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1476 94),(R (R Z5517 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2347 u125 125),Z6864,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3488⟩,⟨⟨Z652,(R Z5114 u20 20),Z652,Z652⟩,⟨(R Z1761 u100 100),(R (R Z5632 u32 32) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2585,Z7035,Z2585,Z2585⟩,Z3691⟩,⟨⟨Z899,(R (R (R Z5235 u32 32) u96 96) u100 100),Z899,Z899⟩,⟨(R (R Z1975 u110 110) u118 118),Z5714,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2825,Z7535,Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨Z194,Z4555,Z194,Z194⟩,⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u11 11),Z6375,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4999 u100 100),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1566,Z5545,Z1566,Z1566⟩,⟨Z2431,Z6896,Z2431,Z2431⟩,Z3531⟩,⟨⟨(R u7 Z714 7),(R (R Z5132 u20 20) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u67 67),(R Z5654 u100 100),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2644 116),Z7092,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3737⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5255 u100 100),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u71 Z2013 71),Z5754,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2865,Z7627,Z2865,Z2865⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4311,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z5292,Z1032,Z1032⟩,⟨Z2058,Z5791,Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z7771,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R Z4907 u20 20),Z294,Z294⟩,⟨(R u94 Z1320 94),(R (R Z5434 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2253,Z6724,Z2253,Z2253⟩,Z3351⟩,⟨⟨(R u75 Z531 75),Z5046,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u1 Z1674 1),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6938,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3606⟩,⟨⟨(R u76 Z791 76),(R Z5159 u20 20),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1899,(R Z5676 u100 100),Z1899,Z1899⟩,⟨(R u124 (R u116 Z2707 116) 124),Z7314,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4431 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1080,(R (R Z5345 u32 32) u96 96),Z1080,Z1080⟩,⟨(R u57 Z2097 57),Z5825,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7802,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4936,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),Z5488,(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60)⟩,⟨(R Z2318 u46 46),Z6832,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3413⟩,⟨⟨Z615,(R Z5082 u20 20),Z615,Z615⟩,⟨Z1732,(R (R Z5617 u32 32) u96 96),Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z7001,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3654⟩,⟨⟨(R u65 Z853 65),(R Z5186 u20 20),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R Z5695 u100 100),Z1937,Z1937⟩,⟨(R (R Z2770 u118 118) u125 125),Z7456,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4467 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z5367,Z1182,Z1182⟩,⟨Z2164,Z5857,Z2164,Z2164⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z4984 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1485,(R Z5524 u100 100),Z1485,Z1485⟩,⟨Z2407,Z6875,Z2407,Z2407⟩,Z3498⟩,⟨⟨Z663,(R (R (R Z5118 u20 20) u32 32) u96 96),Z663,Z663⟩,⟨Z1771,(R (R Z5637 u32 32) u96 96),Z1771,Z1771⟩,⟨(R u116 Z2602 116),Z7060,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3710⟩,⟨⟨Z906,(R (R Z5241 u32 32) u96 96),Z906,Z906⟩,⟨(R u7 Z1984 7),Z5733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z7542,Z2836,Z2836⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4580,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),Z5391,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z6569,Z2220,Z2220⟩,Z3254⟩,⟨⟨Z440,Z5009,Z440,Z440⟩,⟨(R Z1576 u32 32),Z5556,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2439,Z6917,Z2439,Z2439⟩,Z3547⟩,⟨⟨(R u71 Z733 71),(R (R Z5137 u20 20) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R Z5658 u100 100),Z1823,Z1823⟩,⟨(R u116 Z2648 116),Z7123,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3754⟩,⟨⟨Z952,Z5262,Z952,Z952⟩,⟨(R u71 Z2021 71),Z5760,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2876 u87 87),Z7659,(R Z2876 u87 87),(R Z2876 u87 87)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4375 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u23 23),Z5298,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2071,Z5798,Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z7777,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R Z4911 u20 20),Z298,Z298⟩,⟨(R u28 Z1343 28),(R (R Z5438 u32 32) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2272 76),Z6733,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3357⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R (R (R Z5060 u20 20) u32 32) u96 96),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R u65 Z1695 65),(R (R Z5598 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z6946,Z2498,Z2498⟩,Z3613⟩,⟨⟨(R Z808 u96 96),(R Z5165 u20 20),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1905,(R Z5681 u100 100),Z1905,Z1905⟩,⟨Z2729,Z7342,Z2729,Z2729⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4439 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1089,(R (R Z5349 u32 32) u96 96),Z1089,Z1089⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),Z7814,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4947,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1458,Z5496,Z1458,Z1458⟩,⟨Z2332,Z6851,Z2332,Z2332⟩,Z3455⟩,⟨⟨Z632,(R (R (R Z5089 u20 20) u32 32) u96 96),Z632,Z632⟩,⟨Z1744,(R (R Z5621 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z7008,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨Z864,Z5197,Z864,Z864⟩,⟨(R Z1950 u46 46),(R Z5701 u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2780 62),Z7463,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4473 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1224,Z5373,Z1224,Z1224⟩,⟨(R (R Z2187 u110 110) u122 122),Z5999,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z4988 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5529 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2417,Z6887,Z2417,Z2417⟩,Z3505⟩,⟨⟨(R u94 Z684 94),(R (R (R Z5122 u20 20) u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1789,(R (R Z5642 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2632,Z7069,Z2632,Z2632⟩,Z3716⟩,⟨⟨Z911,(R (R Z5246 u32 32) u96 96),Z911,Z911⟩,⟨(R u7 Z1992 7),Z5739,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u23 23),Z7601,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4619,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1274 121),Z5399,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6603,Z2226,Z2226⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z470 76),Z5025,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1592,Z5569,Z1592,Z1592⟩,⟨Z2448,Z6923,Z2448,Z2448⟩,Z3566⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5142 u20 20),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1831,(R Z5663 u100 100),Z1831,Z1831⟩,⟨Z2655,Z7148,Z2655,Z2655⟩,Z3759⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5267,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨Z2882,Z7701,Z2882,Z2882⟩,(R (R Z4144 u20 20) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4391,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u87 87),Z5303,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2078 u100 100),Z5804,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2955 121),Z7787,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4916 u20 20),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1359,(R Z5449 u100 100),Z1359,Z1359⟩,⟨(R u124 Z2280 124),Z6788,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3378⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5066 u20 20),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R u65 Z1703 65),(R (R Z5608 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z6973,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3635⟩,⟨⟨(R u1 Z823 1),(R Z5174 u20 20),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,(R Z5686 u100 100),Z1920,Z1920⟩,⟨Z2741,Z7367,Z2741,Z2741⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4445 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1107 94),(R Z5354 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2128 121),Z5843,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z7829,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4967 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),(R (R Z5513 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6856,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3471⟩,⟨⟨Z647,(R Z5105 u20 20),Z647,Z647⟩,⟨Z1757,(R (R Z5627 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2560,Z7019,Z2560,Z2560⟩,Z3675⟩,⟨⟨(R Z887 u20 20),(R (R Z5209 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,Z5710,Z1963,Z1963⟩,⟨(R u62 Z2787 62),Z7505,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4488 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5377,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2194,Z6071,Z2194,Z2194⟩,(R u62 Z3181 62)⟩,⟨⟨(R u1 Z392 1),(R Z4993 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5539,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2427,Z6892,Z2427,Z2427⟩,Z3521⟩,⟨⟨(R Z700 u110 110),(R (R Z5127 u20 20) u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5647 u32 32) u96 96),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R Z2637 u52 52),Z7077,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3722⟩,⟨⟨Z915,(R Z5251 u100 100),Z915,Z915⟩,⟨(R u7 Z1997 7),Z5744,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,Z7608,Z2854,Z2854⟩,Z3883⟩⟩,⟨⟨⟨Z270,Z4659,Z270,Z270⟩,⟨(R u121 Z1280 121),Z5405,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2233 75),Z6649,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z480 76),Z5032,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5583,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2452,Z6927,Z2452,Z2452⟩,Z3585⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5149 u20 20),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1844 u52 52),(R Z5667 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2659,Z7166,Z2659,Z2659⟩,Z3763⟩,⟨⟨Z1002,Z5273,Z1002,Z1002⟩,⟨Z2042,Z5778,Z2042,Z2042⟩,⟨(R (R Z2900 u52 52) u64 64),Z7707,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4283,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1015 116),Z5286,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2052,Z5785,Z2052,Z2052⟩,⟨(R u116 Z2923 116),Z7729,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z291,Z4727,Z291,Z291⟩,⟨(R u28 Z1302 28),Z5427,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z6715,Z2243,Z2243⟩,Z3326⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z5042,(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6933,Z2463,Z2463⟩,Z3594⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5156 u20 20),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1895,(R Z5673 u100 100),Z1895,Z1895⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7299,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3782⟩⟩,⟨⟨⟨Z35,(R (R (R Z4423 u32 32) u96 96) u100 100),Z35,Z35⟩,⟨Z1076,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z5815,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7798,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4931,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u75 Z1386 75),Z5468,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2310,Z6824,Z2310,Z2310⟩,Z3388⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5078 u20 20),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1724,(R (R Z5613 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6987,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R u65 Z847 65),(R Z5180 u20 20),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5692 u100 100),Z1925,Z1925⟩,⟨(R (R Z2766 u118 118) u125 125),Z7425,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4456 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1116 94),(R Z5360 u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2159 u46 46),Z5853,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4981 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1478 94),(R (R Z5518 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,Z3489⟩,⟨⟨Z653,(R (R (R (R Z5115 u20 20) u32 32) u96 96) u100 100),Z653,Z653⟩,⟨(R Z1762 u100 100),(R (R Z5633 u32 32) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2586 u52 52),Z7054,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3696⟩,⟨⟨Z903,(R (R Z5237 u32 32) u96 96),Z903,Z903⟩,⟨(R (R Z1976 u110 110) u118 118),Z5716,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2826,Z7536,Z2826,Z2826⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4564,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1244 57),Z5384,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2213 u11 11),Z6431,(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5001 u100 100),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1572,Z5547,Z1572,Z1572⟩,⟨Z2433,Z6897,Z2433,Z2433⟩,Z3534⟩,⟨⟨(R u7 Z719 7),(R (R Z5133 u20 20) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z5655 u100 100),Z1819,Z1819⟩,⟨(R u116 Z2645 116),Z7107,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3738⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5257 u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u71 Z2016 71),Z5755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2873 u87 87),Z7636,(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4319 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u23 23),Z5293,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2059,Z5793,Z2059,Z2059⟩,⟨(R u57 Z2940 57),Z7772,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z295,(R (R (R Z4908 u20 20) u32 32) u96 96),Z295,Z295⟩,⟨(R u94 Z1331 94),(R (R Z5435 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6726,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3352⟩,⟨⟨(R u75 Z535 75),Z5047,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u65 Z1689 65),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6939,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3609⟩,⟨⟨(R u76 Z795 76),(R Z5161 u20 20),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1900,(R Z5677 u100 100),Z1900,Z1900⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7337,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4432 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5346 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z5827,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7808,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4940 u100 100),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),Z5491,(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨(R Z2319 u46 46),Z6834,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3443⟩,⟨⟨Z621,(R Z5083 u20 20),Z621,Z621⟩,⟨Z1734,(R (R Z5618 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z7002,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R u65 Z854 65),(R Z5187 u20 20),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1945 u46 46),(R Z5697 u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2771 u125 125),Z7457,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4469 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z5369,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2171,Z5859,Z2171,Z2171⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4985 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1487,(R Z5526 u100 100),Z1487,Z1487⟩,⟨Z2408,Z6878,Z2408,Z2408⟩,Z3500⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5119 u20 20) u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1773,(R (R Z5638 u32 32) u96 96),Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),Z7061,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3712⟩,⟨⟨Z908,(R (R Z5242 u32 32) u96 96),Z908,Z908⟩,⟨(R u7 Z1986 7),Z5735,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z7548,Z2839,Z2839⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4596,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1268 121),Z5393,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u75 Z2222 75),Z6581,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3255⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨(R (R Z1578 u23 23) u32 32),Z5558,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2440,Z6918,Z2440,Z2440⟩,Z3548⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5138 u20 20),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1825,(R Z5659 u100 100),Z1825,Z1825⟩,⟨(R u116 Z2649 116),Z7127,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3756⟩,⟨⟨Z958,Z5263,Z958,Z958⟩,⟨(R u71 Z2022 71),Z5761,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u87 87),Z7662,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R (R (R Z4137 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4376 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1056,Z5299,Z1056,Z1056⟩,⟨Z2072,Z5799,Z2072,Z2072⟩,⟨(R u57 Z2946 57),Z7778,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4912 u20 20),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1346 28),(R (R Z5440 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u124 Z2274 124),Z6764,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3359⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R (R Z5061 u20 20) u100 100),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R u65 Z1698 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6952,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3620⟩,⟨⟨Z811,(R Z5169 u20 20),Z811,Z811⟩,⟨Z1911,(R Z5682 u100 100),Z1911,Z1911⟩,⟨Z2735,Z7350,Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4440 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R Z5351 u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z5839,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z7823,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4951,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨Z2334,Z6852,Z2334,Z2334⟩,Z3456⟩,⟨⟨Z641,(R Z5101 u20 20),Z641,Z641⟩,⟨Z1746,(R (R Z5622 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z7009,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩,⟨⟨Z873,Z5202,Z873,Z873⟩,⟨Z1951,(R Z5702 u100 100),Z1951,Z1951⟩,⟨(R u62 Z2781 62),Z7464,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4475 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5374,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6029,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z4990 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5531 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2423,Z6888,Z2423,Z2423⟩,Z3506⟩,⟨⟨(R u94 Z686 94),(R (R (R Z5123 u20 20) u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1790,(R (R Z5643 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2633,Z7073,Z2633,Z2633⟩,Z3718⟩,⟨⟨Z912,(R Z5247 u100 100),Z912,Z912⟩,⟨(R u7 Z1993 7),Z5740,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u23 23),Z7602,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z3880⟩⟩,⟨⟨⟨Z247,Z4635,Z247,Z247⟩,⟨(R u121 Z1276 121),Z5400,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2228 75),Z6611,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z476,Z5026,Z476,Z476⟩,⟨Z1595,Z5572,Z1595,Z1595⟩,⟨Z2449,Z6924,Z2449,Z2449⟩,Z3569⟩,⟨⟨(R u71 Z745 71),(R Z5144 u20 20),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,(R Z5664 u100 100),Z1833,Z1833⟩,⟨Z2656,Z7154,Z2656,Z2656⟩,Z3760⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5268,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2035,Z5770,Z2035,Z2035⟩,⟨Z2888,Z7702,Z2888,Z2888⟩,(R Z4168 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4399,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u87 87),Z5304,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2079 u100 100),Z5806,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2956 121),Z7788,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4917 u20 20),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1378,(R Z5451 u100 100),Z1378,Z1378⟩,⟨(R u76 Z2281 76),Z6799,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3382⟩,⟨⟨(R u76 Z583 76),(R Z5068 u20 20),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1704 65),(R (R Z5609 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6975,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3642⟩,⟨⟨(R u1 Z830 1),(R Z5175 u20 20),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1921,(R Z5687 u100 100),Z1921,Z1921⟩,⟨Z2757,Z7379,Z2757,Z2757⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4447 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z5356 u100 100),Z1108,Z1108⟩,⟨Z2131,Z5844,Z2131,Z2131⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7831,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u7 Z342 7),Z4976,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R (R Z5514 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6858,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3472⟩,⟨⟨Z649,(R Z5108 u20 20),Z649,Z649⟩,⟨Z1758,(R (R Z5628 u32 32) u96 96),Z1758,Z1758⟩,⟨(R Z2581 u52 52),Z7027,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3677⟩,⟨⟨Z892,Z5212,Z892,Z892⟩,⟨(R (R Z1971 u110 110) u118 118),Z5711,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z7515,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4500 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5378,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2200,Z6139,Z2200,Z2200⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R Z410 u11 11),(R Z4996 u100 100),(R Z410 u11 11),(R Z410 u11 11)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5541,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2428,Z6893,Z2428,Z2428⟩,Z3522⟩,⟨⟨Z705,(R (R Z5128 u20 20) u100 100),Z705,Z705⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5649 u32 32) u96 96),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u116 Z2640 116),Z7087,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3729⟩,⟨⟨Z916,(R Z5252 u100 100),Z916,Z916⟩,⟨(R u71 Z2007 71),Z5747,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2856,Z7613,Z2856,Z2856⟩,Z3884⟩⟩,⟨⟨⟨Z285,Z4663,Z285,Z285⟩,⟨Z1282,Z5407,Z1282,Z1282⟩,⟨(R u75 Z2234 75),Z6673,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3317⟩,⟨⟨(R u76 Z481 76),Z5033,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5585,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2453,Z6928,Z2453,Z2453⟩,Z3586⟩,⟨⟨(R u71 Z751 71),(R Z5150 u20 20),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z5668 u100 100),Z1871,Z1871⟩,⟨Z2665,Z7293,Z2665,Z2665⟩,Z3775⟩,⟨⟨(R u116 Z1003 116),Z5276,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2044,Z5779,Z2044,Z2044⟩,⟨(R (R Z2904 u52 52) u64 64),Z7708,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26586 ok26586)
