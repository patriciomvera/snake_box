import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34378 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 1008894837687255184) (lf 9150620974244193681436) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1908873) (lf 8486529211176512684116) (lf 1908873) (lf 1908873)) (node (lf 16577781927) (lf 8781695095570539806740) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 1116991671687872519) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831877675) (lf 1080958477025542188) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192721) (lf 9150666047623862812768) (lf 62128917192721) (lf 62128917192721)) (lf 110621361574202983892762670)) (node (node (lf 29139004497941) (lf 7822338305145354944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 1035926878798266420) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 1130514567211335702) (lf 66526963769431) (lf 66526963769431)) (lf 7986667575)) (node (node (lf 88520954929289) (lf 810733700873879580) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 1053944574500356154) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 1130531062570352702) (lf 6510338081) (lf 6510338081)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 8264961094718503436332) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1053959967663145046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 8781695096670051434518) (lf 16175145191) (lf 16175145191))) (node (node (lf 647185) (lf 8264843990133075312664) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 837768495193604148) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 1130480481410842632) (lf 16175079633) (lf 16175079633)) (lf 1657386792662138960)) (node (node (lf 117110136316053) (lf 8855392002071987912728) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 8855355989767643299894) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 1130531060154433562) (lf 136903762043033) (lf 136903762043033)) (lf 1153058410315284696)) (node (node (lf 85232590957989897477251082) (lf 9150404801462079504412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 8412670172889455689804) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1130531064717836382) (lf 1859683) (lf 1859683)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 8855392013067104190508) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 1035951066443415642) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545428901930) (lf 8781650069469870669862) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731785) (lf 9150359763266782461976) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 8634031088580233429044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973385285) (lf 1103463281961631756) (lf 5973385285) (lf 5973385285)) (lf 811059)) (node (node (lf 84023517546408279848181766) (lf 1116976278525394968) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 1026920777310224438) (lf 105015642742935) (lf 105015642742935)) (node (lf 794715) (lf 1130517866685792292) (lf 794715) (lf 794715)) (lf 17249018097)) (node (node (lf 88521223397525) (lf 954848888949997596) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 8486511192379956658252) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727339076) (lf 5903624713299868942348) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3440941))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 8855446056262632734764) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 128651317035098) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 8781650089261079969866) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252833928) (lf 7896026202248525037592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695688749) (lf 1116991671688183860) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1130491477332590612) (lf 119311441748119) (lf 119311441748119)) (lf 1728691)) (node (node (lf 2214797335) (lf 8855491081263790243864) (lf 2214797335) (lf 2214797335)) (node (lf 171531867439128) (lf 8634112154473037873206) (lf 171531867439128) (lf 171531867439128)) (node (lf 69825498701855) (lf 1130517867088445482) (lf 69825498701855) (lf 69825498701855)) (lf 3383707)) (node (node (lf 6375596055) (lf 1080949679992815644) (lf 6375596055) (lf 6375596055)) (node (lf 1892547) (lf 8855401042256591503444) (lf 1892547) (lf 1892547)) (node (lf 65428391780391) (lf 8781532961585907662860) (lf 65428391780391) (lf 65428391780391)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3293521) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 9150666010240467468316) (lf 2886000675) (lf 2886000675)) (node (lf 15637979273) (lf 8634112170965712289876) (lf 15637979273) (lf 15637979273)) (node (lf 66527500755045) (lf 8191075027137100775446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293049477) (lf 1053944574500093963) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 819754094268170292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078755344) (lf 9150621013826612281444) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 131407411994831)) (node (node (lf 83417800140907063963435012) (lf 8412634115505134338072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 9150666023434607001652) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 1130534358420930582) (lf 53332287332377) (lf 53332287332377)) (lf 16577781975)) (node (node (lf 119307817394325) (lf 8633886960198017777692) (lf 119307817394325) (lf 119307817394325)) (node (lf 11732412989545260630046) (lf 8855446063959214129210) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510288977) (lf 1130517869235929162) (lf 6510288977) (lf 6510288977)) (lf 3211543))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 9150404810258172526636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509478091) (lf 8412724221582542372950) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175145189) (lf 8560289133987883630618) (lf 16175145189) (lf 16175145189))) (node (node (lf 253959) (lf 8855139800492854706200) (lf 253959) (lf 253959)) (node (lf 26941055082509) (lf 8265060178308352278580) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (lf 132507192107217)) (node (node (lf 117110136283269) (lf 8265105198911463276568) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751396) (lf 8265096208204882935862) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885013) (lf 1130496975696117792) (lf 16711885013) (lf 16711885013)) (lf 2056379)) (node (node (lf 102265051635858) (lf 8264979100320919928860) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161584323) (lf 9150539935839179931724) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 8559955857719852957704) (lf 15504023779) (lf 15504023779)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 8265105209906579554348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 123153758814298) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 8781623050071129653290) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 7896017195049270280216) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 963869282344288308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 1130491476795719692) (lf 119311307415701) (lf 119311307415701)) (lf 2007267)) (node (node (lf 118209782161559) (lf 8634085116382599184408) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 1116992771199811638) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794709) (lf 1130500274633703462) (lf 794709) (lf 794709)) (lf 2105585)) (node (node (lf 87971467575444) (lf 8634031075386093895708) (lf 87971467575444) (lf 87971467575444)) (node (lf 14295867589) (lf 1008918475173527628) (lf 14295867589) (lf 14295867589)) (node (lf 1603338648727093284) (lf 6493920523659648335884) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211569))) (node (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 15637815461) (lf 8634103141776224976940) (lf 15637815461) (lf 15637815461)) (node (lf 14027448523) (lf 8486529217773582450784) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 8560289168072744091736) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 8486322012608304431128) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 8634085131775761973300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564384919) (lf 1130507970007253012) (lf 14564384919) (lf 14564384919)) (lf 2007253)) (node (node (lf 5972893719) (lf 1080947481909264408) (lf 5972893719) (lf 5972893719)) (node (lf 1414164371814629418) (lf 9150639002936354357302) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 1130507971886301232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260681)) (node (node (lf 10625473221738958618640) (lf 8486511165991677591580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503909059) (lf 1026937269984641108) (lf 15503909059) (lf 15503909059)) (node (lf 13208400242012188368934) (lf 8781650055176219508748) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 810742496966901804) (lf 15235063971) (lf 15235063971)) (node (lf 15638143113) (lf 8855491114249139077204) (lf 15638143113) (lf 15638143113)) (node (lf 1621361844068098150) (lf 8560036930209727168534) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 774704907479523460) (lf 1053968763756265479) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167038635) (lf 8633895980591412068404) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206735) (lf 1117018060370149476) (lf 15101206735) (lf 15101206735)) (lf 131957436268750)) (node (node (lf 99516339626131) (lf 9150503878454858579992) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 8633913996089433210934) (lf 12550840499) (lf 12550840499)) (node (lf 14564384981) (lf 1130496975293464602) (lf 14564384981) (lf 14564384981)) (lf 2039929)) (node (node (lf 972865490711134356) (lf 7527091322972686172188) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819316918) (lf 8634112156672061128762) (lf 12819316918) (lf 12819316918)) (node (lf 123710025113761) (lf 1130534361910591562) (lf 123710025113761) (lf 123710025113761)) (lf 3326231))) (node (node (node (lf 1409392645) (lf 3391851) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 837764097147093036) (lf 125905692565667) (lf 125905692565667)) (node (lf 128656686547147) (lf 9150593984532266614870) (lf 128656686547147) (lf 128656686547147)) (node (lf 16712081641) (lf 8560289137286418513952) (lf 16712081641) (lf 16712081641))) (node (node (lf 81605370723245044590002182) (lf 6715389545532692463640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 8855355988668131672116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430150867) (lf 1130500272620437512) (lf 14430150867) (lf 14430150867)) (lf 141303419117745)) (node (node (lf 7822230218758660702340) (lf 8855401009271242670104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 8855392018564662329398) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 1130517866417356832) (lf 15101272217) (lf 15101272217)) (lf 2105581)) (node (node (lf 12483518610) (lf 918820091930968092) (lf 12483518610) (lf 12483518610)) (node (lf 1859779) (lf 1008918473160212556) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 8559964864919107715080) (lf 15772475619) (lf 15772475619)) (lf 3309863))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 1035922479141044268) (lf 12282290339) (lf 12282290339)) (node (lf 1062963875027697860) (lf 1117018059967332442) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224444023324234301610) (lf 8560262124484747264048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879456909) (lf 8486313005409049673752) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 8855401024664405458996) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023651)) (node (node (lf 963870386017198226) (lf 8486529178191163850776) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1107989974220062870) (lf 8634085132875273601078) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 696349) (lf 1130522264866586662) (lf 696349) (lf 696349)) (lf 3195139)) (node (node (lf 2214846491) (lf 963856088204754972) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 8855473095452583051340) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041039229124) (lf 7674512144379207122956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375413))) (node (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 127555161342116) (lf 8634112148975479734316) (lf 127555161342116) (lf 127555161342116)) (node (lf 1695947) (lf 1026943868799320160) (lf 1695947) (lf 1695947)) (lf 69826572574827)) (node (node (lf 14161191059) (lf 819738703521300504) (lf 14161191059) (lf 14161191059)) (node (lf 1450157) (lf 8486529193584326639668) (lf 1450157) (lf 1450157)) (node (lf 14967038103) (lf 1130534358286712852) (lf 14967038103) (lf 14967038103)) (lf 8121147495)) (node (node (lf 48929945329673) (lf 774704903854850076) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276715) (lf 8265060181606887161914) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269340878) (lf 1130522265537675312) (lf 123160269340878) (lf 123160269340878)) (lf 3195149)) (node (node (lf 123705863938201) (lf 1008892086894460956) (lf 123705863938201) (lf 123705863938201)) (node (lf 1777861) (lf 1117009263874228308) (lf 1777861) (lf 1777861)) (node (lf 16577798375) (lf 8560036929110215540756) (lf 16577798375) (lf 16577798375)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 9150395803058917769260) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1080980467258097748) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 8191327228716233981974) (lf 15638257893) (lf 15638257893))) (node (node (lf 918828892453707908) (lf 6715317487938654404632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128654404575394) (lf 837768492777685044) (lf 128654404575394) (lf 128654404575394)) (node (lf 14027432081) (lf 9150666053121420951658) (lf 14027432081) (lf 14027432081)) (lf 62129856913489)) (node (node (lf 99516339658901) (lf 8265096191712208519192) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 918834385582129206) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 1130514567479771162) (lf 136904298930391) (lf 136904298930391)) (lf 1693419988264484952)) (node (node (lf 1269787) (lf 8412535038512355262492) (lf 1269787) (lf 1269787)) (node (lf 17181425840) (lf 8855491099955487916090) (lf 17181425840) (lf 17181425840)) (node (lf 1013431976446263456) (lf 1130534362313244752) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 7896161321232462676012) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 1035945570495938646) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 8781650068370359042084) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 774702704831594520) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 954862083089530932) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1130522262853320712) (lf 14430134419) (lf 14430134419)) (lf 9445818464107209818288)) (node (node (lf 47832447000599) (lf 1026904284635807768) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 8265105215404137693238) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 1130496975964553252) (lf 6376087579) (lf 6376087579)) (lf 1720444884563640414)) (node (node (lf 15944730714125) (lf 8855355975473992138780) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1080976068271882316) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 8560262102494514708488) (lf 15772442787) (lf 15772442787)) (lf 3244331))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 126456052375714) (lf 94566456442924) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062963875027648652) (lf 1117019159478976602) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906726117) (lf 8560262132181328658494) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 810731504266543128) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 1026919677798596660) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856315822162) (lf 1130525561656688652) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2056403)) (node (node (lf 18143619768341) (lf 8634112137980363456536) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120623129) (lf 8486529194683838267446) (lf 8120623129) (lf 8120623129)) (node (lf 69825498701915) (lf 1130500274902138922) (lf 69825498701915) (lf 69825498701915)) (lf 3285391)) (node (node (lf 2080595991) (lf 1008892084881145884) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 8781316788803793485836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869))) (node (node (node (lf 42334217805837) (lf 1008892084880637959) (lf 42334217805837) (lf 42334217805837)) (node (lf 127555161325704) (lf 8855491092258906521644) (lf 127555161325704) (lf 127555161325704)) (node (lf 1958095) (lf 1035951068054077536) (lf 1958095) (lf 1958095)) (lf 69826438324303)) (node (node (lf 12013756563) (lf 8264979098121896673304) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1026919679543509044) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 1130494776001740822) (lf 1777753) (lf 1777753)) (lf 8523800663)) (node (node (lf 5972959257) (lf 8855211860285916020764) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998078618) (lf 9150539925943575281722) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967029966) (lf 1130514569895690302) (lf 14967029966) (lf 14967029966)) (lf 3211535)) (node (node (lf 10805780625) (lf 9150611967044938924060) (lf 10805780625) (lf 10805780625)) (node (lf 1908945) (lf 8634085149367948017748) (lf 1908945) (lf 1908945)) (node (lf 15504007335) (lf 8191327227616722354196) (lf 15504007335) (lf 15504007335)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8855491083462813499420) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 8634103163766457532500) (lf 14564335813) (lf 14564335813)) (node (lf 9076870068535266394278) (lf 7010456384819777716246) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 1116991671687872523) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831894059) (lf 1116987274044571692) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 1080987064327864416) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507192090855)) (node (node (lf 46731190542357) (lf 7896125281440327368728) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686353) (lf 8855491096656953032756) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 1130517865746268182) (lf 53332287348761) (lf 53332287348761)) (lf 16712130791)) (node (node (lf 119307817394327) (lf 8264952078723155656732) (lf 119307817394327) (lf 119307817394327)) (node (lf 69823216705591) (lf 1080966172667232314) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 1130534361105285182) (lf 53332690018385) (lf 53332690018385)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 1080981565830021206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016103) (lf 8191210137324945391642) (lf 16712016103) (lf 16712016103))) (node (node (lf 253963) (lf 8412417942723020161048) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 7822338320538517733428) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 1130484879457419272) (lf 15101206673) (lf 15101206673)) (lf 1657386792662138928)) (node (node (lf 99516339626117) (lf 9150539907251877609496) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557072917) (lf 9150503894947532996662) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 1130534358689366042) (lf 15101272277) (lf 15101272277)) (lf 1121531563521933528)) (node (node (lf 85232590957988797898440714) (lf 7527109337371195686940) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1130534363252768862) (lf 6913040483) (lf 6913040483)) (lf 3293473))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 9150539918246993887276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996941) (lf 1053965465221333082) (lf 5167996941) (lf 5167996941)) (node (lf 1630361895557480490) (lf 8781695105466144456742) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473609) (lf 774702707247513624) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8855392017465150701620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973385237) (lf 1130484879725854732) (lf 5973385237) (lf 5973385237)) (lf 1666396739890462770)) (node (node (lf 84023517546408279781031942) (lf 83571340165144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 1035927976699183158) (lf 135802505322663) (lf 135802505322663)) (node (lf 745557) (lf 1130525563267301412) (lf 745557) (lf 745557)) (lf 17249018081)) (node (node (lf 88521223397517) (lf 8265096193911231774748) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289283) (lf 8634085144969901506636) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 6051198665889813790732) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457325))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 15637815463) (lf 9150593961442522431532) (lf 15637815463) (lf 15637815463)) (node (lf 6375989323) (lf 1117024657037197402) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 8560262142076933308496) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 819738701105381400) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 98964502954036) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967054551) (lf 1130493676355878932) (lf 14967054551) (lf 14967054551)) (lf 9224480056518695862450)) (node (node (lf 48930482233367) (lf 9150638986443679940632) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 8855473083357955145782) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1130522265135022122) (lf 69825364451415) (lf 69825364451415)) (lf 3178761)) (node (node (lf 6375858207) (lf 1116978477548650524) (lf 6375858207) (lf 6375858207)) (node (lf 1761487) (lf 9150548947436481200212) (lf 1761487) (lf 1761487)) (node (lf 13208400242012188368994) (lf 7969930265536739541004) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 1080949680932519964) (lf 11208532131) (lf 11208532131)) (node (lf 15638143185) (lf 8855473099850629562452) (lf 15638143185) (lf 15638143185)) (node (lf 66528037642343) (lf 8560009908611962896406) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 1080976068271767559) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 8264961099116549947444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448525) (lf 8855491123045232099428) (lf 14027448525) (lf 14027448525)) (lf 1080995317913796814)) (node (node (lf 86321931657363) (lf 8486421091800106762264) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959873587) (lf 1080962875072053300) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 1130491477735243802) (lf 66526426865689) (lf 66526426865689)) (lf 16577781943)) (node (node (lf 119307817394313) (lf 8855247889082935050268) (lf 119307817394313) (lf 119307817394313)) (node (lf 11732696719070564040734) (lf 9150593969139103825978) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332287299617) (lf 1130522267282505802) (lf 53332287299617) (lf 53332287299617)) (lf 3227927))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 837764094731173932) (lf 11611185315) (lf 11611185315)) (node (lf 129206375243971) (lf 8486511197877514797142) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016101) (lf 8781650062872800903194) (lf 16712016101) (lf 16712016101))) (node (node (lf 385055) (lf 9150287705672744402968) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 8412634130898297126964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 1130493675550572552) (lf 5839167571) (lf 5839167571)) (lf 132507192107185)) (node (node (lf 6641530511650192507012) (lf 8412679151501408124952) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134152566751380) (lf 8412670160794827784246) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564368537) (lf 1130500274231050272) (lf 14564368537) (lf 14564368537)) (lf 2105595)) (node (node (lf 10470252690) (lf 8412553052910864777244) (lf 10470252690) (lf 10470252690)) (node (lf 15235326147) (lf 954875279644983372) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 6051207670890045292552) (lf 15772459235) (lf 15772459235)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 8412679162496524402732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 1035953265466703962) (lf 130306155323589) (lf 130306155323589)) (node (lf 129207851638955) (lf 8781650071668893925418) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 810731501850624024) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8265105214304626065460) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109380) (lf 1130493675819008012) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2007251)) (node (node (lf 118209782145171) (lf 8855446045267516456984) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 100064014581814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794701) (lf 1130507971215212582) (lf 794701) (lf 794701)) (lf 2105569)) (node (node (lf 87971467575436) (lf 8855392004271011168284) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369609413) (lf 8486529206778466173004) (lf 15369609413) (lf 15369609413)) (node (lf 130307497681061) (lf 7010429357724455305228) (lf 130307497681061) (lf 130307497681061)) (lf 3244337))) (node (node (node (lf 1253513) (lf 3408255) (lf 1253513) (lf 1253513)) (node (lf 15637717129) (lf 8855464070661142249516) (lf 15637717129) (lf 15637717129)) (node (lf 1712335) (lf 8634103170363527299168) (lf 1712335) (lf 1712335)) (node (lf 8855504637150434525356) (lf 8781650096957661364312) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 8633895965198249279512) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8855446060660679245876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967038163) (lf 1130514567077117972) (lf 14967038163) (lf 14967038163)) (lf 2007221)) (node (node (lf 18143619751945) (lf 1116976278928293912) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629402) (lf 1053942376819408950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 1130511270421233712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293449)) (node (node (lf 10625756950164884652056) (lf 8634085118581622439964) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15503909071) (lf 1035944469373599828) (lf 15503909071) (lf 15503909071)) (node (lf 15638257891) (lf 8781695091172493295628) (lf 15638257891) (lf 15638257891)) (lf 3211583)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8264952087519248678956) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766004360) (lf 9150639019429028773972) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1621361844068098148) (lf 8781397859094644441110) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 918820095555379332) (lf 1080992560946429959) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022243) (lf 8855256909476329340980) (lf 129205167022243) (lf 129205167022243)) (node (lf 16174948559) (lf 9150639029324633423974) (lf 16174948559) (lf 16174948559)) (lf 131957436235982)) (node (node (lf 117108525670547) (lf 918817895323631640) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 8855274924974350483510) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043093) (lf 1130500273828397082) (lf 136903762043093) (lf 136903762043093)) (lf 8121147497)) (node (node (lf 972861642219094152) (lf 7822239228152575868956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819243169) (lf 8855473085556978401338) (lf 12819243169) (lf 12819243169)) (node (lf 123709622460577) (lf 1130522267685158992) (lf 123709622460577) (lf 123709622460577)) (lf 3162395))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 8265060173910305767468) (lf 125906229436579) (lf 125906229436579)) (node (lf 128656552321218) (lf 1008923972731666518) (lf 128656552321218) (lf 128656552321218)) (node (lf 16712081641) (lf 8560054952304818077732) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695889) (lf 6862963498122637312024) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 9150503893848021368884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 1130507969201946632) (lf 14295916739) (lf 14295916739)) (lf 9445818464107210014928)) (node (node (lf 7822230220957683957892) (lf 9150548914451132366872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 9150539923744552026166) (lf 4228309031) (lf 4228309031)) (node (lf 16711884953) (lf 1130522264463933472) (lf 16711884953) (lf 16711884953)) (lf 2007277)) (node (node (lf 1286173) (lf 8265060165114212745244) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 1026932871938129996) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 6051252706886319079432) (lf 15504007363) (lf 15504007363)) (lf 3326247))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1053936877918961708) (lf 15503515811) (lf 15503515811)) (node (lf 936861435992506508) (lf 125352782102618) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224435015574619766954) (lf 8781623053369664536624) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14026940557) (lf 8633886957998994522136) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 9150548929844295155764) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 1130507969470382092) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2023635)) (node (node (lf 117659959230615) (lf 8855464059666025971736) (lf 117659959230615) (lf 117659959230615)) (node (lf 9076653868811560468630) (lf 8855446061760190873654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 1130525563401519142) (lf 630813) (lf 630813)) (lf 3219847)) (node (node (lf 2214846487) (lf 8265105201110486532124) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 9150621000632472748108) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 7969660049559096819724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391797))) (node (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 1044931881714614408) (lf 8855473077860397006892) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14966972619) (lf 8634112177562782056544) (lf 14966972619) (lf 14966972619)) (lf 69826572574823)) (node (node (lf 10403111059) (lf 7527109335172172431384) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 8634103146174271488052) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 1130488178931875862) (lf 135804653068439) (lf 135804653068439)) (lf 8121147479)) (node (node (lf 5972893717) (lf 8264916049926136627228) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 954865381624414266) (lf 105015911276699) (lf 105015911276699)) (node (lf 15034212566) (lf 1130525564072607792) (lf 15034212566) (lf 15034212566)) (lf 3244301)) (node (node (lf 10805813393) (lf 8486529180390187106332) (lf 10805813393) (lf 10805813393)) (node (lf 1908933) (lf 116556688998484) (lf 1908933) (lf 1908933)) (node (lf 15638257831) (lf 8560054943508725055508) (lf 15638257831) (lf 15638257831)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 810742499382820908) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 1117009264277127252) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257893) (lf 8560262110191096102934) (lf 15638257893) (lf 15638257893))) (node (node (lf 139271) (lf 7526974227183351070744) (lf 139271) (lf 139271)) (node (lf 128655344107691) (lf 8264979113515059462196) (lf 128655344107691) (lf 128655344107691)) (node (lf 132506252353741) (lf 1080992561886003306) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913457)) (node (node (lf 117108525703317) (lf 8412670144302153367576) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509721) (lf 1130517866014703642) (lf 123709622509721) (lf 123709622509721)) (lf 141303956185305)) (node (node (lf 50031738724379) (lf 8486322014807327686684) (lf 50031738724379) (lf 50031738724379)) (node (lf 17181425824) (lf 1053944575842664506) (lf 17181425824) (lf 17181425824)) (node (lf 1153045214564909216) (lf 1103509466550960216) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326235))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 954857685043019820) (lf 12148056197) (lf 12148056197)) (node (lf 5436448843) (lf 8855491115348650704982) (lf 5436448843) (lf 5436448843)) (node (lf 61030076604459) (lf 8781695104366632828964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 8264916047727113371672) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 8265096207105371308084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (lf 9445818464106941382832)) (node (node (lf 84022336846697872777953286) (lf 1035911484024766488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 9150548930943806783542) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107521051) (lf 1130500274499485732) (lf 6107521051) (lf 6107521051)) (lf 1720444884563640382)) (node (node (lf 1946378261) (lf 9150503880653881835548) (lf 1946378261) (lf 1946378261)) (node (lf 11953868503918561476612) (lf 1117004865827717196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8634112179769926238370) (lf 8560289124092278980616) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260715))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 8412724198492798189612) (lf 11879637157) (lf 11879637157)) (node (lf 1695823) (lf 126452293746778) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 8560289153779092930622) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 6863008534118911098904) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 1035926877187555380) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1130534357749841932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056371)) (node (node (lf 13745439023113) (lf 8855473066865280729112) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120606745) (lf 8634103147273783115830) (lf 8120606745) (lf 8120606745)) (node (lf 53332690001999) (lf 1130507971483648042) (lf 53332690001999) (lf 53332690001999)) (lf 3318163)) (node (node (lf 4228112411) (lf 1026906483659063324) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 8412679184486756958292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455)) (lf 3178809))) (node (node (node (lf 80999653353768227677749252) (lf 1008892084880637963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 9150638997438796218412) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8855491120846208843872) (lf 16040845519) (lf 16040845519)) (lf 69826438324271)) (node (node (lf 14161240211) (lf 8633913979596758794264) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8634112153373526245428) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 1130496975025029142) (lf 53332287348821) (lf 53332287348821)) (lf 8523800631)) (node (node (lf 5972893705) (lf 6715425576528734748700) (lf 5972893705) (lf 5972893705)) (node (lf 1126004372998013082) (lf 963872580879171642) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 1130517868430622782) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 123705863905425) (lf 1026906485403975708) (lf 123705863905425) (lf 123705863905425)) (node (lf 1712265) (lf 8855446078252865290324) (lf 1712265) (lf 1712265)) (node (lf 16577847527) (lf 8560262109091584475156) (lf 16577847527) (lf 16577847527)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 9150638988642703196188) (lf 2617548835) (lf 2617548835)) (node (lf 15638143173) (lf 8855464092651374805076) (lf 15638143173) (lf 15638143173)) (node (lf 1908841) (lf 8191048005539336503318) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 837769590141796359) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831861283) (lf 7527091336166825705524) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396716465226540220432) (lf 1117015861346893920) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192090831)) (node (node (lf 46732801155093) (lf 918817892907712536) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 9150639001836842729524) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 1130522263792844822) (lf 66526426882073) (lf 66526426882073)) (lf 16712130775)) (node (node (lf 119307280507017) (lf 8412526031313100505116) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216705583) (lf 1116994970223067194) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 1130525565414785092) (lf 53332690018337) (lf 53332690018337)) (lf 3195157))) (node (node (node (lf 106663500726404) (lf 3424615) (lf 106663500726404) (lf 106663500726404)) (node (lf 55528894275589) (lf 8633895976193365557292) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 1117010363385856086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908967) (lf 8781559990880253329434) (lf 1908967) (lf 1908967))) (node (node (lf 385035) (lf 8486204919017992585240) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 7896125296833490157620) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 1130485978969063432) (lf 16174948497) (lf 16174948497)) (lf 1657386792661942320)) (node (node (lf 117108525670533) (lf 954846692342661144) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 7896161326730020814902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 1130493677161185312) (lf 136904298930389) (lf 136904298930389)) (lf 1153058410180968664)) (node (node (lf 85232590957989897410068490) (lf 7822257242551085383708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1614019) (lf 8634031101774372962380) (lf 1614019) (lf 1614019)) (node (lf 7181475939) (lf 1130534363923857512) (lf 7181475939) (lf 7181475939)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 954857687458938924) (lf 1368103) (lf 1368103)) (node (lf 5436448837) (lf 1080987063388209242) (lf 5436448837) (lf 5436448837)) (node (lf 131407411962059) (lf 8560081977201117233194) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 7527082313574408159256) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 9150539922645040398388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704818709) (lf 1130485979237498892) (lf 5704818709) (lf 5704818709)) (lf 2023669)) (node (node (lf 100615582834835) (lf 8412724187497681911832) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 1053942375477100598) (lf 135802505322647) (lf 135802505322647)) (node (lf 745549) (lf 1130534359360454692) (lf 745549) (lf 745549)) (lf 2105593)) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 8855446073854818779212) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 6124985642184786214924) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3522861))) (node (node (node (lf 10268844169) (lf 3416479) (lf 10268844169) (lf 10268844169)) (node (lf 15637733513) (lf 1008900882987483180) (lf 15637733513) (lf 15637733513)) (node (lf 7449731147) (lf 131949851967578) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 8781623070961850581072) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 8264961083723387158552) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842879504) (lf 8412724202890844700724) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110881943) (lf 1130496974890811412) (lf 122610110881943) (lf 122610110881943)) (lf 2040053)) (node (node (lf 1677910025) (lf 1053925884144992280) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 1130525563669954602) (lf 69825364451359) (lf 69825364451359)) (lf 3211529)) (node (node (lf 1318945) (lf 85770363420700) (lf 1318945) (lf 1318945)) (node (lf 1892559) (lf 963886876946251860) (lf 1892559) (lf 1892559)) (node (lf 108203214782563847118798886) (lf 8560262104693537964044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473723)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 6715425585324827770924) (lf 11476967587) (lf 11476967587)) (node (lf 14564335753) (lf 9150621005030519259220) (lf 14564335753) (lf 14564335753)) (node (lf 66528037642341) (lf 7674593214670058078230) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552835717) (lf 128649974726663) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 8412535051706494795828) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 1053967665586847844) (lf 123709085573325) (lf 123709085573325)) (lf 131957436268774)) (node (node (lf 99516071190675) (lf 8633995044390051610648) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 1116991672091082804) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769369) (lf 1130493676758532122) (lf 66526963769369) (lf 66526963769369)) (lf 16577650871)) (node (node (lf 720660063086346376) (lf 9150395794262824747036) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96114251522628260181950494) (lf 1008908579568877626) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025179345) (lf 1130525565817438282) (lf 123710025179345) (lf 123710025179345)) (lf 3277079))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 8412553061706957799468) (lf 12148056227) (lf 12148056227)) (node (lf 113263389532354) (lf 8634085150467459645526) (lf 113263389532354) (lf 113263389532354)) (node (lf 16712016101) (lf 8560262115688654241824) (lf 16712016101) (lf 16712016101))) (node (node (lf 647199) (lf 702645113209454616) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 8486421107193269551156) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107603027) (lf 1130494775062216712) (lf 6107603027) (lf 6107603027)) (lf 132507191877809)) (node (node (lf 7822122132367603810436) (lf 8486466127796380549144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098977826827436180) (lf 8486457137089800208438) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762026649) (lf 1130507970812559392) (lf 136903762026649) (lf 136903762026649)) (lf 2056429)) (node (node (lf 12483526811) (lf 8855274910680699322396) (lf 12483526811) (lf 12483526811)) (node (lf 1663171) (lf 963882476483821644) (lf 1663171) (lf 1663171)) (node (lf 15369789635) (lf 6124994647185017716744) (lf 15369789635) (lf 15369789635)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 1008900880974168108) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 1053967664244621402) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234498250) (lf 8781695107665167712298) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 9731940489) (lf 8264952076524132401176) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 8412679166894570913844) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109332) (lf 1130494775330652172) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2007219)) (node (node (lf 100065759912082) (lf 9150593950447406153752) (lf 100065759912082) (lf 100065759912082)) (node (lf 1107989974220161174) (lf 8412724203990356328502) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794653) (lf 1130514568285077542) (lf 794653) (lf 794653)) (lf 3162371)) (node (node (lf 86321998758028) (lf 9150539909450900865052) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369674949) (lf 8855464088253328293964) (lf 15369674949) (lf 15369674949)) (node (lf 130307766132901) (lf 7231790286609372577804) (lf 130307766132901) (lf 130307766132901)) (lf 3309873))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 15637815433) (lf 9150611975841031946284) (lf 15637815433) (lf 15637815433)) (node (lf 14966989007) (lf 8855464099248444571744) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 8781695132953935151192) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 8855256894083166552088) (lf 10403094675) (lf 10403094675)) (node (lf 1369155862660497424) (lf 9150593965840568942644) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134423) (lf 1130517865612050452) (lf 14430134423) (lf 14430134423)) (lf 2023543)) (node (node (lf 2214797333) (lf 6641602571436743295004) (lf 2214797333) (lf 2214797333)) (node (lf 1414164371814563866) (lf 1080963974583681078) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658223678075989245982) (lf 1130514568956166192) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326217)) (node (node (lf 10625756950164884619280) (lf 8855446047466539712540) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 126458200178882) (lf 1053958868151517268) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040927463) (lf 8559964871516177481748) (lf 16040927463) (lf 16040927463)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8486313016404165951532) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1053958869493825620) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 7969849206241004863510) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918828891648401540) (lf 6346382606463792283672) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266125508770) (lf 9150404814656219037748) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101206733) (lf 9150666050922397696102) (lf 15101206733) (lf 15101206733)) (lf 131407344877774)) (node (node (lf 117110136283283) (lf 7896161310237346398232) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 837769594705231926) (lf 12148170899) (lf 12148170899)) (node (lf 119311441764505) (lf 1130507970409906202) (lf 119311441764505) (lf 119311441764505)) (lf 8121147481)) (node (node (lf 972865490711134344) (lf 819740900128636956) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17248542881) (lf 9150620990736868098106) (lf 17248542881) (lf 17248542881)) (node (lf 141302345375905) (lf 1130525566220091472) (lf 141302345375905) (lf 141302345375905)) (lf 3195163))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 8633995055385167888428) (lf 12148121765) (lf 12148121765)) (node (lf 128656686538946) (lf 9150611998930776129622) (lf 128656686538946) (lf 128656686538946)) (node (lf 1974505) (lf 8560081973902582349860) (lf 1974505) (lf 1974505))) (node (node (lf 1687696) (lf 7822194189957278826520) (lf 1687696) (lf 1687696)) (node (lf 97318390292645) (lf 918833288486420532) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1130514566271811592) (lf 14295916691) (lf 14295916691)) (lf 9445818464107210014896)) (node (node (lf 7822230220957885309060) (lf 963853891597418520) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228309015) (lf 954863185017077814) (lf 4228309015) (lf 4228309015)) (node (lf 9150593986187843240088) (lf 1130525562998865952) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 140754267570412)) (node (node (lf 18143888236565) (lf 8412634117704157593628) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 1035940071327088716) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 8191075019440519381000) (lf 15504007331) (lf 15504007331)) (lf 3162411))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 15503646887) (lf 1080958476085837868) (lf 15503646887) (lf 15503646887)) (node (lf 1062963875027697804) (lf 1053968763756265562) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444022773874507946) (lf 8560289146082511536176) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10805715081) (lf 8855247886883911794712) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 963869284760207412) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 117659959222418) (lf 9150611964845915668504) (lf 117659959222418) (lf 117659959222418)) (node (lf 3691421721) (lf 9150593966940080570422) (lf 3691421721) (lf 3691421721)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 4228128799) (lf 8412679153700431380508) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 9150666036628746534988) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 8191020978444014092300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565))) (node (node (node (lf 1155085) (lf 1008889885857349639) (lf 1155085) (lf 1155085)) (node (lf 127554490237064) (lf 9150620983040286703660) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040714443) (lf 8855473106447699329120) (lf 16040714443) (lf 16040714443)) (lf 69826572574799)) (node (node (lf 12013723795) (lf 7822257240352062128152) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8855464075059188760628) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 1130491477466808342) (lf 16577650839) (lf 16577650839)) (lf 8121147447)) (node (node (lf 2214797321) (lf 8412490002516081475612) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 8265096210403906191418) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034212558) (lf 1130531061630828592) (lf 15034212558) (lf 15034212558)) (lf 3326221)) (node (node (lf 123705863938193) (lf 8634103132980131954716) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613961) (lf 8412724220483030745172) (lf 1613961) (lf 1613961)) (node (lf 16040911075) (lf 8560081965106489327636) (lf 16040911075) (lf 16040911075)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 7822239236948668891180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1008923970718351446) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905372803303) (lf 8560289131788860375062) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 253969) (lf 7822122132363240767512) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 8633913994989921583156) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709085556881) (lf 1117021358905032810) (lf 123709085556881) (lf 123709085556881)) (lf 62129856716849)) (node (node (lf 99516071190661) (lf 8486457120597125791768) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824099) (lf 8412634131997808754742) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 1130522264061280282) (lf 16711885015) (lf 16711885015)) (lf 9445854497302812360920)) (node (node (lf 85231410240267290920763402) (lf 8633895967397272535068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750240481440) (lf 954875277229064268) (lf 140750240481440) (lf 140750240481440)) (node (lf 1153045214564843680) (lf 1130531064315183192) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 8265096202707324796972) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 9150666042126304673878) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098570) (lf 7969849215037097885734) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473613) (lf 8412490000317058220056) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 8412670159695316156468) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933445) (lf 1130531058946473992) (lf 5704933445) (lf 5704933445)) (lf 9445818463007429755056)) (node (node (lf 84023517438318590189256710) (lf 1053925882802683928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 963870384271835190) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1130507971080994852) (lf 52232909840411) (lf 52232909840411)) (lf 1720444884563509310)) (node (node (lf 18143888187405) (lf 918820094346887196) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 112158642487372) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (lf 3375405))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 8486511174787770613804) (lf 11208532105) (lf 11208532105)) (node (lf 5436465227) (lf 1080992560946430042) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 8781650085962545086532) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027071633) (lf 7527091320773662916632) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 1053941275965472820) (lf 7449600047) (lf 7449600047)) (node (lf 122610110882003) (lf 1130485979774369812) (lf 122610110882003) (lf 122610110882003)) (lf 1859795)) (node (node (lf 1677910037) (lf 9150620972045170425880) (lf 1677910037) (lf 1677910037)) (node (lf 171527438237720) (lf 8855464076158700388406) (lf 171527438237720) (lf 171527438237720)) (node (lf 69825498701911) (lf 1130511270018580522) (lf 69825498701911) (lf 69825498701911)) (lf 3449251)) (node (node (lf 6375596059) (lf 1035913683048022044) (lf 6375596059) (lf 6375596059)) (node (lf 1695939) (lf 8486466160781729382484) (lf 1695939) (lf 1695939)) (node (lf 61029942616103) (lf 8560054939110678544396) (lf 61029942616103) (lf 61029942616103)) (lf 3277113))) (node (node (node (lf 81000833945388945089052676) (lf 94564040146951) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 1053936879261270060) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 9150639026026098540640) (lf 1712209) (lf 1712209)) (lf 110620845065368920025317422)) (node (node (lf 7748434236364146507923) (lf 8855274908481676066840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 8855473082258443518004) (lf 1450129) (lf 1450129)) (node (lf 66526426882133) (lf 1130500273559961622) (lf 66526426882133) (lf 66526426882133)) (lf 7986798679)) (node (node (lf 88520954929301) (lf 7527082315773431414812) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126002723126591642) (lf 1008908577555562554) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338137) (lf 1130522266477199422) (lf 6510338137) (lf 6510338137)) (lf 3260687)) (node (node (lf 15100813465) (lf 8634112140179386712092) (lf 15100813465) (lf 15100813465)) (node (lf 1908953) (lf 9150593983432754987092) (lf 1908953) (lf 1908953)) (node (lf 135805726941351) (lf 8781623037976501747732) (lf 135805726941351) (lf 135805726941351)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1053928083168247836) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 9150611997831264501844) (lf 14564237449) (lf 14564237449)) (node (lf 62129454243941) (lf 6051252714582900473878) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552868493) (lf 1053944574500093959) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 7822239241346715402292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 8634112179761805312100) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 8265060162915189489688) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1053941277307781172) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 1130525562327777302) (lf 66526963769429) (lf 66526963769429)) (lf 16712130743)) (node (node (lf 88520954912905) (lf 8486313007608072929308) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705567) (lf 102263037837370) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689952801) (lf 1130534361507938372) (lf 53332689952801) (lf 53332689952801)) (lf 3162391))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 8855256905078282829868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455107) (lf 117656200626262) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175145189) (lf 8560262112390119358490) (lf 16175145189) (lf 16175145189))) (node (node (lf 647179) (lf 8633778871607937433624) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 918833286070501428) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855446076609906966672) (lf 1130488177992351752) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1657386792259289136)) (node (node (lf 117110136348821) (lf 963853889181499416) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 954863182601158710) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493337) (lf 1130494776672829472) (lf 123709622493337) (lf 123709622493337)) (lf 2056427)) (node (node (lf 102814874558611) (lf 837755298638151708) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 8855392030659290234956) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 963864884297777196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 1117015860944044122) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 8560262121186212380714) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 7822230218754297856024) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 954862085505450036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 1130488178260787212) (lf 119311307530389) (lf 119311307530389)) (lf 2056437)) (node (node (lf 118207768879251) (lf 8486511163792654336024) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 1080963973643976758) (lf 135801968320663) (lf 135801968320663)) (node (lf 745501) (lf 1130496976098770982) (lf 745501) (lf 745501)) (lf 17248952545)) (node (node (lf 88521223348365) (lf 8486457122796149047324) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 9150593979034708475980) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 6272559594774731063308) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178801))) (node (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 8486529189186280128556) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 136347898544218) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 8781650092559614853200) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 8412535036313332006936) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660497452) (lf 8486511179185817124916) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16577667287) (lf 1130500273425743892) (lf 16577667287) (lf 16577667287)) (lf 2007269)) (node (node (lf 48929945346057) (lf 9150666008041444212760) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 8855491097756464660534) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418639) (lf 1130534359763107882) (lf 69825364418639) (lf 69825364418639)) (lf 3227913)) (node (node (lf 53328528793625) (lf 8412724189696705167388) (lf 53328528793625) (lf 53328528793625)) (node (lf 1892567) (lf 1008922871206723668) (lf 1892567) (lf 1892567)) (node (lf 13208400238713586335782) (lf 8560289126291302236172) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 7822230229749414133804) (lf 12013838499) (lf 12013838499)) (node (lf 15638077577) (lf 1035944470984310868) (lf 15638077577) (lf 15638077577)) (node (lf 1621357445551800420) (lf 7969741119849947774998) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112711552966797) (lf 8456454151) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 8486322028001467220020) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595533) (lf 9150666049822886068324) (lf 132505178595533) (lf 132505178595533)) (lf 1080995317913796814)) (node (node (lf 117108257235091) (lf 8855355973274968883224) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 837769592289312822) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 1130494776270176282) (lf 123709622509781) (lf 123709622509781)) (lf 1117028512710705334)) (node (node (lf 7969714099905612644488) (lf 810733703289798684) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325111) (lf 8634103149472806371386) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 1130531063375659082) (lf 123710025179297) (lf 123710025179297)) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 8633913990591875072044) (lf 15369281699) (lf 15369281699)) (node (lf 1053955576194228418) (lf 8855446079352376918102) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1908965) (lf 8781623044573571514400) (lf 1908965) (lf 1908965))) (node (node (lf 647215) (lf 6641602569237720039448) (lf 647215) (lf 647215)) (node (lf 1351106279510458380) (lf 8633995059783214399540) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 1130496974085505032) (lf 6107619411) (lf 6107619411)) (lf 132507057660081)) (node (node (lf 7822230220957885309074) (lf 8634040080386325397528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134152566636692) (lf 8634031089679745056822) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711950553) (lf 1130514567882424352) (lf 16711950553) (lf 16711950553)) (lf 2105589)) (node (node (lf 102265051635858) (lf 7822338307344378200092) (lf 102265051635858) (lf 102265051635858)) (node (lf 1728707) (lf 8265105227498765598796) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 8191029983444245594120) (lf 15369789603) (lf 15369789603)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1026915279752085548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 1080989262411497562) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234498218) (lf 7969930285327948841008) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10805715085) (lf 8412526029114077249560) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 8634040095779488186420) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1130496974353940492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056439)) (node (node (lf 117657945956498) (lf 1008889887871205400) (lf 117657945956498) (lf 117657945956498)) (node (lf 1107986125593821334) (lf 8486511180285328752694) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 696397) (lf 1130517866820010022) (lf 696397) (lf 696397)) (lf 3187075)) (node (node (lf 87971467526284) (lf 954848891365916700) (lf 87971467526284) (lf 87971467526284)) (node (lf 14295801989) (lf 9150611993433217990732) (lf 14295801989) (lf 14295801989)) (node (lf 130307497435301) (lf 7453151215494289850380) (lf 130307497435301) (lf 130307497435301)) (lf 3326257))) (node (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 1026915281496997932) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040730831) (lf 9150612004428334268512) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 8781695136252470034526) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013707411) (lf 9150404799263056248856) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660481040) (lf 1008905281033994292) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16577716439) (lf 1103509461987557396) (lf 16577716439) (lf 16577716439)) (lf 8523817079)) (node (node (lf 1677893641) (lf 7822194192156302082076) (lf 1677893641) (lf 1677893641)) (node (lf 1414162721943142426) (lf 918836584605384762) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 1130517867491098672) (lf 123710025162959) (lf 123710025162959)) (lf 3178765)) (node (node (lf 10805813401) (lf 9150593952646429409308) (lf 10805813401) (lf 10805813401)) (node (lf 1712325) (lf 1080980466318393428) (lf 1712325) (lf 1712325)) (node (lf 131407277777063) (lf 8560027921910960783380) (lf 131407277777063) (lf 131407277777063)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8633886968994110799916) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 9150666041026793046100) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835916005) (lf 8191210135125922136086) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828892453732493) (lf 6641530511643681980440) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944578930204834) (lf 819754096684089396) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16174948557) (lf 1117019159881777254) (lf 16174948557) (lf 16174948557)) (lf 1974385)) (node (node (lf 86321931657349) (lf 954846689926742040) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550856883) (lf 7822338321638029361206) (lf 12550856883) (lf 12550856883)) (node (lf 15101272279) (lf 1130511268944838682) (lf 15101272279) (lf 15101272279)) (lf 8121032793)) (node (node (lf 972865490711117960) (lf 8264961085922410414108) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12752126112) (lf 1035930177333149754) (lf 12752126112) (lf 12752126112)) (node (lf 1153045214564909264) (lf 1130531063778312272) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244315))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 9150503889449974857772) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 9150621006130030886998) (lf 1679437) (lf 1679437)) (node (lf 2040041) (lf 8560262117887677497380) (lf 2040041) (lf 2040041))) (node (node (lf 1187857) (lf 7895981166252251250712) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 7896161325630509187124) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1130517864806744072) (lf 14430134467) (lf 14430134467)) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 1008889885857890328) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 963870381855916086) (lf 3691307031) (lf 3691307031)) (node (lf 6376087627) (lf 1130534359092019232) (lf 6376087627) (lf 6376087627)) (lf 69826438225983)) (node (node (lf 18143888236557) (lf 8633995046589074866204) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1053954470105006156) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 8560009900915381501960) (lf 15772442819) (lf 15772442819)) (lf 3195179))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 1116987273641672748) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 1080990361923141722) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177963) (lf 8781650074967428808752) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 9150395792063801491480) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 1008905279020679220) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 1130517865075179532) (lf 52232775720983) (lf 52232775720983)) (lf 2056419)) (node (node (lf 1253401) (lf 1026904286380720152) (lf 1253401) (lf 1253401)) (node (lf 8120623157) (lf 1008906380545622070) (lf 8120623157) (lf 8120623157)) (node (lf 53332690034775) (lf 1130534359494672422) (lf 53332690034775) (lf 53332690034775)) (lf 3260675)) (node (node (lf 6375612447) (lf 8855401011470265925660) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 963886874530332756) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 8559955859918876213260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717))) (node (node (node (lf 24740152582149) (lf 1008889885857349643) (lf 24740152582149) (lf 24740152582149)) (node (lf 127555161342088) (lf 1035922480751755308) (lf 127555161342088) (lf 127555161342088)) (node (lf 1827023) (lf 9150621011627589025888) (lf 1827023) (lf 1827023)) (lf 69826438324327)) (node (node (lf 14161207443) (lf 837753099614896152) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 9150611980239078457396) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 1130493676490096662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523800679)) (node (node (lf 48930482233353) (lf 8633850931400998748188) (lf 48930482233353) (lf 48930482233353)) (node (lf 1126004372998078634) (lf 8855392020763685584954) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269340878) (lf 1130534360165761072) (lf 123160269340878) (lf 123160269340878)) (lf 3162383)) (node (node (lf 15100813469) (lf 8855464061865049227292) (lf 15100813469) (lf 15100813469)) (node (lf 1777873) (lf 8486511196778003169364) (lf 1777873) (lf 1777873)) (node (lf 131407143526567) (lf 7674755343157132083220) (lf 131407143526567) (lf 131407143526567)) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 819749696221659180) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1026938369496268886) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145191) (lf 8781650060673777647638) (lf 16175145191) (lf 16175145191))) (node (node (lf 385041) (lf 702645110793535512) (lf 385041) (lf 385041)) (node (lf 128655344099490) (lf 9150422829054728552500) (lf 128655344099490) (lf 128655344099490)) (node (lf 132505178579089) (lf 1117024657439916144) (lf 132505178579089) (lf 132505178579089)) (lf 62129454063665)) (node (node (lf 117108257235077) (lf 8634031073187070640152) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824083) (lf 8486421108292781178934) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 1130525562596212762) (lf 14564384921) (lf 14564384921)) (lf 1153058410315284712)) (node (node (lf 85232590831888008332066826) (lf 8855256896282189807644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17181311136) (lf 8265096220299510841420) (lf 17181311136) (lf 17181311136)) (node (lf 1153045214162190496) (lf 1130534362850115672) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 8412670155297269645356) (lf 15369281669) (lf 15369281669)) (node (lf 5167996997) (lf 1026943867054456922) (lf 5167996997) (lf 5167996997)) (node (lf 1630363545429098538) (lf 8560262118987189125158) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957261) (lf 8633850929201975492632) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 8486457135990288580660) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 1130534357481406472) (lf 46734814781461) (lf 46734814781461)) (lf 974947)) (node (node (lf 84023517546404981246148614) (lf 1080947480969560088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 1008906378532306998) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1130514568150859812) (lf 50033349713947) (lf 50033349713947)) (lf 1720444884026638398)) (node (node (lf 1946329101) (lf 7896161312436369653788) (lf 1946329101) (lf 1946329101)) (node (lf 14295802051) (lf 8412724216084984234060) (lf 14295802051) (lf 14295802051)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (lf 3391789))) (node (node (node (lf 1188963496839159814) (lf 3473785) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637733541) (lf 8634085127377715462188) (lf 15637733541) (lf 15637733541)) (node (lf 6376005711) (lf 1117021358502264922) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 8781623067663315697738) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 7822239225953552613400) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1080962874132348980) (lf 1450033) (lf 1450033)) (node (lf 14564384979) (lf 1130488178797658132) (lf 14564384979) (lf 14564384979)) (lf 1859763)) (node (node (lf 18143619768329) (lf 1035911485635477528) (lf 18143619768329) (lf 18143619768329)) (node (lf 171531867439156) (lf 9150611981338590085174) (lf 171531867439156) (lf 171531867439156)) (node (lf 69825498701903) (lf 1130514568553513002) (lf 69825498701903) (lf 69825498701903)) (lf 3482023)) (node (node (lf 4228112407) (lf 1053928081825939484) (lf 4228112407) (lf 4228112407)) (node (lf 1761475) (lf 8634040113371674230868) (lf 1761475) (lf 1761475)) (node (lf 61029808365607) (lf 8560081960708442816524) (lf 61029808365607) (lf 61029808365607)) (lf 3309881))) (node (node (node (lf 81000834017446539126980612) (lf 94566456066055) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 9150666019036560490540) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192781) (lf 1053965466563592288) (lf 62128917192781) (lf 62128917192781)) (lf 110621361578709332299202606)) (node (node (lf 1220629) (lf 9150422813661565763608) (lf 1220629) (lf 1220629)) (node (lf 1974449) (lf 9150620987438333214772) (lf 1974449) (lf 1974449)) (node (lf 48934106603545) (lf 1130507970141470742) (lf 48934106603545) (lf 48934106603545)) (lf 7986798647)) (node (node (lf 84122774184073) (lf 7822230220953321111580) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 1035930175722438714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338129) (lf 1130525565012131902) (lf 6510338129) (lf 6510338129)) (lf 3293455)) (node (node (lf 15100813457) (lf 8855473069064303984668) (lf 15100813457) (lf 15100813457)) (node (lf 1777801) (lf 1008922873220038740) (lf 1777801) (lf 1777801)) (node (lf 16040911015) (lf 8560289130689348747284) (lf 16040911015) (lf 16040911015)) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p34378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c142887f01461c842f480710db61b3c78f82fd072634dc1c880b50662116c53b8d57069e091c78387ad1a461d543bd80b1019236647848469146a368a53bc72b0d8e09541318a771b4a18247484f1f9e06359c3948a310e4e29f4141887f00e2028c6bb8ef91b321cac1cf8f1d81ba293e23580b4844308845278da31e1301c4051872907220cc41a08d5700aa082416982470f521eb43a787550f8e1dec7848d7712ee0b92784c0a305fa0e4c69b80b508b611b405880c91b31293e038822101461ca4778839106620d046ab805504120b4c12387ad0eaa1dec05880b712ee0e4c69b80c91b323c1c05a8d2308d228d629e8d9092ef02dc6bb8ef9017a030c3a8cd9919b632fc01d80b50916025220bc0cb1b310a5e07180e9149d08962c88d9884433c746d18d0901461c842f487290e4e1b6c367838107220cc41a7825504a20a5c6b38f1f1a4603a411282210742105c7518d9084431e243a987510f0e1d3c3b780e900e2014c1108027002e081c6a28049008a09746788cdb197e02e40dc807a844b014c0a1813b09aa05840b485731e1234da110c0530f0e1e243a787530fb61d444bb82431e4208946a28221002d25de36d832117a20d7412e8165197d08961218f21044a351220bcd230e521c9c20e8417145e28d40cd847712ee3c8e75d80b49e430d741af8a1502d2182452d4f1f80a61ca436d86c70362006407180ed19e20cac0ae8243027635143c383230e9e1f6c1ae4f1d9a12014c05187210e521b6c36385631e2a14f469181b11e06006400f80e301da359c67883910662050c195878704861d3c6a287a5040e0c8c01b82269e371e3c1048f19848e3c5e3ad87b09e2b1c9c4234f1383ee1672788c86b106321944184f0f8f6202c43ad877e9e0f1ca47804f038e521c9c14d40a3815234dc1c980a31aed02a639481d103a63c0a051c72907220cc405580a3013a1cac39382df05ca0e7c3e387c90e9e1d4c3d487711e0e0a6c7828d671b4611b42398d991b2202a46ab83411a12076469181ad0382070c6788cdb087a00c403f40a9815602a4786c209048d3c1e7838d2303b207746848da31e1713c42bc4f079e0e3c142ba8da29e13163c6cf4f078e5206b40d881f701e634dc0e98d089e0b1ca40f081dd1e0734246918f0181e606c277fc2e501623bf63e38efb90c21dda77cc72701960b943e3874f0eee02c422e88469def06cc0da81b719e2336c77ac04301213bc63938463108f2f4c6c847218c5e1c823afc75f108d39ee2aa859c94cf035c1cf4a5b8dde1cec51bce7b0e311c8639086c70e5a1b5c1f885d08e431c8451b4a4f8ec2348a51bc8bd146e18ac521854314ad28de396872b0e4e1b5c36786c70ba21c741e583c114f6295c51b84330832364245ec6d90d8e22f2525c47d08a128fe11e8bd0917b0f3426547618e5206c23aec4770af11c866cf87170c5e36922f4c38114de3bcc3908a6d0dde1cec433876110ae296c6cf875d145a1c5c2f4475d9de61c845368a6f07021bbc39d88670ec2215c52d8d9f0db21b1c3ae88bd0e2e142c0bd8da5147e32fc20484ca945b1b6c367834e8ebb3bcc3908a6d14de0e04377873b10ce1d8442b8a5b1b3e1ca45168a4f0db21b1c0a48145149606c427e8d23147e066c266811b12e917a66d2872114da29bc1c086ef0e7621b43ae8825048a17cc2f48a6694b729bc37786d70d9e13e438c86051de20954301472194b6293c39085250a8628fa390c72b0d9e1b1c3904ef38e520e42778ca6f0702299c37b872714d219dc39d88670ec2215c38c86050c1629ac777c72d0e561c9c17f86b50d7a11bc34a4eed8dd20f242654eeb842a085c3714ee98dca14a4311871c9dcf07e4772c2fd073d3b8e03582769dc3019c0fc81949dbf05241a74edd8dde1cf23e9c8650fa53b6e08c8ed78dd63b5a76cc4a501693b5e187832a9dab1c1c763461d8dca1d0430e4ed384220092768c1190dca0c441954ecf82360722766c6e90962145408d84cc94b7296c2a08a4e9d971ba4188812106553b26382851d1d8f1d14762c6e50e41214642886c28c3b187438e4ec38dca18c438e4ec183ee167a406c86910193afe394837906f60c7414c47d590ba1f52181c30301693af600f80210b753aee0f9808503953ae609c84da9d6f1b5c36487348fef19941e984508e9b0eec00b87f710c21d3275ac7390d42219c43488409d671b9c2654eb186fa083414c4eaf89e213ac07e4e8d864e03bc0954bd5875a3a325e9c471075a10d25e8c6eb06512f2e5e58bcd979a181c3068bd2979b2f543048bd097972f3c5e6860b17953ab63d488610f8d0df6394837c9d5711dc27885708fd321843f44ea981660802753c83b0f1917ae2f585f10dc53a9618883288423083c10886e29d4711cc21a4ea18e0a15ca74fc6b31d3b11ec05a47258e8a1c9274dc7030e453a6606a818104013a5e075812c9d2b14bc3924e938dca1c92748c6cf0e3e2a0a5cdc7270e522e6a747c86110053a36238842c8b2b165439a4e8b996a14f465d4e8984023a1e3a587348b23164423685748467090411980249d0b084c14a4e8390b2206e432881a8d971b643658e818cd21cd273fc5ff1ce139f624884a3016939ee42b8e7990d2219a73bc0fb035539d673a8bfb09fa30ba73ac5010a0e2f82739c4b3096a0092738c21304b1) (ReplayFast.packedGroup 6 0x2c27a0c0bd006601ec1728f3b8ee23ce643187c8962711a405a4a278e521c9c5898a2705022d9a79bcf3101611c8639080b09e6b21543c54f318f16285e42a877a8e431df4753813a878b026c39080a900161cac3948391016a0e7c1a08f25078a0a8450b47cd81621a74175c77f05d61d6e3ad87cc942f285c23b8ce399c6347c0f08cf299c707640ee8d06942f1cb43958727142e344c6ac8bd308d611dc6b686b91ade35cc31d853d18ba1a6412f8d74942f285422d800908d609743a8400985a21c9c1728eff0f8e0024029874f19f61ed45e982890c76340250ac06f00e234423a8c0cb018632da1e2c20b008a1cb436d86d90dae1b1c04a8ef5065603f4121802504be0f142e847218152002c396872b0e521b6c36382c30ea20e4419883410652026c1cf80b51e4a3bd43908ce3142a0c8c6738cdd19be0b440ec8f30942b1c9c50d8a1704aa19dc50a4f3180de116c02980e91dfe032c79a846b19d9338e6868f3b19c51c8639682c30e560e7c77a8f411e721c8435c848f012a3cdc67b8d0d01d23cc279bc2a31a2233ec79b8ce49e833cec79e82a31e7f344c0ec8cfc9e7b34440ec8cfa9e7733dc0ec8d0c8e431cb4161872b073e3bd436d86c706523ce43908d0d19c701bc6714f399a2634ec67e8ce71e6f03a479a4ef5838e3bd279ac053064605741ae813b14de1f6a390c2a31a2233ec02980e91e6a02440138043007633943908cae9e6b1c9c0e381ef19ca0c8c0ae88d311aa19c446c4ce388b61cb416186db0db234ec67b8d0d1a72014c0748f31012a024421b81c701fa338c012815d0742109c09d8d3f0f1218ec3a98f338ffa1082798c053004e010c01d8ce319561c860ae872094df21843c34a6b8e4e29a4537867114d53cbe029802d0182057c796c0591e5702c477dcefb0ec51e6641d87988ea31ca4128839081531ca43938f2880171cb4394872700161d4405180a905863ca6109829e81530bc400540a38ea235146ab820500aa002c15087290146027405580a91a6e0e4c6bb8ef90721028e00580a305e235da051c7511aae028c00582a10e5a1ca439382df05860a7c00f87611a4601bc7948f210196293c6cc4f2981463c9e22d80b49e430b3402a8efe9e130a84172422184421ea2423c1d902751d463a888471a6e3c946918ef30662002c15d8d771e1232fc06180510572359c165807101460a8479080b50e9e116c3d48eff1e1a07646ab83411a113c960e189769e43030c78fc7c705c93c66015816f00b13c2639483910ea2002c15d8d7704ba355c15c8d670412015416580a30662091c3d4874f0f8e02d43a8800b057635dc15c8d6705960a8417280cb1e0b11ac6cc4ef986623aae1728ead048d28ae43087a8908f07943a8800b05761ffe395839e8eb3218c3ca475180160bc420bc72d0e521c9c20b40a380161cb4394872705ee028c20bc2c5044b0b24106829e8147002c17b809b8e56033c1cf400b9e06359c0518751072635dc1528cdb019e3c0c6b38751072635dc05182a519b60a8c6a280450122071c67881c31a46026c0d9800a813705cc0b78d9f07fe32fa005c0a31e06359c3a883931aee0a9466d82a31a8a011404881c719e20b2c03880e70136002c684805303b228c409d878b0eaa1dec058840f1de236446d1845d0449002e04d80a31e06359c3a883931aee0a9466d82a31a8a011404880950016103c6c8853d1b4613c40fb8572881f1c9c5e9400b8e4e002c423429781621e540d1c8630ef1002e6bb82a519b6071c67880e7086e0b2c0388727052e366422e800b1e0a368c20787ff0eb21e640d1828103de24f2207c0710e52108c14088f703e23aaa005c19f0f2a1e643a987590ef21ffc058800b083d0a5e21b8591089a368c6c38ef103ba28aa04dc751072635dc05182971b22032c6cc85911b46026c29e8d090e5a1cac6bb82e30196030c6cc8cbf081e060435a893e852f1d441c980b51aee11a420b409b813a026c7818d6700e21c9c14b8a3102761e243a98795033e14f44234a318e520cc41c84a2b8746067c20f879910761ffa3a8cd370e561d4477c8a2b073d1d467818d671de628c41a08d5705a6082402a83311a6e02a4038815702da05e40ba8cf11b3e32fc075814f09ca368c7788a670ea202c478c877e94cf1cac5334ef99e06359c7798a310682355c169820900aa0cc469b80a91e1202dc77c4f099e06359c7798a310682355c1698209066234dc054875100aa3be612381e90f5221843ce4ef7816a116c748c1e914ef02c451acefb0f391d4669b80bb018203243a84a319de60cc469b80a90e561b6c3678d0900a605841a7839f052e04ec3c3874f0f3a28ac0f480c104c232fa515c1b312ee348c77b81b701a2336a4bbc729035921f61a78ef28e43030c2f4c13b00b20a163c3822190c21d8a051c2210bd23c1c6918f031ace1ca4515872714a60a0c142887d014601c41c88f0906620d046d18d571de2091c3d587ad0ea61d543ca87fd0ef602c405b8977016a0e4c69b80bb0182032477b8cdb197e36640cf803b08d2004c04a8d91086e107a2f4c2210e4217a439587290db61b3c1c8834f04aa2944518839f05fe098c52a86071b4928c67818d670e520884515872714a60a0c43e80a300e20e4c6bb8ef91e3a366243fc869109908867818d670e520884518872714fa)) (q (ReplayFast.packedGroup 6 0x1c9c17380bf01cf2f4c6a640bf8016002478380e705ce177c4488a15017e0b4439380550bba2f4c1e285651b1e3634151846703ba34fc1358cb5018602c43bd87550f5a28c478645e186623c322efc7271e8d0b9e4488f0701ce02fc004800b0e5a1cac393863b05ce343c2ee8d21078a347c2ef83f90d72317464d85630ab230ec63d84e90b2d177e34e83f91a350b9e005889101ce0024173863b14d60f146a942e78016224431d8f07142a039c05f83810bbe177466682e7054614ec396872b0e4e31843398c5d0d6a18cc3148c5f189a170c76e853f9cf220621b3c3c51b290b9e2ee85df0bc2082431d82d10e5a1c9c14487b50e9e1f1c173867314fa31845cd82c3047214fc1b3821f191a170c361887f10313336073800b112218ec535c72d0e561c9c29e8c610ce6317450bc6350d6922467838a1501ce002c05f82d100121c9c6a38d1100aa2f4c1e288911abe359423281dd0a7a02c43bb874f0f8e0bb4339866f18c1224e022809081cf3c1c00580bf05a200243938bd3078a039c15c8d471aca34446af84670ea30f146b281dd00e601543a880b11123032c0618d6107f632ba3a8c0550ef61d543d68a3104990ae6394872705360a7c15c822b1e7d039e1e28f07001602fc168800901ce159431d87ab1a1e1d446a947ab80e201541048a6b05121eac446c8630f6d1d460058009017e039c2b2863b08ca09ec03882d10e5a1c9c36b86cf03ba14f44468c5514a6180c161826b1dfe02dc52787508acb01c41e2872717a63c1c68c8d4d1b1a07742338f210196030c6c483fb1969039e03883c50e4e2f4c78382d105420a8c15280e70d3a1a6c17185651a3235346c681dd00aa29ac2338f0e8ea7285c3d645658e4e119431d87530aca015466a888c8acb119431d875300e233342b287550f5a29ac6a783f91aa920e60fb839e8acb1c9c3bd883901621a040ee856103ae15946868d1b1886342c02280d303ee02423a9c07119b2350c6a98d95008a0154069809514d610dc22687ab1b0a1d4c1d18f3281cf0f1478382d101ce119431d867d10721d543d688911aa6015453548918e5a1cac39388930d6a18844488f5b18a9224e393889318ba3d6e5358cd58a7a343a073c2a505460a8403883c50e4e2f4c78382d119aa34646a68d3f1b1a0154535804508ce07743d587ad0ea61d543ca877b107202c433e80cb050236243938bd31e0e346416880d308d6024478581b31b1a119c0ee80b1033a031c0738d2f1dea33aa7a9c591073d33360388ccd198e33647a98a6a9eb31ddc430876e9eaf011c04a42b98e521c9c14d82b9082d3d5601d8090972f1ca43938b970ce22e42539c67114e53d4e3d681dd0eaa3d463bd80b085731ca4393829b057209ba7a0c2b9053535d623680b494d7082412440bf8012002c05f8a6b1e9a3c1c7a08d131ab23d441e28d731a9235d439386d70d9e2f4c2008d6d0c0618ec29e8c549aeb17742008d749ea332c40628d6f07f209da7a7c16502753d360048f3d8e521b6c367834f072129ae0048d49001602fc7a08d5904123cf453582db00aa1ca436d86cf07220cc404d834f048e02d478387ad1a261d543bd80b103ba11dc6b94f418e521c9c14d82b904de3cfe20082709e7b1ca4393806f00e2344c6ac87611e3b007c14f4a819e4a34aa05fc729017e0e423e6c6250c0502fe004800b017e35bc6a484171e06356410482db00aa0cc412387ad0eaa1dec668806d14d61f3405880bb1e3a34aa535c72708ca28b65e98d6c8f9b28b47838d1303ba07446b985911a5502fe6a484171e06356410482db00aa0cc412387ad0eaa1dec668806d017e11840588a2d1e0e344c0ee8d73078b11dc785400980161cb439587290e4e0f1420b8f3d00120e441a08255073e1f346688cfd1e7e07844bb81c11ae607bc0fb8ce70b2215d40ae8d6f08e635b422a863b087a24323e6c72b073e027416b80710f9a0a9417287c70f921d3c3a987b50ee229ac2c880dd19c602d44bb81c108d206cc03d800500620a2431d8cea94d71cb439586b914d61a7434d8d031b2e076412f8d1b1a8225dc0d98f4094d71c9c5398a8114f11f36395839f0e5a1c9c66281d903c2331c66c8977038216440f78cc30d72335c0ae869d12b625a433b89608013002c79e82d700e20f1420b8f030e521ffc1c88331068209545358009198a1f341518ccb04ba32847a2846108ce335c2c88cd88f9b331402982d700e21f3478e8cd68013002422d846108ce02d406e81ff0aea3652535c2d700e21cb43958cd119fa014c53585910d7235bc05f846101623d243bc8cb10ea6097413287b71a7635d415382070d320a245398a818cee2a02535ccfd05ae01c46b984671e9229ac6584f4980a600a405c8d6b82ca3cb2535c72d0e561b5c363825d04ca34ec35a85d31aea0a9c53585bf07ea35aa004c071054a02f40044f3d878a105c781800b1ab2333c79e87ff017a01b416887291e920e44198834119f600247a282a9195e097469c4f3d878a105c7818ccf1ab2002c396872b0e520e441a087ff19f63cf40f08977038235940f781f719ca16442ba815d0d723584239869d08aa357c21e890e9e971e2c09d4f4988c2119c6b085911ac93d1e5e98d189e8b014c061816501621ddc3bd874f0eaa1d8c3c58f4380b2000c09d47cd819611843e642eb85d6) (ReplayFast.packedGroup 6 0x337c68e803b01d61f7e0988511029d0d761b0835d1dba0c8c0eb8cdf0b02010c0f581b301210c36150817f1e06344413e81c3006e1f8443487d10e52343418683910682343c02a8f0d0f6220543b58b690726099c6858ca702ea03043ef8059061200ac1924b6985423c0c68880bf1a260a94663809b16b711e405a430d8db61b3c393872907220d3c12a825f04b63bbc34680be82ff06bc68a8761035e070c68a8f0719fe014c15087551ab609f41868d4b1e1a1ec440a878f02fe00dc3f387f510e6038c0768ce902ba04ec09f81e10df21cf2186cf070db61b3c395834d07321b1c36d86d70e5a1c9c12d82631a7a0ca42e98a9104462d6a0e1c1af0662070c7838ef3061a33fa513cd7908ca360a3aac7270e52289a186c3311de60a8439587270e520cdc1cd83991a96096c792829b1a7a334c1538d5a83870cc40d78729072234520d7c2a10e4e1ca40d7830d03861c9c15087291e0e1d54513c29d003e1d823aac33519f50c360d7838105421b6c367872b0e4e1ca41868f07069a0e6c0d881ad053603b40f78cfb0eaa339201bc037070206bc1b7830b06120c3478386c70db61b3c3938729069a2a44195838781da06c2186c2a10e4e1ca40e1c29b1a2106be1c0827d035e070c18683870f0a0a8436386db0d9e1cac3938a2714ce099c12d8269194e0d2c687871f1a4201447868b6907361ec41ad8717102a23ac68e878f030606246668cf294cf1cac1cc4a278e560e6436386db0d9e1cac393825b04d20d2c38f8d2115222da417f823d144e18345ad478585421b1c36d86d70d9e1cac39687271a1a0a8c1538d13198e0ca43c2834b04aa098c38f8d210ba61e0c5798afb0c122c123c1c2a10e561e0a3c2c72b0e4e2a443c1c39b06463bd466f430d87021c9c5b5830d1a1a0a8c68986c70db61b5c367872d0e4e0d2c194826306db2c1c2e9822319190c361c086db0d9e1cac1a5825b0731070e0d783830386079e1c0872b0732096c1998d0e83871b1c36d86d70e5a1c9c6868bd1160e088c64685d30c5a0d5c64e41af87021b6c39381af0706070c5e88b070e561c9c394839b035a07bc1aa896483871c9c36386db0d9e1cac3948399073609a438f81b1035a327407681ef065625941ad8b06835f0e0478386db0d9e1cac3938729069a2d141cd81ad03ee15045a8417f8db61b3c393834d16d500de36386db0e4e0dac1b6830d06160c2413e8037160e0cac1948f3f1a2a05fc3ef8ca682ff0a8439582671a260a9466381099dea0e7a01bc27b05421e1401b8f77194e05fc0848cc7054e0a9468682671a2505fe53382a102fe0e4c68982a5198e06bc7aa417f94ce1b1c36d872702fe07241958f55199226220bfc6c70db61b3c39587270e520e441cf826104ce0d3c194817f11a506be36386db0e4e3bd419581ef11a5042601d80cd012a10dc7aa80710d8e1b6c3938729021233cc1c880b50682116c2458d0f1a36015478687b1102a1dfc40481af1a160e4c77a81f7017e0cac574847b15ba156468f41af819202c40f384828213057466f8ef502c2342a01bc2a11a2a32cc7838cff1ef2334c0668f55035e070c6748d2d02b23c1c67f80cd1eaa070c69681d3035e33a4029813b0f0e1e34430883b0f061ebc0848f0d006e352c12e8d3c9ef30a9c1528d3d04ce35a23c2c7291ef234547838cff1efa34b40d88f2501da334c67480b902b61e127becf0719fe03040af87859ef6014402c87630eca218443187a90f0a3c346a5810919a60a9c1528d3d04b635a2084c729035e33a408481b3035906be39481ae9ef71ca4014802b19a633a40d7c0ed038a06ba7bcc27b1eee1f7e0288f790726342c060817506ba1f7c3ee881510761dac3d780591e1a00b4687825b1a193de61508d13054a0a8c6638d0d008a1b1c36d872b0e4e0e7c04d8ef50122337c19581ef02de234a7bbc6c70db61c9c3948f3f1e0e06b42b2832b1eee01d40e7839303de339c67e815d11a53dde7838f3f0d8e1b6c36787270e523dc417f839106560d3c12a8b030d1a2bec7bac67300153dc63958f7119a1159678386db0d9e1cac393872905be02fc1c8834f04aa0e7c3468f251dde097c2b24ef5819e3bd27b9c15f02b633847928cc29ee33c941cf486790d2219c76e4f6f9a2218ec68c4a6781aa299a745ce8b194d3db623f84191b113dae395872d0e4e164423d86bd0d213da67ae82df017e1cac396872708f21a5434885ed04ee0fec35e4f6785960b346a34f65800a01727b1c0dd1ec311bc05a4f5f88f615d27aec2df017e1c9c394839104aa3d6e23c869481cf118c0734f4d819a3d5279fc0ed0ec133266648f3f198606d46634f3f837a06dc66f4cc999c2342c0dc8cc89e6734bc0e98d009123224467981d119e93c8669481d103a634447838cfa999b04ec07480e519bd068e05881a30f6d1ed643087b48acb33342b28cce9e3f1c9c5e98d5e9b1f1ca4393829b05423c826c2c0b10ea63c326aac8550f5934e667d8ce5195e33560ad813a999b0aa41528d3899971e7c64dc8550ecd0ae602a82b89877057c0f44b678e4e11940734a6b80a602c47988142946321a43f0474f85121ed43a78f1e9123074c0ec8d0a90ff1edc79c82e88eab057447545df8366067a2b2c2a319950b9e3938b6b16ce19cc5b040bf817e3d3215cc02b00b102fe00482b90012))) (q (q (ReplayFast.packedGroup 6 0x365422e806f0e4e1ca414d8d8f05e235ca7d0c2d31b09127e24f80b49f3f034c1644f9d8d2a3e6e2ed8f0e9a7f34fc7a1c0b1005a3d0a7ccc0131f11322e39b8c8a8f031e040584f979a1211946804f959f2a0b5416b80151b053e560548d5b002a2e6a7c9cf1f08ca359a7c6cb9b1f193e463938d7f17a614f46bc4f8f9e3e14f46b24f8d9ab60b5c6c141b59a5206d4672405b82b6016a7c5c0371ede348a7c4c63b08493e1e39b853d13c92e6e16a8b9a9f0b161c5174f839936201a00ac7271919004e16a8365002600540d2841d05153e0639b80e90a7a067c2a685689e97057c07488551e95216e0af885a9eff057c4444f7d8eee02c23b3c76710aa1f2c1764f7780a2017a7baccc9059e356a7a3c72708c63d1a77ec0b11dfa0bb27b9c36516f93dc67b882db05ba352a7b8cd5705b2360a7aecbd31b193d560588f438eee21843b1805c9e5718ec5c04f0f9e1e092277dc2df07393bce0b280109de33ab4176484f90ca213c3614eef82ca2222747c7271a770bfc3484cf780a233da699c3650711349664d87ca9a433cac02f4cf7805a016266fc15f01820b340084cdd9ace1e0c6a24ccd80a2016a664c2d5059635a2646c5ff0d29322e31d8d8c990f0144017805a81cf1c9c0734b9b85ba359a2f4c587090d00460288b91102a1ec41238011000a17a25c8c0510ed61e3c7a14b8f88ce3bc23a9c75304992dae058838b0efa1fbe41d87ee953b34a43c18d24946b02c451a81ec94fb35a419c8cfc94f329e46914783841a1e0a53dc4e5029d29e61b28d6694e31c9c39482b7053529a63bc80b0945f02c42438e8f0eed28966ac83651ad11e0e3938729056a0a720f4cccb03d11a2e3c1868a917f1b5c367872702e5224e02880b900f6016c3b9cc9b0ee52226074813a910f01c4143417182e2059c66e48738e5a1c9c394829f058d21c67838f3f03191f8e43287e290b7014406081d303d204ec79a879e82d71ca40d6876101da073c03a8f071ee633740b58cf48fff13542b98d1e8fcf034415d88928fc30e4c68947df8fbe234c560810313111f7e3ef8101020a27223efc91f020e229a3c2cefb00b51e0e3c18cf502ee32923c1c16702c632a2345cd051a66057c65c45658d5a1a421b6c85d10b50d763bf80b0861b34547838cfe85570e4c20b427d87020e6a0f5ccf31e7e33720f3c811102e21c20e1c72b073500de0bf8a6702fe00dc0e18f691a25070e36d86cf0e561cb439387291e0e3bcc79f8761035a007c1a7839f053e3c940f78f5d058a22fc67e815d19cd05fe01b86db0d9e1c9c0bf81c303ce3c1c779834f05e20bfc12a8a790d1a3dd453841e7806e05fc3948391006e070c0bf86c70d9e1cac39382f105fe3c0c53c8d1103ce098c12a871f1a4229c43058a7a83cf1c9c68782d30f56176c339868d0145070e39382f114f905fe178817e835f09541a5417f835e34540bf86c70db61b5c367872d0e4e29f41c18a2505fe29e41a5825b04c6095469085d314e2181c53441af9e0e05fc36d86cf0e561c9c394834d05e20e6c53e8a25070606c40d68cff01da07bc674815d117d05fe393872905e228ba0b9c603013711e434840378db61b3c3938729006e2e6c04d817f02e63c1c779834f05fe09545cc8b910d1a3dd20b9c17f05423c0c04d87290e4e00dc44488871a2205cc68782d304120a2c1c887b9066221543d68f0c82e71b1c36d86d70e5a1c9c394825b04c6343419485d302e62a720bfc09b006e05fc68a87270e520a8436386db053634440d781e71a1a0ca41538a9d0f06331a0d7c72705421ca414d8d110db61b3c588878504b60d2a0bfc7270e521b6c3678f07069a2c44363872b073606c40d680ed03de0cac47d8355153905ce1118b8e813700dc04d8a6682df07dc1ce416d85da1a5c345409b85423c0c0b68d111a260a8c1528d0d198e011405f87270e52026c048872b073e07bc0b788fa82db0a8478187270e521cac7838f3f0aca06b467e8ce7073e05740f788fa806f0a8436386db0d9e1c9c01b87e110d21ef43e8817f1e0605b47838ef31e7e15941a7832b04aa05cc05f8f711ab21a341538eef04be34ea0b9c729035a06cc779825505423c0c2b28f3f1e0e1b1c36b872d0e4e0e4c12d826304c20bfc17e81cf0ba61a3403a800b02e63ddc0d78223190e19cc64541af861233dc15583251a4a32ac02981d300e209f40ae80c11ded05ce3938b07191a088c159416d82fe070c36386db0d9e1c9c0d78b6b061a055c0b983931a1607ac0ba816d02f20d3c6538cdf1a3a099c01e80eb06521f7a0b9c2a11e06344439580bf1a260a8c1528d0d198e011404d839f02df02543968ef5016a337c23a846f02de05cc2288ca7080e3472186c727035e0a840bf8f031a22259418683931a260a8c15281f903de34344498cc6861b1c9c0d7896518c2150c2a38c151d9e281a0f5c6c70db61b5c39687270ffe096c1318d0d06520db20d7c2a102fe3c0c688827d142a070c0d780370fce1fd443986c70db60c3410f82a3054e0ca46898cc707260344685835d19e6224402981eb102a1ec47868d0f04c2329c7938f2e83d70e4c6858cf302c2014c44880d10f1e1e8c6668141008602440d981eb16d31be42ae873c86bb3c0c688872907220d0468780551e1a1ec43d4881510c21e8c3ed835d02ae05d40b68179194e) (ReplayFast.packedGroup 6 0x358c20f83f1087235725bdc1db033601bc02887270e521a4434a86970bb63f847f58d531a8e0b541b280b1170e1ddc1f3886116f6200c2ae84869fd7076c03782d91fcf0144058877710c21d8c02e80051e1d3f86393872905360bee17d80b49e87066c03780510e4e116c7a18d7f03ba2f4c23c8d791ee2360c05887770ef22184431876f0ffa3e240038fe11ab63f9631d843b08453f86393872914e20a6c66982a1087a01fa7c4cf89083e356c21e8a7119a53d0e22d806f00a2076c23c8f711e8602c27d5cd8d1aca107c538843d19b1361e3bc88630f6e1e540ed806f1e2a33740098d869e871c9c5e9877910c61ff423e819b0e561cb46958d871e861cdc63083e518b619bc6328f738c6a1aca7a1c1db08b6066c0378f429b0f1de443187fd0f2a076c22d80b3033601bc78a8cdd083e0d9421b8439087a06846c38cdb03663dae02380929e873d0c6c68f891ac935f639b856c9a571ddc43087631f852e5e23e872b0b3a066c3948da31a6e33742c38f72944f1b6c367834b02a506d636d86cf036a0d2c0aa41b583b601bc3938729003e038c075829f034a067c1b281b483373eac0cd8a27016e030406180c51fba34ac1c98d751a61289e7d5872b0e4e2e5c7f28fe1144e002434a85ef1ed60e7a513cfe11fca02a45cb819b0e4e35a45e980151eea289c6be4fe19fc23eac5cb85750af2066c7e78faf0e563fa27f2cfe71fca3fac33680be9fd73f947d58b971f5e3f8a7f2cfe70cda066c3938fe517a6289a7f3cfe11f562e5c2ba85790336360c7f38fdf1ea71cac7a94fe78e561c9c7e784e30d221ab42cf4fe1972e066c7f080151b0611847f380091ad20b446be4fe7972e3eac2bc857508fa1cac7f383931fd3138c2cf4fe783362e5c7f080151b0611847ca8d7c9fc311f47d58b9703363f846c184611fca3f8c05f4fe59ee235f27f1c5750af21b6c367872b0e520e4c1c8859f09ca0d3a7f0cfab172e3f0423e8fdf8e561cb4393869119961a526becfab172e15e40cd806f00a20f142718cff1afa07640b38d209fbb35ec2c88d2c9fb7066439481d1112234b47ecc34107213f5e28b859e9f9f16441c98d7a972f11dc7d54b938e522e5c5c9419b9f56066c06080c3018a3f346954fb3867218ec5884d2b9a5616446b74f9399ae29c46b0419b881e066a6c5c72b0e5a1c9c23e84611e2a34be7c9869091f71c9c21a83a708621cb47d88fb30169066e0cd81db1f5601447e7845b0af215d426a857b11f60f142718d011b1603a40b3813d0f0e21843ce8fd7002a36442308d890b2207b46974fd79a020b547e48d4c91f73eac0cd8fcf06ca117420d88fa9fab1e1c2c888611a6e1a2c3ce81ec91f7116c2ba85791f9a0e042aa872b0e4e1ca4271839d03fa164447d8fd102ce364a7e9c5910739332e2f686bc80bf017c66581ec9f9f066c16a81db1f5601bc02880b10ef621543c5853b078a11dc680857901d21354271813d02ce362a6cfc4770af213540288fcf09c603a409e81671b3d3f461b38d029f3701447cd4fcf878a34227ddc1db00de3eea7cec0510e4e3e727e1c051000e01727c9c6950bde1af27a0c57b090d3c26236847b1b31066e7d58f0903351dce3b9807e9e1311cc393843500461ca414f84151e3d066e0ed8fab1f86066c784846108ca3e4c1e28d8901523e5c2c88b67067234bc66f8fcd1ad93c260cd82dd03b63eac037805101621dec42a878b1e1202a41e2847719f615e407484d509c604f40b38d629e13066c7d58f411f9e3f447d54d5180a20f1423b8cf90af203a426a84e3027a059c6a84d719e120a7253ec05114fa35c467e816702813f46395872d0e4e1ca414d829f041a0b2423b85790aea02d47cf84e3019e167a7e7cfab1f9b1cac23b85790aea02d427180df01b6167a7a0c2dd00de076c6a383c508ee3d0467d4d4588da15e20cdcfab1f860e0436d86cf0e4e1ca46b38d910152355c6a2845d08360f146cc83531a12164407483391a6e2c440cd885a9a8b359c05483811ee2076c037805101621ddc43087631a893d062bc80e9067213545354d4580a21c9c394805d005200b466d8f411a8933763bd88550f5a1ddc43087631ace02a46ab83811ee20144393872919ba081467b829f048e055c00f8331067205346844fc388f6005423d857903b63f0c7e383c509c63f146a38d6319f63f2e0b38fc9867200427e3c2cf05b235227e2c72b0e5a1c9c34886950bda3e7c35e4fc388f63f062bc85750e561c9c34886ad1f7f138c2cf8fbd81b602d27ddc0e9067229aa7bfcd351efe341a5ccc6771731361603780510e520e4c1c88d35066207446c24fb980de0144393872901523c0c6a9829f07220a8416d82030662091c3d887a9102a21843bf87c701620b940e88d73072634d2444c1751112340a7dbc49901693ed60ba81ec9f67034422c4fb188d23ebe06f80b49b07002c6c14fa58182030c7d28d2e971b362439587290b3a34bc2c38b8c9a7f0144393872901520a7c6a6820d05b634fa7d5c72717a63eaa7d6c4750e4e3e8e7d186909f5714e429d8d8c9d5b0bb47568f0c9e870144393872901520a7c6a9820d05b23d0c6a14fa9818602e46684fa781621ddc430880309093e961c98d6c9f471c9c24f84309f3f1cb4393872905360a7c05a820d1f3d3e866ca806f08ba3e8c7d08d649f47)) (q (ReplayFast.packedGroup 6 0x35cc39b8d630ad129f62bc84f109aa138c53e456983b601bc02882dd01621dfc40a883d0efa20ec409877910c61ff43bb88610ec6066c39b85690cfe11fc6ae4d85802602a46a482dd03b6066c03780510e4e1ca423b829f1ae6080c39b8f0f1ac731843378c649aa311f469fc01308f23f7a697c47919b9349e0ed81d903423c2c67f4cdd8e561cb43938d2e970f35e431d8c5c91f7066c03780511f551ab63938729144a35dc5c08b870ce22e0a33dc72718ca317433b8c568027004c054867b08b61ab400a88fb1b0611947d7888891f72e3c66e488991f63622356c45b08c2117400a8f148cf7004c33d86ad03b63f6c1c98fcf03411ab633d8013015201bc02887290d5a0e4c1c883310682349c00a800b1a7e0b5c058877b10aa1e2c7d788889a4f01bc0288a9d16fe0b5c058877b10aa1e2c235888980a2222469846ad8cf6004c054819b0b1a00546a88d270d5a34fa6a8cfaf1af51ab669586ac9a7f3ebc6b0458d88ee11e454e8b7f0b1a2e5c695c72906ca1cdc5c34b7f88f23c1254ec46b1ac11ab605a80df1b311a2e23d846f1b2919ee009867b0d16076c7de8fda8d1719ec23e801301521cac3948b7f07260e4419883410d16005400586ad0af23fa42ba46ad80de01446b286ad05ae3cda345cb7f00261ca41c8834106620e4c1c0867b01521c9c3458a9c96ff19ec0098b7f002a349c7e68d7e9a4f02a466ec19b1f9a2e5a645c4d500a213c42718cfb1ac603a40b3813c972f1c9c3948d651b462f4c1b28f2b1b192dfe03780510cf6004c7ca80b10ef2218c3fe80a903361c9c6458b9716fd322e33d801500252e5e33d8fbd0efa20ec4098555002602a40cd8729172e1cdc5c3856906ca161c694467b802602a403780510e5219ec1c0839307223f6c198834108f2002c34585df05ae02c43bd88550f1611dc356c0511efd1a2e03780510d5a0b5c05887770ef6218442a879d0f163bbc34546ad80a21ab46948cfb1e961e7a345c68b19e919ee33d8477034119ee00980a908f23e340cd806f00a21c9c058877910c61ff433d8b7f9ab6360c5e98fe51af119ee00980a908f23e34037805101621df441d88130ef2218c3ca80b308fa066c395872d0e4e1ca46c383670bbe0d945c08b870ce219dc5c18b7f0be61aca2efc4771ac90d9e054806f0e521cdc6be8b870ad213541b2857b0b0e160c78f8f811a52358c67d8183029e080407185de8343076c0ee8d7e80271b6c367872900260e441a781a1044f19ec1b383c5044d0d9e0058b8f08ca0d9c7d883c51b1919ee22d847d1fc634aa0d0c67b19160684645867b00260e4c66e81d11f5e34c266ec0130cf63a3c69f800a991719ec009839303361cac393847d1fc616746458d271aa6161c6248c4306061a4462286710015322e1c98b6707021c9c6458a9d9a76360a33dc013072619ec54e81d116ce11b46984a9d8cf6004c23c800b00de2a742358d4e953b1ca41c88331153929de0288cdc8cf7004c1c9867b1f9a2d9a33dc47d002611e400586cf0db61ca41c8834f0726066c03780510e561c9c69f8d27078a05d42ce8d530b0e312462181ed0cf629da69fc72907220cc40378a9d80a20b6c05887770ef6218442a87630f5a2a7466ec17500b200141234c8b85b601bc02880b10ef621543d68a9d08fa0e4c395859d191636147dc8d64953b1ca41c88331072601441238f0d040a2a72645c06f00a20b6c058877710c2200c0cd87270b0e312462186710bd12dee178829a8ea71d4c0584b6783ba074469a47a585a63c32356cd290d17161c7da401396f6004c6bd80df0d1602d22b2c7270ac91a2e5bd80130b1b11ac6bd401396f6066c36d86cf0e4e076c009845b0b1a15e42ba8fc10af62f4c1e284e306a63e5c3458b6706722d2c33c8b448d17015c6cc8fd51b3d16363938227171e368c2328f5c844f116c393869117a61ab46ca84631b11004e0ed806f00a2004c23b8fc11ee202c43bd88550f1635440098b7b08ee076c03780511f823dc4058877710c21e742ba857b0af213542aa80571f763f442c8858d078a33d434581ec80272dec113801303433ebc6a7401383b601bc5bd82270f4a3dc40cd87270e522f4c00981a106ca2e046458b8683431c9c5e981db00de33740d08d3f1e3d33767d78d94834302d40cc80df01a2036c7c98d31039606dc7c3401383b601bc02880b10ef2218c3fe87b70f2a066c6cc8cdd1e2a037c1b282090026107c0d08287086e01e40d982a1012e336a3d2c7270d221ab47f08d4f1ac20b641048f9c844f076c5bd819b00de0144393872908f23dc4058877710c21dbc3b187a508d636546cc8737170e0d946b08f930f060a7c14d80291a82006c00f8203054233dc113807b02ae0c8408081b3025633b27c4c0130342154c20f4f4390c61ff25bdcb7b08fa1cac7a185791f7e15d27a1c47716f535767e1841e96f7066c03780510e4e3d0c6958b7b1afe352c0ee8bd31af235747b88d8301621ddc3bc886110c61d8c3fe8fc31f11357639386910d2a3f842ed8d5b05a63f9a695c72708be11747ae4b7b9e862dec7b8806f03b60144058877910c61e543bb88610ec6076c0cd806f00a234ac6ae83651f570694001805c9abb1c9c5e9877d1076204c3bc88630ffa076c0cd806f19ba3eac39b85690b06357469f8fe1083e11fc6324d5d9e3e) (q (ReplayFast.packedGroup 6 0x9c017820d004a0e9468b4c6580a2055c0a683311eca091a516ca2d1a112dfe1508d5c82db11e400a847900fe1ca40b68977036203b4395872d0e4e1a5434880b516fe332a0b6cfc70026344c68c8d0f018605b42bc84f109c633cc68e81df1f9505b60098fc51a2208240398d130186039c68f8f4702d92dfe06e80d3039d2a066a68d0119d60ce40ad801091f703040618a811f51067e6648f751ab101fe009803700a21c9c39488fb00fe34541868d8303623dec01080ed19d2056c0cf807105ae18ec6bc843508b611a423986ad1afe0784796419f833e01fe3938bd311f601fc3458b7e970701446848d671aae077c19c8f1b17052e1e39481b101da038c7838013006e014403984650c76351c6728cfb02b60ce409d878d10761df405880c1017234a47928cce96ff1c9c394888905360bcc05a468b8e521a2a444c0131f1501fe00980370e4e01fc44480a916fe2a7431d8bd308d6362253eccfb10b634a2444c01300fe222407388fb0e4e1ca47b88b871e0e06c400f80e301da0a7c5e98a7d08d61ab25c3c46b1a35222600980370e4e1ca42368f0908e6346c6c481b10c76007c14f8d6080ff23ec009872908ee039c5c380a9173601fc78381b1003e0f944444b87802611dc07388fb1ee20314393872900fe3c1c0d8801f01c603b414f8bd314fb116c009803700a229f403880b10ef621543c58b830c7635346808a2519d52e0e0288d0919e228946ab4a7d88b6014402b83671a8e33ec039833901623cc469c407f818a116c009803700a21c9c3948d2317a63dbc68c878314e20a6c0398d0d198e0a84058802d087a3d6403f4a7983be34246808a2d8c7633ea512c33919a923ee23c8e8e91131b6c367834d04b11d4616c8d468d1725dc0d880ed0d151ab600980c1017203146988cd71e4a346a02dc02b00b51a2e05a80d101b6073a2b2c46f0ac9067e00987270e5234540cf8d5a86cf004c39387291a32357c0cfcf1d0361039e0ef81e31a0e3c1c68f4013802602dc06180c501ce067c6b78f61017d067e0738013018a030405b8393149e34c20cdc0b7149d039e00980b7016a066c00980c301720314073846b0e4e1ca46b78d7b1b323e4c1b28d2b1702365431d8d8908e62222073c0e708de159453340e78026031405c80c30182066c36386db0d9e1cac3948d6f1af634c47c9836501ce096c1318d4106521c7c6cb8a99170a0c8c1ad871719da23dc0c48d9281cf35ec36d86cf0e52353c1a58333161d004e00986ad017e1ab41b3845b033e004c393872907221a5434883310d2e1a2c69f8fad04aa02bc7a987510f52039c6a947a980a23ab23a8cd6d08c635ca345c45b0d161d4447d8fad1abe118c7a98d648eff1cac7e98da28ea3116c7e2468b9ade3e7c6ac436780261ab405f86ad033e004c393872907221a2c3bf846f0d2a09543938013033e0d9c3a882cb0d161dfc23786910d2e01bc0288f531aa6077477e477f9a5e353a345c3670ea20b2c356872907220cc40cf806f00a21c9c78687b10f522054430877f0f8e02c417681dd0d2e1a2c34847518d5a0d9c0cf88fb08de00541b38013033e1ab447d846f1f3e1c9c34a85db1f5a357c3948391066201bc0cc80511a8e3d4c7b387530ea2338a47dc72907220cc402887271ac202a4781829f1a9e0a8410182cd1d551ff614e82a105d505b602880b10eee21843e387271f3605b2356c01314cd0d9e0098367017e0d9c0cf80131ade01bc02887270e5211bc7cf83910d2a356419885db002a35247a982d31ae607743a94367833e004c6b7819b00de01446b481db0d5a35dc16e80b10ef21dec43188550f2a1edc3fe878b06ce23ec0548f991ab123ee2358d691aee076c0cd872b0e5a352453e8d730e6e23ec1fc86b491f71c9c63086d70d9e319433783f90c06316a356c013033e35bc2378015033e004c6b7846f1ad2076c0cd806f00a23f1c058877910c61e543db87fd06ce3f146ac8a251f11067e009872b0e5a11f40cf86ad0d7a18d4356c46108ba3c5422d87270d2115a61b28339161d0d9e3938a2c833f004c6a880bf08fa004c395872d1aa21ae40cd806f00a21ca42b48367033e02a47c68b8703b602c43bd88550f1623ec34e86ad17062e5c1b28c8b0af123ee6a8819f01523e340378051033611f4009872b0e5a1ae42b48b8703b602c43bc88630f2a1ddc4308763033223ea0cfc3671a4e35447b8806f00a202c43bb88610f8e15a40cf869d05d9067e6a88f7100de0144058877710c21d8c2b48f1500ba01bc02880b10ef2218c3fe87950336009c00380030052107c0cf8d6319b610dc0d982a101310d9e2b4847d00261cac3968d510d72066c53c80a91f1a2e1c0ed8366970f1c9c6c18d5b0d3a2f4c5c3436780de0144058877d1076204c3bc88630f2a1ddc4308763015202cc6a8819b033211dc5cb836711f529e623b81a10e4e066c6a8847d00261cac39686b90ad22f4c7b8806f00a21ca453c8d831af21a7462e82eb0c760a8414d8d5a94f311dc393872914f20a6c1508d6380de35760288efe94f301bc02880b10ef2218c3ca877710c21d8c23e80130e561cb46a886b9033606645cb86ad11f729e447d46ad8d3a1cdc632456988fa004c395872d1aa21ae40cd806f00a21c9c6b48d770d5a076c5e982dd015235b40588d490ef621543c58d8514fa) (ReplayFast.packedGroup 6 0x21543ab87bb0f2e005c143819d004e01dc15081b30122336a113c33519f1067e00487270e5232b46528fb3197d056e0738f8b0db61b3c00983531ab6351c67d8d6706723f346b28f8f0e6e2d2a073c00901ce01fc65340e780261c9c07384790d2a056c0c0c3e70af1056e0b886db0d9e0d4c0048729195a32946598e8b0ad1004e00981811f16056c0cf41eb8b0e310a0cfc171033d06d6250859e82b70604009819f02b6004c0c083c508d606d46bc8d8d1b220d9439b8b8c836b1cac2ce81b51afe14ec5cb41b58e4e14f42c681b51a5a360c2c3863b188506d639483651a562df42c38d36833f00243938729196632d465f83650c762e041e28e8a8303070c06d8b5a82d7002465480c9196d004e009816b001232bc0b8c0d7016905ae0048caf02b706041f18a268027039c0048caf01ae344450a80b51a52357c6b384651a8e015402d80130162032454e40139ace177c3be883b10261de4431879508ca356c39b853d002615b2073c009195e01fe06b8b5a80b7016c16a82d31a95016e3a88d5a805722fc346401389aa06d2004c72900b600ac073839106620d040048013072622440ad84730d15004e00480e700fe016a004c05b1ed2039c02d8013001205ac4bb87290e560e441cf81f3016a11ec1a0802b19fa07846b9401382d6016c073872907220d0419880a907261a2c009815b08f6002a0b5c05b01ce1ca41c88341015200ac4488ce311120e4c3b840e78e4e2f4c0cf80e6802700ac00980371e4218ec799415b8e5206c4071897703663c1c015815b10b6078469a415b99ea075c68340e781ce00ac04e80ab00b6004c02887270e52343c689815b1e060a7c150839104063be20adc01300560274055805b0e4e1ca44448d1107220cc43d486970135039e015805b00261b6c367872907260e441a78f071a16075c1e28d1e80ff039c004402b881e016c00980370e5201fc054839106620d0401586ad1f4a089c4bb81b111f606cc07183930aca29f431d800a8057016c03f872907220d04054872b02e207ac4bb8f3f036605ac1cf8f2505063da40528013006e339c6ac8cd10056056c13f8892850733f41658cfa82d71ca40f581b101c625dc0d9805b1e7e0e441988013006e015c39583930d1605ac4388a7d039e0b5c141827f001623dc459856508f6023c17c859d11e623f47b688f883d7004c39388891a220b2c68984791a7505c603f872900a21cac2f089770362038c0b8839f03e602d422d81eb016201c4039836683d7016c3948391066201443bb877b10c221543b1878b1e9e016c39483910682004c0288f1903d505c639481b101c625dc0d9805b1e7e0e441a08331015201441c9868b02d629f4059845b00e23bdc0588ce1005605c22f0c05b00fe1ca41c88341066202a40098d191112285467981650bc2344c3aa8f448bc3016c39483910662004c02883930aca342c68d845d01621ddc3bd886110aa1e743c581ed028215ec2c387fe80ff016c36d86cf00fe089c15ccf0710f9089e06180c100b6004c3f08d0a80ff016c36d86cf0e5201fc1c882271e0e0d3a113c05b014a004c68c8d0f059a0b4c16d8d131a22348c1c9878314e23c0c2b28d0b1a1a331c1508d1b02ea00b467b843d0ee501fe03f819f9e0e3cf402d407f80fe004c6898d191a1e067c231845d1a3e3d4c68d419f80263464039805b00a21ca40588d8f0ef6344442a87ad0bc20e4203fc05b0026014436d86cf0e520e4c1c88331069e3c1c68c8d0f1a1601cc03f8227016101fe3bb877b10c221543b187ad14ed016e393805b00fe2f4c6bc407f8026016c1868d150e5206c40768ce902b601fc47d8f7b006e01cc15c8d4b0152356c0cf863b1b061d543b281e103a635fc696877188f6164466e476580a23cb23aac45b00290ae6039801300b60c3468a8729036203b4674815b12ee06cc03f88fb1ef60ae43b288630ee21d540f081d31afe34b47ee8f2519a610f403e475580fe016c6b48013061a345439481b101da33a40ad88fb05721d8c43087870eee0b3403980e300a202c409e845b08c613542bc8d7e80b71c9c5e9805a82db1a7424240e78e4e11d47d18cdc80b7004c01b816d01ce02a44448f0714f205b407380a911121ca40d880ed00fe23ec7838b9b00a21cac02d8d0119d6357c015815b00e205c4058845b1b162e3c6c48fd31b1905c6028878480b705b407380a911121ca40d880ed00fe23ec7838b9b00a21cac039805b0162118c232845d1b463f4c6cc405b802600dc0548a2d00a21ddc430876302e218ec02d8ce482e31ddc430876300a2016c67840e782da01fc009872b0e5a1ca47b887c71e0e25dc0d880ed0eaa077c0ea80e719fa34246808cf508ee15e42ba85911e4a138c0f886b91a0611546628d050d3a10f40b8890e8eab01fc0b68f710f8e1ca40d880ed11f63c1c540816d1ee201fc3e38b830eaa118c232845d0efe36623aac75500e61ca40d880ed01c623ec783805101621dec42a878b144a01cc5bf4a2580a233f46738a251a912e0e39481b101da038c7838b8717051f1e0098d231112344c68c8d0f00e611943e387fd83be039c1e28cf28f8f030c009803700a21c9c39480b10eee1dec43088550ec61f1c3d68c6519e60ce43a982470cde080c3fe4c6581861c9c3948c65003e35c2632c01300a2319467b80591a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0474947b9872a1cd23c5c78b0f71067e02181c7033d0d460a7870d06950d261a486d506a10d8638b83608f7f326c02e405f80a2017a3a7c2cb0e9d1eee02a8f0e8ea701543a947b783a63cba036c06d1e911ec606284828bd3117c2f447ad859e0bb23d5c4671af900560e980148f53074c66f47a78dca3a5202ec05100b9091e02a8246851301c414441a580de069203dc06d00f51086039842084970154125424f80aa093a124c0550491093602a824c827b014c09e413f80a604fa0a0c053028104ee029813a883f01cc20f442380e6108a03ec06d00f902060368080851701c4145442580e610923d2c85d10a11e8642e88248f3b2174407479590ba20723c9c8650f7d1e3642a882a8f1721543d3478790c23df23c2c861106d1e0e43087fa8eff1fd43ec477d8fea1f123bdc81710211de642488348eef212441347739092207a356c8690d591dc6434882e8ecb21a441147578fe620fa3aac7f310591d463f9880a8e4b1fcc3fc4723902a20f238fc83b10251c7641d87dc8d8f20ec3d046c390a61b0a356c84d0d850166060805100b11a2e1b281db05aa0e2233dc0550f4919560748053108d194e3818ee88ca31d04761464f8dca3a6a326c0491d19187637287248ba71b9c2e9432d8dd60cb22f0c7270c9d0de639483788bbf1b9438e44cd8dd213322ecc7270ca5174637385d08baf1b9c2ec45d58dce17522c6c6e70bad134e37484d2899f1ba426744cb8dd2132a268c6e909a115b639386508ad31c9c32a45658e4e1932195c6eb06550cbe375832e883b1b9438f441b8dca1c8a1bfc72906fd0dee394837a86ef1ca41bb4017882a005a207c7030c390f163758ea48013002465f438b801232ea194c00919710c360048cb485cf002465842b9801232f20f4c6650e6901660f4805880bf162c02f42878b6e0092113c8490f85067e06780930122067c10041eb818e0b920e1c74b0731068679c87b6833f1d2c740417f80de076c1b282d904120ce40bf41998cd211420bfc28b0f6e218c113416b902a1fc20a1c0c31de5028e19b801080b71eb442a87ec802f004c36d86cf0572004c3948017072100de2ae8a46802f005c02d80130d9e1b6c1a7814301460f1401b86d70d9e1c9c17f826704da00ac301800b02d614f4630867b0ce631520b5cd531aca33646a18da105a60a9c2ee87aa8287035c05a82f10076025424581a081471b3c36d834f078a004c1c987290e561cb40518d0b1a3e34447c58cc70aca115468d859d0b0e10f45b8828105e228ca051c0130726016c06b80b5028634a431d8479014505663f988008287004c02d86cf06621b5c0a182ff04da00ac301800b0cf619c4207414387262d9c29e8d530286336402a856501763e8202dc01700260e4c198805b1f9a004c00483931d16056c0048cbb19521cac3938cb70b3a07aa02dc009194e32a40e8805a8163125c22840a990c21e4a02dc009195a32bc169863b016232fa009c72b00260e6200ac0e502b204ea009c0130332016c0bf826100b602a40048cb5195e005431d8cbe82870a1c6b24077803e06c202dc0131e0e066400486c70db61b3c394835303863c944bb81b10382007c1c5805b00ee0c346598d4b19a633a46ad82671ef20cac69e8873066e067a03bc6c70e563c1c0cc80371e4a1ca40d8801f07161b3c4bb81c1065209b438f86d704ce1cb42e9807701c60bfc01588bf02d60fec0a1419f864628320a1c72d08aa050a0b5c07702d63404675815d05cd050e0a1819e87171c9c394829e865300243968cad196a32946518caf067218ec0f7815d197e238c2b2841908aa2372173c1df0dae1b3c301813b0f1a1e2c41d88550f5e1fb41c582e71aae3c346b342e78ce20b9a015c727005505ae029805519f102c6039805500121c9c3948565196e05ac22e80b10ef621543d68329049e080c104829f195d0ca639385db1eb5004e5338329002600241308ca686530ca40098a6700120984659432994ce004c19482610152002465f8fcd08350ca600980090652098465a43298026070c20e826106ca15a436d86c704b60ca40048cab01b61ca417880b51dea11ec6518e8b06462a622b4c0090aca32dc06d872d0e52328422a843d16de3a74745441d802602a40048261195d068e0d1828a802b11e400a42e78e4e1ca4173838317322e4a173cb630cee0b9a20dc009195e3a2c6958cba881f19bc62d436796862d1c3038b40850f18ec6d142258e5a1c9c394822505350a0e3be80b08027004c53342278fd634ca0d0c03b019a1cb404a83f508a1067e395872d0d66366466d8da5087a2f2a0cec5310b3d050e0a182e70cee19bc5b6415b81be293a0a1c72716862d8420c8b1e81cf037c6ba40138026005e394872716f5004e00980170ffa345200bc1db03b206841e28cfe8027016c50a86db0d9e004c1a980e71f16056c00b8d791a96360c67f863b066e03a41048055001232cc3938b451f2211dc2bc84d502861e3441d87af049e17742008d80802f1b6c367835300b61c9c3948365002e35346808d9100aa08240748339162a2c4439b86771b1a093c23b85790f62135440a878f0285005e36d86cf06a6016c1b2819f01ae005c03bc333044d005e1b287270e5222145878b11083614f4516863b083a03a46ab8da308ee08242bc84d51f76050c3c6878b1076) (ReplayFast.packedGroup 6 0x1a8a74ac5ab0cb2174a748c2df04ed3a3e1888378903b054c40e81969d1b034c04b4e8b88ea1924347424f8412093a740c049026538662a18e189c470ee46764e198aa2153c4d846fd8dfa1bcc37c8c969c2f383c2a1854f1209383e48b8547113938161be82b51d611d76275875c9c0703ec0d8484d819a21326d1c6e30f8a36862da8024946f1bbc51b873892d723c446c835712d5367e3a486b8883f0e8c21c841e9b330df41c84d9784260a626cac4730ae9364e32d85b7085615926c8c20b04b132e62d18cbb0ce632e2517c69f145d363e02380909b1b13fc281850517f9362e2e886dd09a136262d485d08bc719cc2f14d8784121eea6c2c16303a607b26c1c5a90ba5360616c8fc89aff1d246a94b7189622dc26bec6ef0e7135ee334808f08b135e611185c89aef199c39a4d73827238626b8c6370c3935be3838d3290c307544304d6d859a1eea051c165014535a636e86e10439359e10282db04911efe3df88069acb02cc34a4d6383aa3a426b0c53d0349357e02981e106b91aee1da86e282fb05f40a7424f85a6093a35bc6b70e621aea6aec3d9009216326adce7d0b2d35660ff8d58870f072c1c381ce9ab312742ce48b1916201e444c4d5791d218244734d538e521cd26a8c6f10e31353e258870d0dc51fe63fc84129a9b14a47764d4b8b4a1702005c7270d1a002a6a4c6ef0e31351e0e581c900860252693c5a91a4d350e2d288190ee218f26a0c66f0b4e18f269fc669011e0b1269ec3c107a2009269dc047013134e61cc82df0d4534de3ca88449a6b1c0c699c745083934c611a82c09a5f1d142968ec4905f20bc02e4d2d80d609e2695c80d09b534a60fe839a9a4f18642e84a7d94fa0ab2691c6310839347e20484ca9a3b04e470481751b5d346e3a2863708392e362978ec48a3314645c64d1983fa0e7a68bc4950b3d345673c873a9a270bfc35e4d118a561332687c7730fad34362878a809a1716942e14d098cda1694140863e8fcb1de43f24d0783de0e6a682c7a510d9340e178839e8a431c142908ec68433086410d86e29a031b8c10d837c894f037c2534cff823a0cba2b5c5830ad533f606882b7012933ee1ba81a899f31bdc39d4cf5856a33ce106829490cf219c42b4cf187be0092676c5a50b8d10f621e84391b9933ae3518ce98ebe217a0b3cdd302ce36f2673c0dd019e37422fdc63b0bf53396024813099c717fc12c4ce18cb61782072c0e501d236fa66fc0f90361336e026802499b316cc38586e299af02cc348488785ee19a404382c483430b2c17281a1110d0a26165820705460a2266ac0f302a9334e0e98f37028133461ba8294999f18fc1c0827b06ed0af615e8ccb81a20252664c38f062e0dda663c08f039d039e073839e998b14cc30e4cbf83fa322a073c0e70b3d32f619a8e0e9977168c2e14cb98bca1d9440c4cb7846a2f4265ac119065532ce1df8024996304841954caf8e82107209ac0ed035104be09a8019025d32b6338873a99570f2c2e84ca9879a1742653c6dd0ba1329624a8ec099471d1439a4ca18cae1cd2645c59f0b36039c1cf4c6589961b4c7624b9b8b821e544194b998e821cd25cbc65f0d792e4e0698094971f1b442e94b8d8e0a3b125c3c1fd0e96167a5c1c52309992e0631385d096ff0c441954b7b8b5608e42e94b7187a613425b3c5ab0d292d86386834c96871d2417f86b4963f0f342694b15847a0cba587c74b0b2d06d63a381b4953b01ac0cb4a818962133253ec7710f7929e63a386610fe70bfc3f94a778a46132a538c3d30b19299e3868149069928ce3a58a2d8dd61cd2320c6710c81289e3a38734944b16ac2b24a158e9607dc1cd4a0d80d6104a4bbc74911fb0bfc1cf48fb846a0f1247bc7490e6923ce1db85c0917f049426848b38b5e16b401248938d8a1cd2448c1ff01692226093832c910b0f34265487f88fa21f6291859690e70be41cf487185221782434c5ab0ba52196374873490c70db4419476f85e20e62321c5a50c850e361ba839083eb01cc2328786837b0d941c640bb886210d41d3845880f702ec0ec807a817702ec70181e11c4502ee0ef81db03c6381203dc1dd03b6385a018c47709d639dc0fa8570802b00c402980bb00f60054537876e80f706f403d4861859e0e2242ec02f10ab030c02e48538b621592428c35d02d60e22426c03b012521263348456908f02cc34985b10d2120fe19a813a907b14c42cc483b83aa01623f8c14d02aa13940cb45fb8546081c3f842878b720a1a2fac5f50bf61b8a41bc5bb0dc520d61e48450875f0ec41d786e2834701c416a8365034520be1108248836f07440db482d861e2f42415c47707d91e2e3b68751090d1ac632d85d88d5f16ac2e840b98d621abc39a4029817200a46664229840e0a243c58228904f04b409a80ef17a1209634986910b621762411c51109623bb240fc685016920760758154836f00a40db8058902f11ec3494815868a0cf43714813859a177434d867c90230cdc32a480f857e1cd2405c111045a0092400c75b05d91ffe1d283ec8ffb176c1f647fb8422090a3fcc46b07d91fd625086bc8fe7125c35e47f1859621fc14447ed8cb61cd23f5c01f01ea0cac12147e18796199475b85d08fbb326c7bb474f80e20a8c3a747d981ba08023e3c28519991d3e103874e8f8b0eac1d486e28f87)) (q (ReplayFast.packedGroup 6 0xa648055063886211d42348f1e891f418c247872920d319845cc5063891e10c4234847520b13f6e5f58545174532be33b90051e2233e2362c631195d123e362865f091d3d2e7a582989f2b197c7ed84328d8b1d2422490630cc23e547b288f70d8a417e5f8854117f91b1633087491eca23dc2248d7f0d8a407c1ab901b964e1504594500d9476150451e4f658cc23d927cad0630cc21d24224841515722b145638abd0b4a3e5447b8abb0ab2415c82f900d157d3e562248ab90cc21d2417c8feb20363e52831c449086210cc234847500463c7c14c906317e2419e2a28ba8a0c711a4664906306ae419658b8545164d418e3a48ab9207a25fc7898f949e3f198c78f5061a0c215042a389c2a0c32f9c2a689c0a0bf18f47888d7c9e1f40143048f0ea0af401478890509ebb15447ae444988921cc43309057086211a47898e18a0bb150c2a78aa6a0b70d6446750598c6240e282bc4490cc2411a224c5510892415c7b885430e8e3c4c4ef50578892400a822c54113bd3d2e2d78f4aa007150c2a48c428893400c2244f5d8a8615244ec48f79ee23c4c7ae444991ee11247b8904520ad3dc62348f70a0af415c7b681f71eb9415e82b8e18a08b11243a38551082a4164822849b0b2e13e478f866d08ea02ec047854313b6278c2d2863d10660db46a4860505ea1fd282cc4490aa2150c2a789e5177a126c82bc1f71ed9414633b86f70e711126224904920a241562a18549188d41462a19050a0a70d5c51050518a9235fc362901f209f0d5c59f504d86ae287a825c38f1fff09547ff500d8cda4032224c5510e920be47f584310a86152422489d8a093150c2a48ad6a08f150c2a7854917613f462a185491891123e7ed84350866123c23a8fd09ee3126c2184f5d8e92126c7b88d7f1eda3d7436683931d7e0ddc0d5801f05314116218847508d23c7a821c10311b13dc621a801d1ee2356404850418aa62e8281fcaa30aa625fa81ec553154540ee2a789b6a0730bfc35b5037862e33241c787071b2e0d2a81ac5331ae140ce2a78a84a063157439c502f8a9e2ab2816c54f1569406e3a3901aa0570d5c5945029871e409e3a482ff073140962a68abaa0471c2c1a750218a9227ba20ec7070839407e664838f20214076386814909ed406e6ac80b4a0330bfc6cf50178936167280ac303073d348e3838d22a027126c2cb50119b2e3b0a807c27b1991403624b861f0d65402e6648f06a01307f42cd4fd18e923f4235dc3b30d75401e27e8507185140162d386770c79400e37287411aa5400618b838f06f13ffe3858ec29ffb189c2e94ffb9ff63ff44d7854b13853ff62a68553173d3fee2a785490aa226ca7fcc04501253fde4e6855317513fd668783249fe718246a84ff184720b0a7f7c279109a0b227f6c5a90c2a174a7f5c46908ea1ae27f4c35713213f961c783989fc719dc67c8fe187020e62749c6311d253f7e1d68471085d3f7623a86949fb70ed41d38b809fab1bbc37b8c88985b13f46164fd3876603ec0124fd18c4e1aca7e7c54112713f3673984cb099a0e9c7e5c11300493f265818b05160e3e9c57d4fc79a82218c7d54c23984624fc5a3855d1a392a5e46c8359152d3f1621a846908b13b1e012812b1d8d3f0e2ae8c1e9f830f5445f4fbf81da04aa7ddc3c91dda1344295812a9e5f07dc7974fb9804200740984fb592820d545a44fb38dca1d0c39a449f896e0092224c49f08913d9e7cf8aec893f11d421a83a7093e35ea47bc7290dce23da224c08f05f23c7c7ae84491ecd3ec61ab8b448437086c10685d29f5b0d5c5984fab8c1635427d4c3cb1a4d3e9e339860b14b53e9607981aa9f4718343514fa181960b3c77f4f9f8a822b826c4c2390bad185e30b8d889f3b0bc411c82c89f37185c69a4f998dee19cc39c4f97831608027cac54115753e467c88c109f2718ac2e84f918ce630227c7c6710cee31d27c6c6710cee302a7c5c5590aba2f5a7c4c107020a22b27c3c6710cee2bf27c0c025063e3dfe25c86e29efb03ac1a74f7b8cee28da7bcc67714b53dd60658fa697331b945cc4f71893602ea7b7c5631a393db63a3859c9ecb0be47ae8435074e3d947b3c49f08b13d9617c8f5d010e02d27aec48f08ea367a40ec81d03293d6617b82c899471b946514f538e920e62607c66f181d3d3e338860d146d3d2e106858c9e93352438c86f315a93d1e23e84589e7b04dc26d4f39892a14bc2cb4f378ce2296a799c77910de1cea798c49901c13cbe24a859c9e5716a4792c6190ba53c863398cf89e3f0be46cf4f1d86ae2d3278dcc7d1e330d5c5a84cd380a6334a77ec5011df93c5630586411e1f218c6a84f0d83ca0e5a785c2f105913c261ab89989e0f0d5c5974f0586ae267a781c36d0e31245628089149dfb19cc2ae8a369df31bd454b480b8476202a0d1c1db0345017e062805e8fd703ac3f5483b82ea20ea65cc60719713bde37b85e2833f1cb40cf4ef388da15da2b5c45f0ad506f616a81bc82870b340a14d6183ba35826a7c6e91a9d20fe0ef883e8feb1d1c3fa45e9819217a23d6c0c70f591eae0f187aa883f117420f48738e9221ca777c60719751e9e3a187a6944b196451245198e861462774c04504853b1e1d384d09d8b088c1584ec3862e0d2a756c2df073d31963988c649d5714442654ea589961b4c2ef4e9b9086) (q (ReplayFast.packedGroup 6 0x14e61e685388c2f25047668c248b03169c33b8ccf19f114e685588e305621ca46bf85391f96429433885810aba1be439c886f0ebe40e465187310c56185c35285890a52194c3468e6a8c2f0b7c69986d30daa1b441cf84d10baa07047584581a072433c2a58bac8a732f4c6bf86650fee115c23e808b0c2e3174338858117323d2c7128b490ba21bec29c458197a635fc33287f708fa115c045861718ba19c42ae8bd30cca115c730808b219215f42c08fb50e363bd471290591c5d3ed63328c251e963b347da4f9386aa250262ec08b0cca318c5ccce251f25185e62e8c5f219e185c7128c2118aa17442ae86f9173142ae2a082b0a0af14a46b848e38562238c2a0854b06b63c7c4824fcb8a962ee27cdc35b12793c7e08d8f158a56134a6f0c6ef0ce6182c75a4baf8e1609542d4861b0c05238e5e982b11afe19943fb845708fa022c2a08baf1bc219c478a88411cf235f41ab835b0aba3d2c4718ecd166d3c5635086051c4a17426f0c6651e960d5c5a34baf8cca3d2c7d84b998c0a14de3398eb485630f341588c4917a62ebc6428bbd0e522e646418c7f0cca432422b86170e361a3463c81c50cde14da5ccc65f17312ebe5d78bbc835f1c2c0d74baf8cca3d2c85e42b1a19a2ebc1e682b1188e40dc59f8de109a614b42214de18236110e1aa893685632f4c6bf8a4d188a19c41588bb1209e31143389001199209ec6cb8ec30da61c2c26584d10d1a310427c81c51e2a10fe221843f1bc13b0e1c78ec2856319943fb845708fa01d40458e2514e2174410f86050d42210c3c982b104f6332431690b89c4b1b742d785ad1f9613425d7c3cd219a3c7c6bf8bd31c4a415c33885452072433c5d785630df212bc39c886d206e2c6c18387a50b4e3e6c5e050578a8a2f12712c7f70cca115c730847d2192415c3388537038a2dc438d8e250df230c2730cfa90d19389633284d116e21b7484c85d10a73181475a45378a6e398429c8e248a6f14dc29d8e2aa0af32048678617185e1a347c78c750ac6415c29d8e2b038a1c6e26984d10e36329a78fc3cd17a642ac1ab835b0a8a42fc78f89068c8319c442c8857106239e432085371af942ae332845701160d5c1ad8f4b11ca046c26886dd215639ca866cc43219a31f43a290c9212d433e2588513099543361e6835706b62d4478f8948a19719cc30586a09aff1b9c32f8d7e8c2b0f3430a4fa98cca3ea2864c6e70cca354a863c357169543161ad88e2a18715742808a36a1830d544a650bf967e151458d50bd86ae2d5a85dc35b11c942e68278c469e973d2c66447078e0e428618b90a0a16f19c437c873aa0230e3c664870d202134d63118d34a16b42c4859c5490a822fb2858d00317f131ae385901e94bf31ec52f8c6b18fe088c306835716a20e3c6648d971d861c2c63990af8b463bbc40c87651ded42b61c7839aa15708bc53850a9a14a425c62150a786aa24f284bc5451785416638d85d09e3f33241c7811b1b2e13443698ec29e3318bc2e84ec789f2133a224c1c1035510c62248ec7086223f4234cae90867150456e4431a12e10c423a84691e3e425c218847508d223f421990a520b231f2219d09711fa10cc011829919923c64852c54b0a822eda822c54d2089428e5a883551291427e2a6854b136d41f65e1855313d53f0e394907c9ee315647e14e938a9615045d948fd889223f43a085291d2523f622488fd1d8f3dc484284330046008400e83b31d8d40e681c85450a822f1a81ccc470a962eea47ed097086211d42348f1f11f91b06360832491fb425c47e8449214610cc218847508d20ecc1d384d1082a42941c09039213d42963a48ebf03820e6a851c8fd1f9942868088376a13f427c2a08c85195e31da84fcc59195e319a84ec70b0b6a1b8a84dcc510a8231ba068c04301a2024284cc5630ab230c27e6cf95188e151c4f74f958a8215344f14f0f9552151456b48fda12e10cc1d383b3003a0084011843108ea11a447e8449082a3e5478f8ec7053233248408fcd09a213e408d9099152e3c3c84a90398c3e40e284cd05b1519425e8428448a00b424c657909497371694802860917354256573854115b5424e571854115dd424604583d508b10df614c837ca11f2b642a08ae4a10342044c1854715ad42062a0854d130123f62249085086210cc2348023004200741d988fd1d8f1d247898f6d03fa3b1a47ed0850866008c218846908ea3c7c14c8cc9074e0ecc47e84d102364202846c35721170d6c473508186ae0d6c471854111c92ef684085410a962ef2844c357210f2d342a08b4091fb42142198023074e0ecc00e80210e923b1c26884cb031223f2842c6e9210719846bf508197921514624507f9d061c6283ec3171a9d41ee2b18c28a0f3154c55945c78faa1e5419290710b8d2c8e1aa8b2293370d5c4cd507786ae0d6c44c50758b5e08bc2e946158cbe16a430a85d0a0e71c243715071876e03fc268506fa0de26ec2a589eea0df154c2a68bc6a0db41b42a5854d136941b65df906b8aa6279a831d0631792154c4f850638a9615344de500b866620cc3d085e49ecb3d94554855313053d962a5854d12f923de55585531309123e02484d088931124247900b0cc22fb47b2874911ee15045fc4f659eca402e224848f086211d4234900b20b2304a805c48f0892418c56084330046) (ReplayFast.packedGroup 6 0x2b5c59f8443208d1b9661187450dca0ac418890f7065607046a9839f05fe19aa611d0370b4a0714394906918f234147688ccf1846284a667c1c5206e31e46828ed10a86333c59c8acb17b21cfc1aa8928999f071481b872920d231e42d28d051da21be42578563199e088c7a5873910d621b440d86511a162d4c3038d35169d3d2e69a8706999f071481b8c791a0a1ca48348ed10ac6150c2b98a8b15d62aec338873f199e233409c8d350d1a387a768cad7149a307459f82230df20c1c3e88be708871cfc22147d18b4a12ac35688190fa233b42628324984729245108c2314c134165ab8aef1ae61cfc1aa894e98f31ca48348573206e1d140e283111da243dc6678bd10656087c09381c1073e0e6c16f8267070235cc63c854317b22ca47b7891898f3293463c8d05188935ce7e88bfe9a47007c7a54d058ce21694435886f10361e4c418875f19da0acc31e910f0d49308e37c84af0ac6308a63ccc1d188a42dc6244bed8116073a383cf8f18f2320a0e2cec9056240dc0e28d05211e444c39f8541210e0d5449c41c5a06e07142a0870721662d1439f90a68e0f0ac40e28bed0a8240dc6b9873f1a4640dc39f87290e0e41a4755835512091c1e2ae8541206e447450f8b4704461c1c435881b1a6a0d9c685511d8e7e150488e822306aa22e288ec55d0b4a150488e886d0e0e414469a8c56a23b0c1c32885c78952171a6b9c1c517da15042a48729208e40347c590690446436c383886b103634d47778bea9a472cdc1aa892697db071481b8d1d0e7e15045a583551285194618387010f49140e2a48c14838b0ac43948d23038a15cc56a850320d24162281c6e50e8a44446a990370cd615048868ccf0a05071681b87450dca0ac41888ed121ee333c5e8832b038a070410f81270ae60e7c1cd8d5305be099c1c085410ca22fb2691cd23212534be2a48ac69a470c4419581271a3b15042a48bf298470c1c6114d05a06e1d1415883111da243dc6678bd1065607042b9839f04ce15046298b411272307c7b88d1c999f33540a8801f063e0df2611cd0521d91cfe69786d32239140e5648a89119614a42818d728e0f43b438346518ca225dc33546518e5241a461185a50ce2348c39f8ccf10d61a9440d883108fa1942691c6710b4a157459b86fb0e763edc435881b10621946676863d076e1054229451d8e0a147432847418e82348a610c21f17a11c1e8918c21166e19c438383810e7d448e37c8b690e720e0433887071689443e03a83b7082a443a890c5492035447e2a4900c806f156401b511d823614b4266511b8ab215744934f339e6644662d2863ea22f18dc1384a738cee29ca680c7291a020df288ac77d1041436e2a490daa22715242a08be8a22315242a08ab8a21f11f4229510d87923c7a885c4750d7610d27dbc48b1f6d44261d783eca20f13dc23b8574a20b010c0985103966244061ac89209497105452550ff862232d25f6c54917d943f611e85d4a1f712dc37150f9882a0edc22850f786223ac41e250f58aba3e62879d0e3008e0732878c3d10ba92f265ff854f179143be2a78bc498f319bc63c4ccf908621044188e790e721cfc35f8cce97530f2c2284aa38a92152c55143d787ae15245d450ed8ce21bec39c4ba98a962ea21ebcbfd0a9e2f1a158c3d70562411a875d0cb19d23eaa5c0c65f170143a62d485d4a1cf18bc2e950e583de25da7f6c65f1fd9437e32f85d6a08f411c86f50e3839207340678094a1bf437c2a585411739437e5cf854517cd32ae11f85d687af19941eb90df0c5e32aa1ebc665003a022c1eb8ea4a1c32ffc28689249df31c646a48ef8a1bf16bc2d68fb4a1bb311c2568bfca1b715045f750d99e8e0dda86bc1ef039233540c850d599aa0652869c38f029e0d22158c3cd0561434657085011591433e54490c986b2232a802ca8b06b223327e4c4f909a6046c85d8aed15a6140c46b4d4d8b4e19bc31f42b185621c6e1888539824e0caa158cfc9056213e426586dd0c5614e439885d085633f2415886050a5214e4329c4cb0e62329a158c2b11f92433c38d8f0f15aa194c294862b1cd12b566a68ae30aae2b526a6c55d0ab22b2238dc66521921c6c8028d4ca15742ac46a50cd87020e5a863c8d106b22a3a855c35915253f261588fc92156049c7e950bba17623342828acaa177143428088c8a1571344370832b05623f247e9d0591e1d3f2685586651f9218bc2e885d70dbe16b47e950058cca1b7437084b314e23f4e75881c51d493f2633282b109a6134427c86dd0dc212cc25a8fa914e217447588ea50816022c22884151fa608cc1068377070240147e450b98ce228da855c65f0c4e1744852c6dd0b5e16b42688113024a009282cc54b0a822a9a7e5cf4706f13f164a0850318493ed67a380251e97069c1be4f47863a0c7c01249058a9615044824eab8a96150458c4ea59f8a115a750c23f0ba9398603a8f469c5f1bcc37a8b3891d70d5c1ad88ea9c4b0d545aa4d7f8ce235f262ec3572175194e2b98653219d0ac61e682b08ca70f641e3857309623a8428984cd022600943738729063a16bc37142b185622e642b945398a5218ac75242b18a720ac41e6865317792e662588eaa8ca7194c5e9866508ae150404586651732319a329c3cd0ca62ef25d6c35b1185238e1ad896a8ca719942a08f4b218d)))) (q (q (ReplayFast.packedGroup 6 0xdc18b8047148e20d45328a5c966f088c7fa8cec94cb0d5c4118eaa94bb297441ac03706220c5c0238a47106a3b342a090ce906b20d401b4a5f8e924052528c35706b6237a523c047006e0c5c5288a5f14ca15045238a590a0231aa532c54122420d5c62d8501166d297e5288a5d806e011c18b8ec894a300dc1888317008e07142a08ad521a22b8c5448f4f14a120d61889110896f15045084047838a00dc188831718f21b847cf831f063a150481c8b491f8200941e184d102363e4a01bc4b7006e011c5a88c43038a31f41588a5f210a425a023c04720222d440238ecd178e00dc62e84b6808f2f1c2d2803716a212dc5eb8cc904f6365c76186ed0e16011c5248a4d14ca29742b1867721461ce2023cb51178e12dc01b8bd71992365c6918ec30e161b4c2b9827b071e20d4869811b03de13440e78397008e33f241ac2230b4a0c8484287070c7e20cc3ca8d0b06b6183441a4bd7a0a6088c1ab8bd70c1a2d4c84290be97af38bc38d8c5d09f2046c86b4bc7806e07145a884b7178e3b344a690111c492f1e25b8037038a2d445e38bd716a92f1e01b81c516a2311c25b8a63044633246cb8c850a8a3b0c84c8bc70e16421463b8c810c0e32ec29f905097af40e41aa8bd6906b20d4886894a984f16cc6d040b18cc20f240584bd7a21a25325a8c4b7006e0ac463c8bd714be1d241ad835712922d440f790ac97af309c63c84b7006e2f5c62a8fd10a8640448274c55a09a07bc4bb8e7518aa307627e8c1c98ab18342d28a3d17b22f9c11185630b8614fc6bf4bd797ae0d5c8088b56984f31e425b8037184e1bbc62a8f0f1fa131563778c551e1f0d6c2a18a4d126e088c0f78f9b0e3531563778a3d17b22f9c11185630e363d3c2a2860517f61fcc5cf4c27806e35ca5ebcbff173713f461944b7806e12dc5cd853915d12e6e25b86e918aa309c01b8d23038a1ca48418ad7214e13e478784b11502132c09283b717ae2b9c4118b9b08322aa2787cfc907923c3a853c4b7006e420c6138c551a4616068538ecd0b01429e56b8acb0ac63d3c57590851e1d420e29c84b7984e00dc25b8ae920e632d45a88359129112de01b84b71fe7412455d4581919a0d648538a8a896f309c62a80371a461ca47f98cb5209a2f4410f84b71a16206473c87710b02420c28590ed8a8624da25bd04d0dd61824841850b096e251a841c6eb17ee12de25b910ea09b110c5ec850512313fce6138c550dde00dc8398cb517a20cac10f8eb10e360704306897716a60d644a54f9b8c1a25dc6224f7b8a0a253a768c60d0dea30826d1c3c309a13156613803715de32d44a7907306b22d5a613c037038a309c57644db83ce136a613c53918f100de2a0803697af1c246d14a53916a0d6450e45c786b223522acc137069100de2e3803714a63b34258855909f2143426583c9120915662ac8a53006e3b342e38f9b006e40442ac803714a63b342e38bd70dde316c50f835911712f5e52c8b4b0dea316a2acc0372022156401b8a531d9a232c2e383591511294e01b90110b8e15647684a5195be0d644bb81ef119500de2e38559038a2f5c8418c27006e13e4280911d02360d5c2668b370da6407a01bcc6b071e33246cb8ec30e1600dc5298c550446168c3048ff31d06170a01bc6ef209a1c6c11180371ef62942826c6090c1a409c62b4c6b9f621bbc8268c5b84460d5c38d860d168e42147554c278b8e316c2808c2698b707142ac85c717ae420c52c8c61184e088c379871b06ae18245a58c6b18b5420e8688add15c62b547a78adf210a41625ebc5c70ab2347488890ed1992365c761870b21662f5c3779125006e420c528512584461c6c30491238a922faa876cfb1209a1bbc5eb82230e361814306904721b61fce33087490fe5420e33b8609146d34ae16f827097af14042838bd691fb14042838a38906b125c33088fd1069185e69588568b8f150463c81c50ab2171c570861720222d2230bc4d506aa185a2e3cc79038a156452b8c5f184a16948918ae1044615742e38b49199209ec6cb8ec30e16316433b90a320a1171e37c85a50dd20c1c2e390ed2072420c6315123838a319a2e3c86b10da171c42745598a7215242ac493d927a0d645a251218de61bd459b511d8a021434493510f845a08ec012510386b224fa2accc79196a41cc2ac90f7923e0d64597455998f2347487b85590a1a440a2acd073196a245c46f855917a2087c758832b1a16070440c89771cf243b449051038dde308287bd073196a18345e88eb1065607044bb9102a16f3ac40e0832aa163250c1ac8b4a9843308438d4a9d8a3e2a7276fc70d1dbd31e663c90b0a0e70c4465a8d23214d12de25b85b320e542c60e2905ea14f33241c78d9721421c3486950a39e2218fa834c549180d40de2a18a4ca0570d5c5754fd1a02240aa7c7d05517f93dbe15191189e9728741ab8a0e9da34444764c3572241345630689209a0b032c34e82d105d530762a18c1c999f150c59f4c79838a415239fc301094a1ada38dc7191d06342a221c50b09fa24a20e2c2b1038a110c81b8b4d18f22fd439f89450e360d545724c79888607141588c238a8630fa372cd151081110e0e284430dca2ba481b900317f21cfc85146e588860714188832b024e42c2221cec9038a40dc61186e5088615145548b1b208e1cfc1aa89068887) (ReplayFast.packedGroup 6 0x1b8a764c1f7039d3ae60f9839e846316bc11885d28437086c14f4ce5839e072c0768ce4988f012c0984c25a13230946234ad3804a069c7e546fd8e1a43ea120c6fd15a508ce1208232973f14345cf4ead85020ab2173cf6905cd308632f8ffc80ef01dc14a4bc998422f2274fc20d05393a4e079814c9c5f072c79f81ce874f0e9c0124da1827a00343c34d7381ee127c0aa4d238dc20caa635c14f069d24f637e893c86a30d441a44233846630e46354d1d8e1630dc3714d178ee218fa68ac3a5187133b668e8d7299d70d3c652c0f70dc531e654f8281160931ae088832a98bf1c347bf4c558222009261cc313062a009261bc319186d063e0a2818e986f0c6c0124c258aba30925a2cf8b168930862a4854b17552fce38684b906361b8a5c6ce73004a044c2664b6d811e11525a8c14906912d2e465856311912d165ec856317cd2bf688d89370ac624a22abc9430aae24d2077c0ef01e21b8a570c31b0695068e10481a295a71bc461c4a7d8cba1c9c7434a39a16e2f42256c037017213e43a58ca4827304e427e850b125d113e28289208177115405d84271d45112e22584fd0a1622da225ca390a0a22d209ccbdf0a0a247a05cc729006e04e4374874b0e6a112c3358523006e1d2c0fb87290b3e02e41cf444b806e148c39480370dd21d2c39a81f70b3e112c22784cb039612c42564a5d8dde1bd45b64a5799aa072252ac6090c1a2bf2256c731171a12b2529c9410a8a244249ec6f7186d20160f8859e895b12b40e0859a8ef7169431e44ad89a6112c2cb413994a612b409c880514ba150c3bd4805895a04e418888050a8632d449e4805862232d487b44ad806e0ac401b8805062e0c4409c8a550959201640282b1006d2016402813914a612b401b8a558e9607dc2a18a7d06ae2b7c52b8ae2895b3d2c2568a5494a700dc3a581f7215912b62568b31150e294c59a44ad8dea0d5c5618ac70c1a12b477c4a5595722fbc5f98a5384461834377871a900b00dc0fb8977006e1ca43a58a2d03ee04e43358a53100a150c52a8a5714b120165299073006e1d2c0fb88050a8629f65a38b4b14af183479b864107023bea402ca530a861bd48398cb514ae183438c871b2162190442c86711009295e65a910294a741cc65a8a5320e62b4c52b8b310c1a2cd43778d49095b1904256871a94af32d401b874b03ee1bd452b88571cf229f2569cbef1da22c9a53eca7d18320e6c1c08b510e7929f63068c2094af1bd438c83591a291f462a1854f16311dee7d88adc8e03150c57146cda21e2f42320c67119d63522256c2a30c8104e601b8139056307dc4bb4139827212b436680370e520ac4361c66b1d0d0ac601b8b450561194628b8d1685630c5c1888305006e1b0c1588a7d18d631542a18a57184a088c3e842b186222f8c6098c1b17e20ac42b186508d871d2c0fb8ac5160a2b4c54a85a509561c04361877b092a067478988d70aaa3ae2256c0370daa12b209cc13918be2b8424e4c5f827200dc5a2c4950e9607dc7eb4ae18a3200da09cc139093a00dc3948fb30cd618c43d34139806e2d140fb8139093619847b6857908e6114422a803709361d2c33081f71eda167c04284051d3d04e609c8c1314fb150c62f413998d629f415881390a862f8a09cc5630272150c328c6f90b4a305c56286710e7221ac43688310ca244648078b328273158c65a90730a86305c4918b330ce204e463c4a7d806e1d2c0fb8bf114ae309463186f90ce233b457082230fa20c1c5a48cc9071e09ec1ce911905be29f2688c06b0a62104a676cbf1184a12ac01b874b196a41cc4a08b4902722d4463cc6f909b61ce2635cc1b0a86319a62dd1150565315637c86fb16752d165a28036978f3ab4351480590623dba381cf431009188e3818622971b15e4246859e96a3155479746238e8614bc31185de968b07dc3a1852f1a2d2ba60598578895b1d0c5c6449d893a150c833449d97e2153c5dd419d892a0672158c4ad095e2f8a0e2c49d008f123405a4037806e0ac402381c518de2d445e380370562011c0e28c6f15d22b945a28ecd183f0d6c4a24b45856200dc0e2804718de2ba45728bc71a460d5c5a68cc91b2e2d125ebc35715c92f1e01b80470562308c5fa4b57928a14146144b5186220c5c78e8ae495d300dc02382b1038a31bc8398cb5169a14e61ac8944808f00dc15880470a823132023c539062e0c440238037056242248474539806e0ac42a085391682404401b8ae90562150429c8b411992365c7499085189e011c60f8ec318a614043858f711896182c85c4539808e00dc158853906ae423a5a2cec30da6299486945398a722ba241ac50110692ba601b82b12225291e523908b1519291e1ab905a906b143449545818a022f6a219c35512a9011e1588037038a426a01bc1c5006e0c4418b804708663c6c5744433886600dc370858109f2133409284cb063a0efc7da45818b0220d42198047006e0c5c829822306ae2d5c85f86ef210a1c6c3068b528b0320d42198047006e0c4418f858115dd20d60e28047006e0c4457686e108660c5c5aa831f063a40e47e080250786134408d90c0886731e40238037062e10cc1ab8ccf165110ce023803706223fca023c037106a10cc0238317148d10ce41a8037062210ca532c11b1a2129767838ac0948f0d5c2a08b44906b)) (q (ReplayFast.packedGroup 6 0x27bc43dcd351ade27a44cb885199720ccc80445fd93da19b47d188431082206c73c8eef1afa27a41f38b608b8b171480789ef0cda1bac34b860d10a202d466b80690d261c9c2d8862504ee09542fe899706b222840fc839707020e4452d831109f21b8c6b9819490a3213c1c083971d5240744d483831ffa265a427c9ef0c1a1bbc33690090e7627a443586891036342c4f5484b84aa0d2235ac359132d130e032884b098617164f684bf8c6a1ad21b6c86b10da206c3e9884f06da171419284a9097e1c641db80ff1d8e270a35ac2ff0e921af435a87cd88de3b62261c9a90612087c42889ef06ae0d6c4cb88a116a2331466c89e7045e08fc26183811a4e09544f487cd13a6299c36f831b1e951f3630587cd10f628da693c9ef06b622841ab89970692051401285ad1e95130e377873b10d61f4c693832514b6130c07f84f90f9a270c54089d299b32d4466286ef043e336477f83810e7621bc3af8fa300d63a4277fc21f19b2159c4f4870b0c1a2d4434b8ae106961b7c18c83e100d6009413b823705be3c5266cc24504aa32e44f44cc58cda19cc33889e913d609543858b8f8b62180a5a8cb510c4a27a25a8c21f16a221ac40d8eef0c5e279a5a8c25f1e423e641c08b5116c3274c43dc56313b1214631b885090f309a4428cd6f132e0d5466288a090971ca41708ca313dd0b861b1821f06ae0d6c4cb88a1071e332418b827b041a409c4f68fff13d219cc3058a6713a6159c4f382e10559159e30590ae85c3182c339887b10f208e411f897305c20b8c2b390cb0f9a3e9c51b81e308be21423e6c4f909fa270c1e687959ce6132a2b3c99710f621e4422884106da39e47d58f211f3213e42aa81e316c20e244e987ef0ace0a0a156c21f0d46210c40d87931dde279c11c82ad12e501965c789ef1e4a279c66c806513da183477f82df05e225cc7a98997105a260c1ad822311423c54664827b055a1f043be879510963bbc35189e90cda1f3278ac97313da26a478a88430d4619b433989e90f9b095438587cc9e2b0c24111881b0fa635e419283b701fe131478a89c29ea72e3c4f7835906ae22844c1832f02423d7277fcf2513ce2e3c4f78cd900ca27b40c3826f1dfe3e844cb4eff84de2e3c83389ef06b63d4a0c3c9ef0c1a1bbc43d8879048a061c12a89e90b4619cc65c85e50eee1e8443788451f323c8486586a303c60b3c77f822320cf20b44c1418793de265c1ac83571142260c5e8832f078a0c4c12c8391072e061c830c62504f13e861ac8f5380d62282032c74905fe01944c1882d078a1a161c8839880cb0bfc3a48b8f13de1bbc1ab835b132e2284830862113d23d4c13780651f420e041c789a9016a1a144f586771e6609ec14082c312e53e861a48e99072d3d4e17f862113d2168c3028749048a0944132908313d63d4c1c0838f06821a1405a81f910e6065414a84f90bc219b452d46859fd61a142b24cd99e4a279c5c789ef0dbe2f444c1835706b6265c4508fa120e61b7c368834b07020d3c0a286c90dae168436e860d20ce27a484e8cd9004a0184844c62504e9419e7908ef790da1e8477b4fa1971e3c944f786df17a2260c1ab89970b42279c377887b10f2091412a89e90c12419c4f68cb90ce6088c2f287770f4221bc4228f991e42432c351845f03c63e82841c6090dde19dc2f2877710de3f8a839c9ed20cf18d4830c74905fe1af435a827908de036405a4fed870209141a54f25971e27bc3778b6713da3c947f6862f20ea174c2eb85a10dbe16a42d585ad147e27a434689830c1638ec1ab8323132e3804025802501d60d3c1a682450702179467c877710dd414e1ab89829fdb1b448734b8f9fda279c3168b8f1a653fb68298fed13d9414e69a89e90b461bdc303867320a60b7c17886a312e6210c422884110361e8473c8eef0bca3c841118333130620b44cb50539a6a27a43a2904f10de3f84790504f8ce6181c2d186f70eee179412291169fdb1d1417f86331fda1af2314c74905fe18a435a4f258ce219cc4f589e90b563c92826c23d105940765bf8e8f202b03b40d54d278c1627a46938fa9079a40464d9854f13853fb630e840d04f12d9e17f87491fda18a435e86b50ba611bc5b3500f9a6a1d144f48399073e0e0480489ed0c661af47b186b4a0133c8429f8eee9ffb07bc1878cb11eb93fd60f783969dff032c22f8efe978f19c4377839b070232b4437875f178d3f5e3a4839c809b01341d34b1381ba2c4a0b6c0cb02d93d560288f549fa30cdc33d4d7581b235d2434c6590c5e21a25bdc65d0c5e2dea654c6590b5618bc6544f7f8d423dfc6a54fc98ed233327dac2d907110dae184836a9f6718e43474fb18dbe1b441a74f9b86121ab27c9c6371add3e2e331874905f21ad2299c5331da93dfe21c877a9edf0b7c1cc48718cba21c27b6c3cd1a4d32e637b8cb8833f1ccc0cf41bd83b606f20a1c3370285212604788488fe718d43f94f698e963c4a7aecf5d20c129c63328a708463199c118417d81d605f2390c0530e4132fe3a58cbe9e9f037c1cf4f4b8ba241d469e4f43862a0caa797c52709993c7629390089e371a543594ea186360c642d483e11a7a3a8461b486790ce3522787cc3718bd3c1e0a2834e96c3052480e86e116c1033606680949df716b41e385d09df31b7c368834c927b1bbc49e4ed18bfa) (q (ReplayFast.packedGroup 6 0x3b1e76386b295fb142c495455795fa155c4a7436f86120a041b7453f995a14fc68543b3876610d27b7c0ef00493d4e374834f19d6353c0a74f2587020da278cc54f12313c5611c8f0f8cce174a77fc0d504013b8e1e984ca9d973c3c0124ec788f63ef274dc47b08e6214a74cc0c30d3e1dd2533ca6719ed3a4630689f289b71be426d873c819b12ac37c8b690aba13ec26d403b807603325c9c0451725390e686850f1c43012c2654da587060c2c1b44d738ce218fa6a0c47b0d2134e633285d69a6f126c2284d2786663362692c6591e31336616c824c99af09541384cc584c2274a657c6591d0d3196077812a96c3086414a4b51854a0b2c1724a679a4a0b9250bc3811e1927be1ab88d493a70d041cb41a1840e0a8c0d0474f9b92370c3a78dc693870d5c44b477585960bb2392c7250ee921ee46688c90aba236215bc7e7056e087243cc0f3029d213e23883ad07d91d5618780490655183e2ee8d670f661d5430746298cbe18a233ac4670d01157e33a855f0e711fae07581508e8305240ca46b584ee17f617e80b489871174242443b98720094086832a877312841b6c74710f90ab6090852b099d083e0938ed68313062445d85071169062e5218a630a1223020c4c50d0a1628f20c3c7270cb6328a08ec6731976402440d8381108634e2032c065031204740c389ef041e062c4f6420f85fe18cc4bb861d04f203547cb418b93d21cc4339818b05be0bc44b9820f1366199432d89e713d6181c1568e9a841f1cc44f4818b05be19cc10789eb0cb2279c2d186070d46210c40d85c1076e0ee44e1852918c9083e21b873113d2062c17882df0ce61a5c31c866b0c5a35bc699861d132e1b5436885d5041e33e41c083831352101c1bb8e7104e9083e435886f10621d7c6a0843b0d49062e1cc83811e4221bc82789e70c5a34cc30e82790da2101c2ea4187823a27a403281890e62061c4f6818b0cb219944f589b3041e0b7c1cc83811e4232bc437875f0876432a107c60b0ce61a8c42188311a8210644ec418b823a27a4032818913ce168c0c389ed0c1619cc38887310fd6083c1b6865d0cb6206c4b989b30b82088c1dc898313860cbc4168b50830f198c32f865712e6279c4f586090cee0ab443584c2823b01940c48d3513de047417f8621204e09c412a8391132e0f14829411d9a6a27bc0328189023a196433285a90c36062c4cb835906ae22844c1832f0242404208ec065031227b469a89ef0e5a083c2d881870c4a33144cb835906ae22844c18bd1065e0c4c66b811d07c200920c3c0651a6a27bc3778731030e210473c873b07020e642e7c2fd0b970f9405a418780ca062469a89ef13da279c7d182df0c4a061c138436d8dde210c4358fa30b8a1cea107c9ef13da279c30686ef0e6227ac338820f0cd225cc156884310d63e8c170c5c519590ab640d88311a164464111828113060f144d4420f93da27ac33889ef13ce18343778731136619ac1788399070232b4435886f103620c43af8f7e831709540b9c70b02e506260c48983031634d44f7835705c2265c12a870b041e0ab44f386590c36172c0b942ad8312260c69a89ef06ae265c10789ed04aa0d6c450821f055a0b7c1348cc50bfa299a156cd3513de26a4184873107320e7c1c081f9016a213c312860d0e1609543778cc50c061cec2d0836c841f1c2c12a866305fe197c4bb862104ee00fc74c8243041e0d3a0c5c1891306087c4f482ad13da0bfc32f897713ce1fac4f786330e8218744cb83551142062c21fcd9104ed0ab64f4821f0d2e19cc156838120123c844f3886b0cce196411f86650b9e20c44f5868d1366026421f8d40855b19cc0c48983043e1cc41cc82df05e225cc35a89ef05c21fac30589a913ce0ab432c828113d51ad63988399031221e44c14189843e1cc411e89e70d6a27bc69a89e9031227b443d900904d23f820c4cd3505fe25dc32b86331a66187436a832b03123aa4100869501ba1ada35ac23512e608f44f3821f0dde1fac4f489d313da0bfc4bb90270cae18841c089eb142e1adc33686871e6602d414081f9135222841c786b4942f124c06e80b493a7087c11e89e70fd627a4398872d0d2e18344e98a17070218941cc82df04b617f453383e10ce2443c4f585b119ad274e377823d13ce087c396871b13a52d464cb812106b2228250bc23d13ce1834116823b043e1cb427c8a1710d6206c2e48d0b076e27ac32d89b307721e544e14a178dde32b44e9c9eb0b6233623f5c7310c1232ec40c8e79098627b480489d30b8b0e047b744c38e620bfc32b8fe313d5019603284c3130617145a887eb13da1d2450b47eb843e08f44f38b51201e27bc3f5856713d11fae11e89e7043e2d4480789ef0c1a1bbc2e28235047618945b08d270dbe16c42d9832b13d6443c086871b0fd622840b48e209a4f18946d28cd999ae0f848874cd78dd60c54195810d01de228438586b496c3189411a8671198a27ac4cb85b10bc20d644508ee31d0a3b2c4e1854313b12d462e2823d13ce087c16f826905fe096c4f6887b13de274c4f48a670ce233144f589970b62214c2f08359075a33d4450910f021a2dfa533c9d313d218343778e431f46210c420881b1cf2170c39d85a10666180c385899693a719cc7778d371f45171611e89e7045a08ec10f85c505be09a417f89ed0bfa) (ReplayFast.packedGroup 6 0x97c6e1478d82ca369a132c02d1b85031e233826504c2375c6e482d10d36031c4008d5e8f0b1a6c176467f85b6116c23b846b08e219fc6ea8dd11b9e03147f38561090d1d9e2ff85ef88f20fb2144c02d0bde11f41f986111b9a18e477887630f6a1e0c1448dc71d16373c223845d07461082309c6990d3a375c1318dc88c2311e43474371866a36f2065c371019609846e440cb81aa10041b88b5b07ea032c6e590cf1bae376434d82cf05be373422d847708d611c46ea8dd10d6e373c229844703c601cc44587b68c1f3d846e843719f0a0fd42008dd71b8a37642ee82db0c260ffc6e9860f04ce372438b8611105228ac3c28d270492066c6e587670c720dc2309c4011bae1a6466d460f9b8641fc30740cb84ca375c06a80b508d6374423c8dd90d3211dc6ea845b072637240658d850e2e160c24388070f1a184c12e83f520fd36161ff8dd28337032c0cd8dd0994b15e46ea47b78d3a3dd226fc1d303aa0a166de83411b95085607a8ca481af0fc46e940a381ae369c01680db1b82037c6e880b703a6057c0518dc5042a11748988dcf04b2213c19884d5199a0a148684215816e035c6d380db1b82028c6e2815f03a600b403880b31986330410a8259066233343db876305aa29bc6e5814106760d0c26a9108842f3d042bb4215816e035c6d380df1ba2036c6e080a31b8a085410b802302be02cc6618cc107da137c6e98cf70b161da43638d84a263330c660845d08be373c6ea84eb109d028e0e982d3014544be0ab815f029a36f2896c2cb0546299a894ccc31982007c07c91290dc6317c3848258a253038c00f813709aa17dc12c8331225204fc7538769225711e405a911780d202dc88b51299b7a05840b28dc11b4e3e1606a8b5a9c0729bc73f8331068236f40b2814099a7117c7c240d9816e374467380d907ee37046d38dd302ee3dda404ce7d101211846e8480985a215ec73e8dd10d3a121c404867c85d30dd47018f291d0a0a841c88477016a02dc6618cc106620cec1a183410dc636f432585f90c8e373c8848dd900e6119403484d509c60b446d381671eee334c3b58dc10eb6339c34e82e8a24f028c6e24da1900e200c79a8da09a0b0cc41a08d051b79029603780a5000236fc1c4805906c6442e0d981a89ac7037c6e880db1b8202dc0598dcd087a321c3b68751090615ec2c3874f8ae237522c8c3411b960cfc1a38221028a055c1988cc3198211d405a80b70b22374c0c18dc10d16371c324910a8d17075403882d50506358c3f781b30d160e246df83630351164605b847500ae055c27c819701b637241678a7b0ed21dac38e875b06c20bb46eb86970bde3a2c347825f0c721d3a110c14900ce08840cb81811ba23d8c6ec84670b2237520c0c45d08be373c6ea8181109d08860338da7014202bc0a4815706620fdc6e8845d08c2373c6ec83f1109e37342ed85ff190e3714110824c9f5f0b347d78dc880cf019c66dc3fb1ba1019e22f84611baa37640338e9c8f8b1f1466d4a7b9986330467b8ccd1b86009c105802f004a1f146e641859ba6061453d512588c23762867c0d501693bc6062805c9adb032c6b64d8781961a7c24343b388e60eca682c1610ca9204e0388d868f772f4c6e747678d36177416680550406003c00282091b8e0a6414f82a106ea0ba46df87cb193601746d387671baa119c0ee82ea8ecf11dc6ba80b51ba203542308d0503a237021b8c69b059a204c23084671ba237541b880051aea1d9c6d343718d3617741668ef104910bae16680550f760d74175820304121c8c1508dc70cfa334414a863906e20df2417c5dd105e433a890c0ad1ba20eb4238869b17aa10d421b8639090a204c404c7231011446e0708e9c905f0004007882e830311dc0c04fe780e611747f351179eee369a88acdbf039e3e923b3c76700b9440e34c869b1ba2056c6e444ef88c2031434e878b1eed020e04181ce89cf2f4476b80490259137e27384df0dc513ae27584ef1dd530ee0608c3a8317364413c41898312062a87dcd5711dd43de7c48924a1cf13d437150d78e1a13da869d0d321ae25bc082896ca1af04040818a0ea1a722d444a8107115d37de12d8396888f111c6fb84411ba1111e22384391b9d1efe06287bf098543460af81409f0711847c144c38872130a867c2db1fcd3e0e06284871f063332821c8a5138e04144c34f899f12410c4c750cb8dbe191c6cc50c181f206a285cc1fd072d42de03590a6a1630f2c0c94d39879634e20dac5230369329e1e68ca714ed42be1e68b989a2f148c58f41a1819606823decead0502345c3de50a784aa09da851c749172d3e763338f9ca13b101c2eb507f9b8616fc6e650458c6e10720c9c6650ba1051e08781470a2a064a810d07f1a953ad681089cc989315342a489c4934b31242a38543134931264d3855116e526a64d48b7d0a9a269a4d4c5470a8226a24f2c9e50a9a3122621c57d0b123ad24f5d04513d6151c62150998e5e146c2cf509788521142845c4290ac9420e1ab8b58a0e73a0c77750678a922332829c60912b529460838a50a09f0a1409f501d94aa2bc43058af484970814125501183ee166a807c3571579019603289f0889b11347b54fff83fa25da7fecbf70a1a24727f1c5070a16251a7f0c9cd020a26327d0c5070a16252a7cbcc050c12302a7bfc1ef032d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f46e3845b00aa03cc6df806f000e11dc23884791baa373c6ec81dd0a7a07d431d87810ec6056406c41db818a093a0dec0f31b7e06f40ee81a2837b11c40798dbf00de001c22d80a91b8a0154141879901c6007c6e781bd053e0d8c6b081a2837b373c22d806f000e01543c081591ea2326c31c80d90a7a068e23b8dd481b3116c21283a31b9a0fd41f88da721a23dda057c0af08f202bc07b80f5198633042fa80af060203cc6df80a91b8a03dc07a8021056a0dfc06c8dcf068e3a8a06cc021015e0dfc18080f31b7e076c0548dc501ea03dc15a80d90f320e04071801f034606f46e383650a7606920d1c0551986330431c84230dc6191c0d1442389e615e21bfc0af060203cc6df80a91b8a008407a80f7056a03643cc838101c6007c6618cc11baa0dfc6e78d6106ca371c0de86470dc613d42f7437f9b7e10d41a3c0550c7219240d1c1a31b8d0ad66618cc1056a37542318dcf0bde442c87342b589e217ba06cc0af060203cc6df81db0152371402a806f01ee03d40038cc319821da4141845b016a03646ea82b508ba373c27885f5109d0ad6057876901e636fc0ed806f000e02a46e2805506020a0c22d82b481b3117c06c4301816e031430740af815e0b5605b80c5051702d4127c46b1ba102be6ec80f31b7e076c0548dc500aa01bc003828b05aa0a0c38f80af09aa03cc6df81db09e213a46ea8dd30e6e1eac2b5853d1ba2373c7db8bd4815f03cc6df806f000e076c0548dc500aa0b543c0815906ba1c8c78b83011baa02bc2ee8dd7109e0fe46e783f31ba214f420f8dcc815f1cdc1c080a91b8a03d40798007003e19d431c81bd1b8e093c19880ae8603008441542d581ea03cc23384651baa373c757884e851737640548dc500aa03cc2ed828b0da21c243858153015e0b5422d846708c237546e88e7d0aed0b5631c85db1bb236fc0ed838100de001c0108019003e0d7414187230d8e1a0439b8dd505aa11cc74d85690cba3f2c14a42d582ae076c05a85770af607ec0f68dc0815f03cc6df83810152371407a8007003e06f46e38333015d0a2e2ed8dd901e636fc0ed83810152371402a80f701ea001c00f8cc319821b8c2d881bd1b8e08241b282d5051618ec6e7881305af008422d8461085e3edc6e842d580de001c4468a6908ca1eea0dec379053d02be0ed838100aa01bc13d8365049e0dfc58887af1aaa1fbc7a88679037902a60798dbf01520d046e581db01ea03dc6618cc1068e1b8c0a5833100de001c01085f90bde213c1f68dd91b9e116c23584771ba23754062853d0e6e223c5b540a981ee03d400f8cc31982096404fc5f90c021b8a003c0a9000e330c660809f1b9e09940578dd884cb008400f8ce30bfe191418d8300815f027c6e78471016a0b4417e8dc8813f001c055809f01c602bc198831b05aa372c1a082651b7a108c6ec82d705a2371c6e48cf51b8609846d381650d1f00b42fbc7c70275108e6de80210bfe17bc25c912901f90b5618d80a9000e00846618cc105ba0b546ec8dc70bfe191c180cc5f0bdd09961b180af0662001c05580e3068236f41328da7019637040b0813b0f121d646af847908ee37646ea82d71ac2371c1ba8dbe84cb02bc00383411b7a0cc405580e302ca04ec753876904ca374423582b581b202d2132c0ab015e001c1a08dbd0662038c0b2813b1d4e1da45bf841504ca44ac6ec42658152006400f866d05ae28946e382911eea090c13240af882a02a400380210032007c6618cc104b2338c2d888530be618046ec8a250ad2196c32e8dd705a20a546e48f472206056c12d82610dc637446e18da71ce600b43df83db1b9902a600380e3015e376416e82d705a2372c6e38dc91e52365c1ba8363056a36fc6e182f304c202d46d3815b005a3744778876308ee11c405482fb9baa35846e740af88f202ba16cc3010d1d0b4e2fb8ed0815f3234003c01f1b8a0b6c16682d31bb237246e3911b000e0a6417d8690800f37141698dc705b2372c8998375004200647a3911b05b6376400f8cc31982191c0038dd50af212e47c084f301f9001e6e282d31b8e0b6c6ec86491b9e18e416c8dcb22660dd46df8363059a372488d81711b4e3ef46e08faf1ba202bc071853d1ac21e5c3cd8c9b02b210942118007087a0fc46938dd2a26737141668dc9223602d41698dc7003e44c617b8294a237371416d84791bb13ebe16d8dd908de3eba885c4750c8a10d2868c17b1ba512262c1845f018a122283fcda70b0603147bb845f018a1db4244c7510911200e6d38583018a05ec643876d0ea2111c2c1845f018a321c3b687511d161ec23abc0510b06117c062878710061ec474584468cff177416d82490f661d443ab867e80b311840ad8dd08007057c0e980e30006039488580589f0b11e42fe483b8ed21b1c0ef815f10763e0e2a681ec9eeb03146664f4188c20b747a841e58b1603140f28dd508be1226745848283cb37342c58489080207946d38dd9005e05dc34e8f828913162c0628dd70d3e1224745c43717a9357e03480b483cb079423e82df0802446a223c0c508fa373c223845d0905349e06081771999299e40b8dd89053058c6e940c987e63732062c0c5019220a2417c2db105d222e10c829e905337040658da69003375c6ec878585a21e12061c0c3059e299c1c482a10546371c1b18e848f6b) (ReplayFast.packedGroup 6 0xe94012405d8192375422f80c504b6370c01680c108f211c46ec8dcf04c6375c34c805d0f7e1db46e68751090e160c06b40c988ee03040d28dd308ee330c6608dc901c60fb426a84f109d636f40b381e50ec61db4537875104b20cc40a080ad016a02bc0fa8dd702b20322071c3a51b9a00bc1d68dcf08ee031402e87bf0d3e038c6eb41a588ee0fc42718dcd109e0ff40178dcf1bae03046e4869f0f7d030602b80b480b305d426f80c10662014400281a51b921a2c02c81bd1bb2374402f845d08be374c6e78dd50bfe138c42741bd81be3c9a0d2c2df142d062e1b1886082db371c6e48f0d059601c40ba84df0662066c002834106860cec6de8f4514f6116c19887630ed229bc363814103da13542bd855b0e9d000e6e4817509be0cc40cd8005142e372c1a08343067636f453d8763071e29bc001813a81471f743e5405781b637040ba825b1b8600b406d8dc101be374402b80b7000a05b47388f851b8e33346ec80a30eda184c6de87510bd21fc46ea416d81be374406d8dc109be0cc402880b7000a3ddc3b18c9b0fd205b46de83411b9602947a08f851bb105b605b825b1b863ddc3b18a6f01b63704198802d014619546e38dbf1076084c6e582f319a1050e8968dc6815f02bc3b4871d0c0a015c0bd818b06620d82057c0b7015d04fe166819b000a326c6aa8f77013a055c0b38331029904f66c381da81f31db43a8884f07e637342448dd509e236f40fa8143015a0562071c76d0ea21d8c3c1845d07e6373421e802f0f7e0e8c0b684210d2e3ecc6ec40d99b8e33ec6df40af82f63dda054c3f902b609da050cda701420fbc6e6802f00ba1da438e83f908ce376401880a904ee0fe46eb83f71ba617fc6c88f63066237040bc8360815300c41fc846b04e617fc05a84a50d2500c606f8f60800f39f47af4005800a001c06c8dca800f02a46de805300623304661813f027a371407c8dbf03b2001c03782d506ba1c8c53487590be6375c2ff8dd90c0217e42ed80050662038c0108019003e440c1c883631f02069433e80af0c722f4c2bc82fa81f303e407d809e827b02a46de8337000900c60188da708b6357a018c0a91b7a059401880a11eed00c600280a91b7a04f46e8845d1b9e06f4018413d88b6038c05680a91b7a1d8c537813d09aa0fdc6e984d71baa3c9c251857083eb1a5c34e8a6682b300bc06287bf090a3a2c6e7413f800a0cc40548dbd003e0964018c3371b8900160548dbd00a6001c071800508b611dc238846b08f237546e78dd11bb2078403980c50f0229ac3a884d71ba60fc41fe8dcd1bae1a642614005815200c47538769027e369c0028dc502b237240f2816707e221746e641e583363dda0edc3f31bad06f66618cc108c237641328bd282b3330c66081bd016a056c02c81591ba1001609f8da700623a9c3b4878f1e2e001c04e80051b9202840de413f80621e443a880cb07f60fd41ff8dc11ba237346e9858b088e07946e481bd00fe4492002c007000a017204ec855000b00141234031815236f40ed809d015a07840e981d91baa37046df80cb01f203ec6d380311b8a04fc0fa8ce7016904fe0548dbd01c613542718167027d07d60de8dc9000e00846618cc107da176c2fa824d1bb21ecc34e8751042d00c604e803083b702a46de80e302761e3406583ff105237020dec0a91b7a001c07180b502e202dc06d8da71b82057c0e9813b0e423a9c0008fc8806302d40548dbd01c600846618cc103c2074c0ec8dd51b8236fc065803101f2369c04f83ed09aa138c0b3904f1eed056622e8dd91b9e17fc13282d881b302a41b840af88ee11c46ea853d1b9d02a60798dbf01ee03d40108cc3198202a46e280d9016a02dc0ac8dd9037a373c0ed8dc101ba3ef46e480af03ba375427883ed224217ac6eb40af81b202d40ed8dc119ce05646ec8fbd1b921a7423080b7015e372c0548dc501e636fc03781f505d5076e0de8dcf02b2376406c80b5016e03cc6df81d103ea076c233846100b20b5c6ea8dd11b9218e427888091de5076e0798dbf03a207d40de8dcf02b2376406c80b5016e02a46e2805500de001c010835d0e46076c3408639086907d60de8dcf02b237640548dc501e636fc03780f5000e176c2ee884f1bae13a475783f307f210046e98dd51b9a37443ab8da683b703cc6df81d100de001c06c80b5016e02a46e280550f021d440de8dcf02b2376407a81db0bb61774339884f1bae3abc1fc8dd50bd237420edc0a91b8a01540798dbf00de001c06c80b5016e0d7439181bd1b9e05646ec80f701ea00846618cc11026371c21a86390c9619f4371910309ea375c2f883ec837b05646ec846501b202d405b80af1b9602a46e2805501e636fc03780f5000e038c0de814b1d5e0e446ea836303ba0a5c6b041bd82b2376423280d9016a02dc0578dcb015237140798dbf000e038c01083ed0bb6076c6524159815e372c07980f701ea00846618cc103ea056437190cb029606f20acc0d9049e1a4c34b8cc1198603cc07a80f7015e372c0fa81591b9e02d405b8dbf000e038c1a2839106c60c0c6e482ed0f921d646b084231ba9093e6608cc301ea03dc2fa41598c8a19240ac86e283eb036407b80f5198633042fa869483b7015403781dd0ea60a0c198879907220d8c6b041bd8b6217ba0acc3451b3103660548dc503b6)) (q (ReplayFast.packedGroup 6 0x3712000c055016e003c6d3805100b236f46e581df00023d446aa87870ec600346e283390139003602b80591b7a372c0ef800f1b4e014402a80b700021e1c3b1800d1b9a0174013802d00cf370c10580050181017602c8dbd1b96077c0078da700a2015405b80011ad500360078da7005e019a000c0571b9601646de800f1b4e00140388073000200346e38dcf00ba370c106804d1b9a019c3b18a6f02ca20fa033c055016e003c6d3800501ae333467380a680bb372c0078da700b236f40b2800f1b4e003402c8dbd03be015405b83350d1d015e6e5805d1b8a015c0338dcd000a01c46e3821300e6373c02a804d1b86003419880591b7a077c05b800f1b4e1a3c1f8816680cf015c0068001066201646de81df00aa02dc0078da700ce372406d8dc102be17da033c05700de36fc006833100b236f40ef8055001e369c002807f19ce37040af813b10b61e3c0d9816b00cd01fe19880591b7a003c6d3807f14de059409d407f801e369c3b180d680af01646de81df001e369c19880571e8a372202fc20b0f89015e02a800f1b4e095402b405d80b209141a4405980aa003c6d3807f01b637040ba80591b8a027c51580a5066219ec6e3805d0e1a015403f80db1b82037c6e8800f1b4e330c66082f7015e0a545b0820309c2091c6e980ab00bd02be02c8dc5014a0cc404f87e900aa01fc06d8dc106c60e3c6e581d51f6901660528331013e1fa402a807f01b637040078da700ae0d0426f8dcb00b20d8c1c482dd0bfe376202cc00f1b4e015403f80db1b8202941a08dcb00b2371c02b825722610296002814d00aa003c03f80db00ba13a40cb409f8ec6015403f80db1b8202dc0078da702ea3dda03fc05d09e237542748dd3001e369c6e4807f1b8a015405b813f0f3e201c04f8dd108be160c2418487027a361c21e869d1b9a375c6e78dd901ae17b407c409f80ba13c46ea84e91ba637240078da700aa03746e0817703ae16140c2407f801e369c6e4800500fe05341a08dcb067e0174386833100aa02dc6618cc109d213b42788dd3013e37540bd80e314f61d8c05787e91bae030c3da407f9b92017402a80b7001e369c0028cc31982052427484ed09ea13c46e98eeb1baa096467183e90be637640128dd708ce009c34d807f028101760028155029e08840ab833100aa02dc0078da700a2017406383f11b8237340ad8dd101c2321c6b187631936373c3f48a2b109e05642ed81631b9633640528dc51e8216446ec4163800a053c02e800f1b4e0554110815700aa0fc4063815b01c2358c6e783fd1bae213c2ed81591b9a02dc643876314560cc41a0833d1b8a19ec125882f1b8e370c6ec8cf50c920dd4702415b87ee0176002814f00aa003c02e814199ce065a02ec005029e0154007814100ba37220a0c00f08fa00140a7805505be07e4070405d81b6065a02ac00f1b4e001402a8a4f1ba2050405a847708f237546ec81d703c237046de815b00ba031c6e9858309dd01760a080b508ee37540f0805d1b79056e0a080b508ee37540f08dbd001e369c002815702f6053c2748dd280bb293c6e88f2700ba371402a819b001e369c27484f11ba637540bd858320fe04fc6e78807090604f421e41419e4e015402e8dc5059a003c6d3819b00a205047a880731b9e11c405a4141801e369c02a805d1b8a293c6e88c9b01ae37341f8813e81af00bc77840cb83a63702063c183029d03160648dd480bb0a2c02a82df00ba375c05a83e5018d017602a819b001e369c2f9825f0192370c6ea802d08be01746ec869d00fe0ff46e9405d80aa003c6d3825f1b8618d4144405580aa374402e8dc880ab372402a83f91bad017602a8dd700ba02d2053d12f1b8101fe2c1878b1de1017623b8dd507e637341fe8dd3001e200a02ac00f1b4e01542ed805d00aa17745ad8dd880ab172c0078da700aa01766e2815b00ba374202acb5b1bb202d416d800f1b4e0b540ad847708e237446ea8dcf0d323f9c33f81dd03c608246df8dcb1b8e0dd467a82051b85003e00780c519b5003e0078dc904c2371402a82db00fd01560078dc900aa01fe03f8dd880ab10046eb800f1b9205c422d82611b8a01541338dc3019637042ee8d671aaa029c7a881d70345029e03984711b9d003e0078cda80cf062c0d4400f819637040078dc500ce36f40e981610802375c34f819b019637040d281ed0f3e1e8c79a875b0eea1eb417787851b8e372c1508dd9042639fc6688d051b7d019e0658dc1001e371400280d700d6053426f83411b960b3c0a0400f8802375c34f80cb1b820014166800f1b7a035c05387cf0ea2361c2f48dd509e2019c0a740a783360bb2007c1a5001e032c6e081d3059a01542008dd70d3e066c6698dd500d2029c2308e9d1bb1029e1668055145d003e0658dc103a60b3402a819b0802375c03980a7001e373c1d6847107fe374c0b18d87100e36846aa84d50ffa09220d2c0cb1b82162c6c24185833607b20accdc103a244520a0cdc1018a11f4002814f09d213c46e98dd50b3205e422f887710ea28d206bc0cb1b8200142c3858b030a3752063cdc90d3e066c23c84711bb2373c063820b0426370c2fd8dc6818f11c46e7807308ee375423c8dd90336001412c80e301ae369c0658dc1018e33146de40e383c2078c14240d780a201cc168845b0f6e3d5421e80270183) (q (ReplayFast.packedGroup 6 0x39c0fc84f9014e139456784f9014e04dc13e8216814f07944698359152207e40d28b0304e6029c3068af31a822eba139c1e511a60d645488b0703f215540d282731605079612781e481cf1d2c073427d8e9613f42558b0703f2155413e84da84e7219c51b83810ce60d2412a8afa81f318bc07c4265877e132a127c527197d092e29881968493185c38c42478cd221920fcc74b03f108863178d88842708e4105c62f1a7107e60fc81a516062c1c110820b09f2084c5828d4910be1d7c35382df10720822110cb07034a2c0c1098b0503f2082c27c90eb15f618342918af315823ea42a78aae842f148c56042138a5e082e80882099312151c56e42058cd2354a0fcc1f910fe2b020fcc1f90aa226220fcc47d1e2507d63738d76834b069429181e59582150c56e41a5894206943a3859683c31d1c80b41a589421d1c0f08f7303ca2c140f085550e8e19b40d284f9160e28dc3028d12834b06940fc8ace834b1d1c2cf874703c20694302866d03ca2c142aa81f5146e2c1a0fcc74703c2167c0d2856f06061ae42f6869483eb0794582850503fa234a0f6c1ff0b3d0796297840f03c21d1c31884a10d6611ec78d41e195ba19842a28aae83bf199c1788ff083bb170c687819a83b7076c64a86771931076e33886731925075e64b8c9f0cde32720eac5a70cee17920e9c5b10b6a0a7a0e8cbe50a1624d20dec5a31dee3e620dcc6930ac906a637286a0834b3b1c35e41a3848a34aa0cdc3090649062e01d818c830b196c6a941838af6447a0c0c1ef02322a7203ec119032d00d601a83bb0e4a01f20bdc22310361f4c36085c282b30c0c7eb40e188f6297c070872f0e663a740ac8ae902f636547a7845482f71cbc32841599d3a2ba40708e9d0396073c7af872f0dd21ccc37580ed08f606c41ba8825085a3ee47a7909881c33a740e581cf01da3cfc23d818107220dcc2bc8f5f0e9605640b6870901c21b8c26e817a8303072c0e780ed071e06c20acc47b102e056434a40e1984e211c01e86a90d5603820bdc4a30b3d006e06c85bb1d7a006c0954177a1ae052c6784171a08605c4081810711a105c648e8101157d05b63a58d5282d719c488c4167850235320b1c0f1093d057e31f87e506d1051e1ef870d09621ba41e783f507e630dc15c81471dbe3bac012415b819e010c04941598e8e04120a1cc25190905060359060827f008c14a413d98b6170a09dc47f0d4103ce1c7900101e60d32082c727194103e67a59075116634f465540e58e92198c17c86bc81c7175436f832c81bf16a430c90f081b71d5441640d98042007409540d781ae040c082898a81af272c0808ac281873634061850b0a1a2f62065cfe31ff9001e0038ddf1bb60a8c6ee40c98e620e62061cd8d018630c2062c49508b1030e6c6850917c50306060894d124613ec49940c18182110c48c40c18a0e245205bc901120e141c48840af815e38240b28db4815f05d40b08dae815b3aa42bb40ab8da61b841a640a992d20d6c58540a795f6182c58140a58612088c1b782811d8a06e419240a38792134a050c6670b19027e3698884813b19641498d3d0d5d01fe1408da480e7153c554407194ae0632033c65d0522176202eceb50aa215345fe40598cb619a401b4057a0aa417a02ac73108a2115c069809080a303b4224402f8cd22db2016cc250e71009e36f86d10695004633785a70f79003e33382391e5500362038b8c800f001c72282a71c69001e15482a51c650016346869308ea1762001c08b15a5000602a82fd1b9200041678dcb0596371c1688dd9059a371405580591b7a015405b80b3001e369c0028cc3198217fc73f833b068644240b284d514f6380c3b1400180b236f402a80b7001e369c00080ad0006001c6734003801e004402a80e11b8202a402c8dbd001e369c0af80111b92000c02a80b7004e370c105825f19c6375c6ec80a30019009e02c8dbd001e369c0af80111b92015405b8cf702861dac3ad80111b92000c02a80b71ce239fc2f988008023000405680591b7a015405b800f1b4e037c6e88007804e449a001c0010662000c6e2800708be375405680591b7a015405b800f1b4e060400884e302cd001e02c8dbd00aa003c6d38dd119ce037c6e087a91b91000e19880ad00b236f402a80b7001e369c0018dc3004e374467380df1b82057c3478b9102da03943ad83f91bae00b46ec800701423752016c055004e374406f8dc919ce370434d84670f5a37541748dca804f003c6d3845f08c237546ec85ff0191000e02a800f1b4e096c12a80031b82339c22f80c48007003c0018da6801b015405b8784800301646de800f1b4e059402c8dbd004e032c02a8ce7004e015c3b5875b00b236f40ec8dbf000201746e28071001a372405b800f1b4e00140168dc7225a370c12f8e991bad00b60f98cfa804f000402e8dc500e2015405b800f1b4e01447968027005e00b40338dcc80e301540028cc3198201c40378dc71b7e084c1ba8cfb19a23ca432e87b9010501760078da700b236f40b2800100b236f402a80b7001e369c02b87630ed201743638dc103a63e0c61d405d945629bc02c8dbd00aa00140f98fd11022036202bd11700a9003602c8dbd00aa036c6e081d3016e003c6d380511a41000602c8dbd00aa02dc0078da71b96077c0008dc901b637040af800d1b02) (ReplayFast.packedGroup 6 0x39f4506883d10560f743ff46af80d2429a355c6890d56095438583e10d061abc37e854715b11bf61ad86e58a8e24e2363c35b12351b0628284fd12351abe4c2835b11451aae27586a98e16095434d81fd0c0a0f840b9853100d61b7436b86c904ea0b540cb44db8ac612bc1a5834f070204dc26d469f8aa2150c4ed469b86363c1a344c68909d61a6c0738523180a150c627469b8c16039c2918c010a86312a261c4c312a51a2e29880e68d1313ac33cc5cf0ad119d61f4867889d713ac33a8c6d0c1631a41f48ae50cf2307a275c6890d1619d476b81270d350fa63858edb061e3b5c275882d04aa202c1a783e9029d1a2e3448af50d161a2433a86990d371524602469980d6046c2958f7e8d170d6c4a946898cea1a243058ed7105a202c09383e10a923002344c6890d151a3e495835b15991a2e847835b1f9d1a2633a860b0e2219e42a5854917964434600467984aa1c2c0f7860500d6429c13a82f102e61b7436b86c90b6a1fec7748117039d05ce302806b04aa19e40b9467f8226133a33ec54b0a922e8233ac6750cfa31b4305904b18d119f633e854d13ed19f633a860b0a9a412c4f946758cfe0954385867d0cea181434489ab13ea0f8434189fb130a19c41ad8309114601ac85382f112ea05cc14085a1004e0e040af46898a9a151c61f4683861e3b5c7be86628cff19f43058c690c1615344f9467d93ee153463646758cfe182c33a87130e2e181433e89f313f61c2c2d8825507ce180c4ea866d06ba21b43ce836f13b51a061748c6a8cf3181433c467f93ee19f62a686748cf31c2c12a86030d12181435a46758e4e1814636860b18d209541f0870b0b62180c344867515ca0d6c4a2806b0bfa429a33ac6eb05d2198e887882c8cab31242a889e6852f219c42f85550ebe0a5c7b4465383fe3b92328c31117a208ec7588b7f0c9303b4096464783421a82322c683168518fe1c890268c77143c1fb46318e8e126c2cf4443824e110c2664617850205aa0b7c74b02dd184e17883018e963462073c1f701ce0c02308c6890169183e344847110a5180640c8771223105760b2815d1b5117ee26684b50bf306c40e645f79b72059470d45f58cd228b2102c205030a0ce22f9c6eb02090abe14082ae8be3331c6bd8b13109117b63348ca286d70e041b545eb887a024400e8ea289cb139468542c78cd2023c16344e589ca20822f4c5551ed1111e05a82fd088d177e14386e28bbb197439a45d98786132a1bac375035916660918c548b2303ac0a74215842a053a08ec6070239162e6d881751c15161e3a58ec08b0b05940b08db68b071d2c69445718cb628ca2b5c66110c915a63a588388ab710142c6453d811e19a4164453b824e348c2684509866a0ccc70844ff8cde1a8227ac5a30c0e1702052c819104228c43be877f01490ab665886e109ea0ab227dcb610bb1062e66a818a855b085c21d83bf055913d61898cb089e719941e98d8a81f703ec87144f18c560f3429486530bbd13be3698529110913b647e8a4909fa28f2275c0211dae202c41644e98d321a7c729448795aa121c56b44e58efa3ab200ace1d1c62379c00a8dfe89c70e3c79443698de60da2270c6630fe9137e29184d2899f39cc26840c38dfa3b2a060c0c3018111d608f84ce855b39cc15640c58cd2031220ec62d0839019e033847510e113762a5855300c9135e73a8c81187a13ec60b44c386b62bd2256c35b14a9127e11a832e89131c1c63d444f89fa113a1ddc3bb137215345e2437386e64302243caef0ac62b2a242d07b18e1120e7d588631a9911e601e8f6e88e70d5c463446788ce3fda235ca6d14fe2a0c8048a74820f035c454810711a911a62a789b888cf15442a789ba88cb1544455446388c6119447784fd11c1119627f850b1675118e46f8b250a0a2cca230cbad1435117e732869b1c9d113664b8c9f0c0e3242224ca2914320d5446041db8e6220120ebc1db03ad111e3a58891073d110e37084b3096a443c444443d88aa363c2284435811e19a4752442f851e0872216c4b50255055625a8154884b3b8c36e8a70884714ac05144218b720872207cc37004a16e46a741019f1243dc4e78101158d0fee010801d02650fe6115823700490fde25884ca82070fdc7f0810302022b121fbc9231156041c46b43f586b6253a1ddc54b0aa627b21d1c54913050dfe2858b9e82ab023409540f581ea05521b8c6d50db61b84445436f895e158c26c43698dea1bbc59e4365984a319a1b0c6ef2041047e087811f0049075637b81d4837b181c0de40f3863603ca1aec6f920610d1e05e8b50867f197c5b343398b7a12b205cc5bd0171085e2958216865b1d2c78e43018e96404217dc5ff0c210be63308d3685ef16ac69242f38c6a1cfa120c71104810bbe3a18f3882b7071c0ad42ed8cb21aba175c4b11c85034e069844c85d30c6c67542dd862228e216dd11d1f890906377824085b31d2c6ac42d7819e3daa16ac0491da5020e1ba81b100ee03b404142cb824a044c61342b58cca12545d442a98e8e404a152c11b0a562c7a14bc47d0d4d0a2e17e8eb885130e0c7d3428585fe2e5a141cf8b0f9a039213ec7ff082509ce2548f3d0155095e1788396842f047c1e784ce83cb079423442098e0a106a0fcc257043907960538b05034b18dc3d340a7814e07dc10440a783f2)))) (q (q (ReplayFast.packedGroup 6 0x182c2a48543188105161ad80270c0a106417686590d661e2449080f9079601ac0a28ba70f0a14c40ca81f10f1b154c4e547898f121064013860505da196435980f90796153c2a8890f137201ac29881f1031d1e26013860508320bb435983cb0f0910661ad86b3014e013420c87890dfa24823c4c6b3004e0ad42a786fd121d0ad642782b488331acc02680a70f0a009c33283cb07533edc190c84f08a1029e35980270137026c5d7404d8d66009c1f3804d0d1a083c3c483210752182c3ce879f0a16145c3c6904d014e2c045568adb0ce210643cd479f804e0f9c19083a90c16413455f479da09a23421d4c0270d660c843c4804d041e0f9c346904d014e2b0c58588d51f0e142c28b878d07521e6e7ef8e5e8f33413456143e985e215a2190c35b004e1acc1f3804d07d2182c3c4820f0d1a257c4ac86710a2e1c5c19080e7025e05c46fe478d8c0a100a1f4c0270d6601343c4820f07ce1a341f4871706420d6c490896912c219dc28b80e7025e041c6fe4789804e1acc1f38789047a1e343c8860b0f2f2b9c2a48abe8f232b0c2a48aea8f1b083c1f3878d0c160d6c3c7c91d0a92251a3c6c6b3041e0d6c33ac67512951e2601383e70c0a34e43c4860b0f171d8c5e0854f17ed1e2635980270c0a34e43c2c78517f6152c5d347858a9243ba27dcfa117f6143449043a99562079420c8ade809b1c3437386050e4e16ac32c8e9505da1e0478a90750f0601343e283a9062e13ea3c1c23f045e00923bec6051e5641d411f802487b339cc1ec440387960ad41768bd287e307f40cb43efa1d20fbc2018d830e6243a41f8859e87df360c39890e907de167a2ebc5d50dba132a071c6050baa038c2d685af0d5117467db877c87b3047c79742d580320f642eb86051df61b9c2e886dd0dae1b4416a46b38d66009a3c0c6e70e4e16ac5f946b38c0a0bfc35a90a28bdf17bc359418f8216063a3bfcbff0a022f923bec84f08a51dd67fc82c48baf18142eb85d307b222ca3b8cfdd0d65039643986051f163d8c07246c18d822bf45ed476d9a7600ec209476b88ee165a3b4c54122451d8e2a4854b17451d6e280892c8eb33af45f94757877e2e323aac54d11491d4e43c83488ea338643a7cbe90a8e27123a1ce191fb51cfe580835b12bd1cde00c8094895b049c8234027804e12b439b860505fe1d2435a86bd0cae3d6a39bc0270c0a0bfc39ac6b50d6d12162428c3e8e4b153c5fa472182fa0d2238fc52703fa167a2d9c52b03210db630281b50b660db2243c55706b6121a2bac0b30ae916ce0ff83931d3a1ada23ac52b0c0a180c36e85b50b660fbc23a4709956a152c57747058dd239cc68e403d879e104c01e84d28d6b124c76c42d385a61ada2c0c58117e91abe5a28d7c85a7337416987330e5e1af2355c30f029e03ac19546a982521c22341c679099a132c1e1811e8cf312cc739811f07aa134a282c085016913ae2a1854916f9136e2a985451381136671084cc85ab0b5426844ad804e18141f280b506061aba1fbc3f7118e141455b43f789fa142c46442f585ea13820e8c1d109fa141449243a3874630cc2868934874714047bd40a98aa20e8a013c4eb0c12183401380a909b2145c38e895b09b6302c68683f7077e1c8425644db8c1a1824073855113fd136638880a9004e13ac306860918ea136460588230a962f3226cc4eb0c121834054854918e9083e0a4851f1dc21c8a0f6c25104ed02a61f3802789d61834304802701521bf40f68a55105a036c76b822d041e27fc2a88c0b1ce61c7c390420f841e302c2a18c5683db182430683e883cf39f40f680b481531c2c275860d04aa1364054868915a102a626c80a909d61834385825507c21a0c46a85050c0a2b7c0f38b0a89b30d6c05484eb0c1a1364257c547127d079e257870b09b6158c36f81e689b30954385802709d6183426c867913161a261f0868289b302a4275860d004e19e4165c35b115102a6354802789d61834304802718ea153427586090c1a009c63a89ff0596295410780a8859713ac304860d004e0b2c1f4c35b12b50b2e27586090c1a009c63a82cb0a9a27fa165c6090c1a1a64054c5491815009e275860d01521c2c12a83e10596153401342cb8d0603320b9c35b124102a612a860500d60f9435a40278e1613ac306825507c205cc0548683004e22a41ad898a804f1c2c12a83e10d06183410b8605019a009c37483e9005604dc7a9834f06961b741658879039213440e68393072a0f24879880f19ad04de3708c37079e22fa066caeb06b6252a013c70b0c1a18143448ac315a212ac2ae81e70dbe009c1a78381026e03320f3c6ef0e16180c33684d903ce35f2344c60d06b619d62a4892087d3095438586050c061b7416584cd07e21342054c17309d6183450584eb0c1a0fa40544217842e30bc282894a842f1434280893082e7095438584eb0c1a1a6c33a89ed13ae282c0b986dd0dbe309c013834f042e0e0409b80cd139513ae38884eb0e0a1aac34489f70e4a208c2a98bca8e4b27dc2a88c048e470f8c05a440f8e4e103a390c1150cc51c7628b806b03fa1d02275c7050e3a254c34489f709d61544602835b15ea20b406d8ed7022a08b473986630e3f0efc53b471d8d561bf427547138d360ebc0124709822a0092382c60b0d561a244f9854718951bf630281fd0a62) (ReplayFast.packedGroup 6 0x1f1e08f87c71026205c4d88221104315044d948178a8a152c11089d89027154c2a3854d04422ec23fec7fd12fe153c4be47fd8aa240f23c6c78d207627223c6c5510aa62e92234c4690f1913f628384fd1595047e013811f0c1a1ff424a8811901e26142a68ae4901f0d5c402cb4d0a9a26623fec11f0c1a23dc0138357163a154c4cc411f823e02c401384950f671ecc3fe902a8f671ff45a9411f81621eca069c0d3023e2014013824f100e047c40280270162093c3d74805823e125440248078c1a291a402c0b10d69047e08f80d3828a034c7ce411f804e203c306811f100a2b9208fc0271022201c407860d0c1602c44028c69023e307a408c80f0c1a41b2407c0b1101e2bac2a08ade901f02c4013835716a615045a34807900e20263068654900f02c434848058a9a3c244c247fd8a9a1fc64cf835713151a4634889cb0a9a2fea348c5490aa227b223ac19701d6065208fc48b0a56108c77684b30da6047c129869108e91a5673986948d6b1ad4403860d0f1b1e345d346b588d2183435a47b5804e2cc43068b2a8f1f0f3486f4789879211623bfc3cf0092134a3b8ce730d2a04ac01283bf099d1a5629584cd0a56099408f44859ee21212314ce7105851606283850117bd124e27e8b3881cb1dfc2838b9a81630394058437380d20dca1b6c31d04b10a163c48bf6836b401c2c0415991ca142c59440b1816206d4302862905fe428c249869481630a141b680b109421d1c2918ec081630a1401b836d004e06d4302874902b202c43f887fb0ee10db614282b1036a0db43f987b506b21e3c304891b0a9225123dac0270fc91c9601388048cfb19f43928bbe86db4394142c6050ffa1d1c25082850ffa12841b688090ffa3ffc01387b486db0db481348098c0a06d401387ff0ee1201e82089c4900b2d3c3048b4c90071f3c1ab8f6485e735941794771804e291c304877110030d5c3dd4771804e291c3048d5706b62a3a058c661092e1dc405847ff80d610fa3fec1b5004e18144bb843f00d63bfa21fc2ff06e710fc13c413586e604d419547fb824e14ec19587f9879e0efc61c47f19e3e046c0f78f57039d1fbe1ab87e9954601ce0398aba8fcb1f9458d854f16511f76091823b045a1f723f2c54b0a922c5a0dac1b505621f9203ec06b00f9048e5e8832f024630e23f2c1b5006e009c31f4159816607cc1c881588fbb30e42cc832a8f9f1f3c2a6855316351f4e3e989cf0a9e26f23e9c5510aa62eaa35ac5510a9e26d2343c8b111b906d634380270c0a25dc81382ff0f9208b411d86b50f6a06d47398ea90402129403487dc8f6b1f4c81346b585fe1d243028ee70d6a1ed405a47dd872209dc18882d28fa719441c847c9878a0e42343c7f30f921a1c0da8f648f9f26442a589968d0f1fcc3e48687004e06d426e8fe88d0f1f243f983570aa615340138b1b036b0bfc30284a1036a1adc0ff86868f931fcc3e3c0270f8e1f2481f80270f9b0d5c3e347c98aa2153c1ab897c8f8f1f1c58b855313251f1e2a8854f13211956624865517e91db6746876c8f8b15142a58c408f7f0d6c47447758eea0b0a3dec35716591eee1ac88d08f6f033c16246878d0e02d23dac6870d6d1ece3d989b90a8a27823d9c5530a8e2ee23d7c7ab0f5b0d5c2e347ab95261ea61ad88ec83173b3408d81ef039e062c0e447a38aa6151c58c479f8d520caa3cec9db0a8a26d23cdc54717651cee377873a8efb150c56f44698aa211a2389c027148d1ace0c19037201902a6077812c808b011402481ce814f02a4812897e809b0f4c0c94027804e1814359804d014e0f3417680e301361c4c305822115ce152c2a68aad09e6261a110c3cd0a460882389c605004e01341e680e30d66029c389898b09e6088455885230a962baa389c7130aa62ac2389c665194e153457540e3847a038a053c35b014d088630285d70e26132a053c221014e182c02686b3004e18141e682ed01360e943be88a509e6242c2a589471a2e148c53b81130bae12cc3c1477d8c161df43ccc55312151df630586050cca329c2a68946814f009c30280a705da0f3402640a786b6029a3b1c52314ee175c389c4b3075312d43c140a7804e01343598605014e08841d283a9115213cc487854b12961bf629180e689e7181420cc66509e6044c07c43a9874a154c48782b50a9a252a1d2c3cd00d614ac3fc84b31d65088602690af004d013635980270c0a01341d28e95047a0884561860b0f362afa110c0270c0a0e941768e95047a0134110860b0752009c3be83a5809a1acc01383a50c161064826809b157d1066013904d074a182c02680a70a922b9c01386050e961f8482e43a5809a1acc01387990443009c82680270d66013430283a50dce088433281930dae3a1c3c843a9879640ba1d2c3cb0443153c558404d86b601320a2c6670441013620c81450c160134013860507520bb41d286fd12390e963028e95047e196483a82ed0e4e1b9c3858255074a30dc3898fa9122e151448043a98832051430580a7123a013401383a90dfb0f2c5d1854b0dfa2fda1d4c60b123a182c01386fd17ee1d8c33283a88833051420c879b004e1814176860b0796150c2a78bb48f37009c3bec6050cb216ac17687270dce1c2c12a83a505d21df220cc145014e013420c860b0dfa150c49d478989fa30aa20cc145014e)) (q (ReplayFast.packedGroup 6 0x94c14d821c81a708e41788278816313a422f407d8e5a1b8c07780fa80f319a43cd40458c0a01f402280790a620aec07380d280f302c4102860b00f2009c0718b2d0a922d3a071c027016201e415e807c8163011403e82a50496034a022c2050c1601e401380e30886038c06980b100fa18141108044816308143058079004e038c05884428a730d6c46e40b180fa009c0588079057b3ea43f240e3857a01f2058c079040a182c01380b101c6110e3df8a8e81c701f405883cd0c0a43a406982cb045e133c08983e10f0502c6071807d80f20814305860d004e2d64221807d0a6214e4073868680fb01e410280270c1a02c45a6807d0a73110c102802700f2183435a812108462d042a28b1c88870814013860d148e009c102860d00f2182c5ac80b108861ed42a884991331110e01382050c1a01e429c84431332151c5a04539804e0814306807901622d3403e860d004e2d342a58b1d079214ec3068027100901f62a487b480f301f403c85390d6b1a64069453980fa0ab403c444f906a2d5a0c6c3590319076e338835c832730a42a689d4831b25142a688a280f301f403c82050c1a009c52383590ff61b94451407d80fa01e4102860d031a064c807407183de01c20c9c54917ad063603e87ab00fa01e4102860d0e2501f603e81db089e064c013818c889f01f403c82050c1a113c251d11317e9113e30685490a7101f60ed844f0a6201f4343444f889e12661f087dc889f01e4102860d06b207c648d85511145076e03c82050c16183460081db0a9231a20edc20500f202c42a881db093101f60f8807c83b702c4305860d06b225440ce876080f3076c03c844f1f520d5c7e9444f889e01e6102860b03b60af403c84a3054a2002251c2050c16076c15e83570f2d092e2958121163d076e15e80d30d6a0f9c0078fa9004e1ecc29881f100d6092c08580f903b6128c86a8d468f67181415e80d30442011435ac2bd01a61a2c15e82050c162002102c0b1040a1ad43fb87b300f21a64013880990122d4a3d9c0b1004e1fdc35a8b530f661fec404c54916611fde3d982050d3202c435a87f710221ecc35a82050162009c404818d996a046403581ef07ce03d40c648098ff620242a48f96902308143d982bd054a1ad405887f786ae1e423dec54915851ece35a820501a60ab40c947ad8a3e28341ef8d15087710ec00f86cc8f571a2c06946b58d6a08143a58ee70e451ea629884951025092e03581f104951c5e6088c19148201fc5bb46b5804e081429881fd00d62072102c0b1004e1ad410287aa8d6b02c43d682058d6a1fec10244438a46110a102c0b10f7a1c5c1028027016219d41ac854916a508163de80b10e2e02c401382050f661ea4102c0b1004e1ef435a87f7102208144a948118fee02c435a87bd004e0d645ae82058dd61d2c50a820507211fde05887f706b2153c48747f78162009c2a78b208ec307dc2b487dd05e20bf4010801d0cd60254519876103951ef615e80b1004e1ea43d9c9ef11d91ea6058802706b20d6c54942bd8c0a0aee11e8bd102631b7c18983151a7a43f2022cfa903ee15a40228d8301be0af40e781cb01da04c2022cce5008a0aec66540e3879a038a35ac0b1004e1ad405880270f52151c5a347a9816212be1ac84ae8f3b148c3a586eb1aa623ec1e2866b045a08ec7398eec823f047c1ac905312a51e6e375823505e223ec65b837105851c5e88087b48d6b22a41ac899e8d0f009c0c9853100d60f9c2e3c1fd1039113e2d48605059643f451f83c1187105ce11d8cfe81a705cc2e3802701a6113c30590c6889f05cc05880272155034e0b980b10b8e01e480e822101a6181468883d1089d171e03c85c702e63ea411087fc889f14c4035844e8b8f05cc03c80d3004e171c3068a8d0d0e416a2e3c173016201e4069802715261a1c2e344998932182c74846878a622e1a2d6c79d0aa61e6a0b9c6870b5a1834305817300f2009c11090828d0f16b4306860502e601e429180d3007a009c343908d0a461ba468b85a9117a027c63245ad86ae009c2d6868782e601e429180d3170d05ce01381730d0e182c3de855113351a1e05880271f5a02c401385511e0916b605887a882e705cc0078fa90596026401385ad20ee04bc1ad8a5106ae1a1c00045ad80d601e429881730596113e0fe83f108ea04ca165c23f01bd05ce01381730c1a291c03c80b1033a1ad20b9c07901620bec165855102e50bee234819d8e9607f40ce4097889e2f84285893080f301e40698193012e1fdc7b240978f661834013881080f3064c3d9860b01a6009c302809700f20f343e38816812f16b403cc02703261ecc30680d30c0a01e41e487c7148d01e638b802703261ecc30680d31e120d6c17d82f105fa025c1ab8b4d14462c74473807908fe14ac6f142fb8c1a02c40138357169a181458e88e708fe14ac035845f05f609da409c3cb141905660ac85070a1a237a249c81309262ca2409c5070a022c923fbc8231f52213c3fb47b38162009c3d9480998da182463a47c78a5628322d6c0271f520d5c3e7449993fe18244fb42d58a8e2e720c9c0b11ff6204c3488fa91011047e0138b5d0c122d8a069c0d30162181408f87c70cca125424c8fa90796064c2d6881305aa0244752481786ae1efa409c6910c16204c2a4855113d1204e5fb854d138d) (q (ReplayFast.packedGroup 6 0x4a43fd8bd100ba1bac19786db0daa1b7c189882d08f20f841e282f1052a09841368d1b026218e41ef81510a6a03041c88337018214d466f817f06ce0c54599854916a90c562a0872482ff38fc7238e1b1c4e05fc72c412980ba018c5e8832f104e1fe43708129099506ae02281d7089a3094735412987fe0172091c95106b22d6202ec05d05fe18d413c405d97a220b4189805d04f209bc312825880bb0bf402e812301a30f7405a405d97a20bf436a8d1b0402034413a882d0f6a0f145e8831305e20a5436f8129062a14d40d5841307ca17fc2538ce100f2017218ac82d0f6a2f4418983150be70f84221412981a220b41f387b481a30cbc06881291eb903465e8882d065e209c3fc82f101a20f1418982950dbe1b842f987c587220e6a144c3bb20de1a1c83189a90512136a2f9c6250c0a0b7c39885e1099613e42058459040b08141dd906f0c82418a186c65b0bc1005e2f980368027004c18682e704b6005a3dfcdf706951ed65e88275062609623d9c54718a11af632b86bc8f5720b43e447a98aae39a208cc1191efd1e8e37590151a0101460288e8e8f3f38b40b08e1a8f3b40041c7875282131f9c084479b98721e7a2f0c0050bc11e5e14385e08b2b012c054458b8b2a1f6219bc58b066e0ccc70a458b997a38f22c2c5850b1517de501855118210c3e18785f68c9328142a88c1281b73b5c06d864920010c3e0a8830f00911e3e6a18d0a8d3b096413b46538e96194a0d4c671035102c60588e6d1ca21a7473147638502290a3b0c5510a86278a024cbd10656012474b475d9812300c08e8c14835706ac197474f93ea281c08e89fc8e3f281c2a38c608e2f2fbc2a389ca8a7718bc1e6876289b71f145da854117810b5626d82d5135d0ee6265875d07710c8624a832084a714ec2a982528e271c4c2a98545134d1c4e5b7854713451b964c7854715c51b3636689810a8625fa366c5510a8e2ae2360c81b1062352c87c877a8d6b1a7c3a746ad8a8e15144d946ab93d2151c62046a98fa24192190cd110cd218941904689932e151c59f46879d5642fa0c1c183144117ae8198a86820f041c2a78549178502ee330851b0c62126c15481fb0bd602ea251c4a32226308a2e2cc3f0a8e279a2b8ca0f0a92284a29dc97d0a8a260227ec4fd156e140455d45039316151c56f430386061ae2273c54d0aa22462260c547126d12be4638507119908ce29d83c7046510c67518430874f35ec1d3802e8933003c11c8667058639c43178270887728742a18a1e87d7044c1fc4107974a152c5fc40d7820e035c490437d87be30e21b8c7a3132215144ca428d9ce60a346b4436f904226c219ec62f0f5104c6317813086231be41b742fb8c4e1e3a17ac74b0e3d0b7631a82f485a71c9c2b842bd8e8a1dba07ac33d01e9010618784e6801b010400642bb8c4a3a82119c2330245094e2a38aa68357012c41341518fd63d0c0a840978c3643a203cc097046a0f1403c41818cd2021c7ac4079812e08d4375879b093e2f4417880790e620dc4698815b073d025e04b861b0575025e04b862103021c2c1878255069e3b5c17f8977214e05f406a83eb0169060604b818102e625dc21d80230c7e0c445bf805106f9060604b82ff12ee409c3e4822d0c7e0c4416e8eb10ca239dc071810d81f629da071c6211d52080406a80dd05a609da04bc10d012e038c76d82ad05f61a42071c09702e610ec011802101c6130418890ff03560df2071c097055a0434348811901c601c6035807081c7025c156810d03021a4204bc2bd021a011452e80e307ce025c38c88590fc6094c24c865084a7094c2a884990d0d094e38b8b3081c7038c1888b7f078a049c12940e387ce092c0868a5d008a038c38c88590fc6171428181270d0e151c2578b468a07092c195832f0db60c545198503221d17162e2854d0ff61a1e4d68a03133e25e403f8a0a81c713e410b80e3099517165308c7b16a6320c03f8b888b6b24fc2a0894a8a07368c33544eb9e6e171432044e98a0631fa260c3910b0512f64f285410a8e27c2231c5410a9a276a22fc45f0aa2150c4ca445f964e151c4c944438d52443c197410d857a0432182c30f0e160954355834e821b126408641f180d6046403841d18a6a391c09cc6b30272400c14084ea827304e41408b730a822dd20c6d01b0a92333a09cd0b317f104360c68139062219441e28b7f1d6204340d54139827205cc1f0843a8273063431280450e2204e41f3836908c61c6442b81d10886408438d85a5043e2f441978305104e1ab403184bd04f22cd416f864083a32cac2a88998827306340228f5d0e960f9c09c835908be07c40e886f50e32217c3af885910621c6c2d28f370ce219046b983830c8d074648f8551114d04e637a804503a2112c360813906b20b8440d87e31a9601fc26088f485c319c4421886b05c21a8a22fc9250aa222b2221c99d0aa22cba21dcc39087506363fd82bd031a092c3ce80e314ed0af638582550d11094e80a8eb0831b092c15683e7008a0da426e825307921344776812909f21c6442c881b031a0f8461c418d808a2f4410f89eb1a16063484342538f9e0d6444d854d120d092e37084b509661b32110c22113be15144db42218a8e154c5db4205a13e41f2071c3cf077e30e407d85b5045a038a07dc3cf077e1aa47398b8281c7) (ReplayFast.packedGroup 6 0x26920bfc1d7070210540bf86b5094e181c804878f0e3d05f601382410d6a1c6c2fb874f0aa21d7208ec0050e9639f432980b50ed6038c10f823d02a200143a58009064e047206dc0fb01b5047e00286530e96047c05a8e7d0ed5054600280e3025b08b407d411f81c608f400282d300120c9c10f874b0a46047628b8049060a026408841158a8e2eea088c39904b60d22004c0e3045a0014329800901a303442cc4009800a038c11680fb047a08d410f86530e96002413381110ca202d416983e501320e62088c00501c600243a582670d0904362a989108013038c11e8005045a03ec193823500121944169823b025a03b43298379016a0f9410f809987021d44234874320121f4a004c00501c608b407d80090e960e6411d812d01da0c9c11a82951b310026002800901321d2c1c8839b08ee3ef204cc74b1ab5002607182690476001411680fb047a08d4329810d00121d2c2c787c48013145c3d3870f0e9604240968021064e012437581110b2602d404c811507b60b4c75e868d03ae0024077411588e2114c24e41118f4e1d2c2ce84950132044408f8584821b001432985ca81f703ec1258a7681c71bac5e886df000a1b8418983c5105a043436a86db002e02a4031801d0b2a0174071874b1cfa104c312882b0b2d044645585511245038e4168005078a1bac5e886df0dc20c4c08686d50db6005c05480630ca602d41fe83e50f69026604c80c39c1e15442a1889e815b0b4c24e8e1701330d6422f405d8ca61c8a00bc391142900160028ed716fe0e440028ed7002e054419586d51a36017411d8c39045a02b43fd83e1018214d412c8099066e1f92056c00506561b8405684cd1eb902b6002801706561b5468d86e10a6a1fe4268401780ba08ec002837d0655004e2a08940800b004c00289770e920bfc00b8201024e1fcc82340178c6a129403486bd214e0bca002c017000a004c18281270222198c8238099877a3edc42783dd0a0a114a02ac26904be1c841cb4017802600140938f93002e009c02b400b8e4e075c005401780ba08b411d8013000a044400b83e7064e08f40288055050e0f7c2dd40558dd6030a028c7270d1a02fc13482670571005e009870d000a044402e83270696096c1cc872b0269001602e82350026014406d822d064e012402080ed03a2001414a83811f26030429a8305047608f410f8573002e01541a786d10dda0264186868d02fa0a2204cc099023901562b9805d04be097402a40059f26030429a830501b6017411a8ef90692097c12d825d1d0a0e5c06480ad0bc2001402a80270511015618787a880a3004c02a824b04ca004c1c7805d0a221e7412d805080ab015408a801303a2017411d822d01c61b4c65984ca84cb04541328662851304a40eb8e6a81c7017419380e3029e0d3c12d825d05ce04d637583af0cc5015608a84c900aa04d20dbc42b0d6105f638c885910ae206c73c89eb097a342c242873c80ab004c02e823b046a198c1d68054826b14a427c811500260744182805d047608f411a822d013206dc3688373052a04d41a28289023b0e0410f817d076a0e541dd906320da047426d43b5873e1cc42f0906f0776418c79b90a882fb09a4133839302f90dce10f814f069209141dd906320da32e426d41b780ba08d411d80990026074418283270dd6038c09a814f069e097c12d825d05ce06dc0be8289804e41ba0dbcea9221105f62b985850aae379c6dd8e31036e38a2071c7bf02fa0d3200bc02702fe1004226401380ba08d40098749204e005c009897705fe0174193823b045a1bac31f80e30e521b4c36e8e730151005e00b8390838f142c4a740e38c6a080407183728027017411682890b32071c1da83270886004c37584ad0c6e35c41ff869c895b1ca438783ae838f110c144805d045a16641da8013064e1bac31c8d710e1e12b41de83910732071c39586ba895b12b414441c781920e5c0e384568c73110c1448127002614d43a286848bff31042a18bf68be731442a18c068bbf101c202827684c31054130444380ba0a241ef880a876b017414483e11015015602a8fb70212114a144cf5d00ba08b4125811508860efc26581d10be614a438784f9022a01741168443077e092c0098327046a08ec37582890e52177c3d142898d0a1cac37183b500aa0a222f9c11500ba08b42f9405180a20e5a200c401094f28042a88c0c88f3318c2a08c80880340241b3cc6f0a9a27e21b2c4fb12cd074602e822d1eba045422183bf1731004e02e82fd0026034440541238e3632ec4ac411f9796047c0e881230aa627e20e8c6070c1a154c500411f823e154c50441238c16048a0d5ca010a8e3162009c05d002608b411d879b1eb905fe504854718c5050e60b854318c5004e02e8267064e08ec3758021025a092c0a18d7107be004a0a1c05d04760084096824b04ce0c9c37585290a22004e1f0884f07621c3c00986e2826304a4737405d905a0f1431f805c8253050c2a0836480bb04a4098827117a220b402e831304b21bac1978bd10db61b5436f831307c211e2098c40100b904a609487fb17a20174375832f0db61b5436f831308f20f841e282f1052a09b468d813102fe0d9c06085350d1a15cc0d580c103a10d9e5e8805d0dd60cbc36d86d50dbe0c4c1ef8478862b150462c4261894604e432190b482ff))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc1cf40958c3207dc1f740078066001c1e6862f214a1752003c03310d201fc31780070cce05140ef8231078a0f442094007814200cc434807f062602541c0838f067e001c16f82fd0076041c06584fb03861a8c4208e791e422f2201dc46908c5001e03f8095067e21a41c7829b070218bc050803306261c4413c85690076001c0c4813f8f0a2f247d3878a812b21a4019807f142a00dc00280a1027e0a6c17e82df204e18bc18987110d1a041c06584fb0312070c7268e3b054e37ac04a80430fd20c8c700413f942a00dc31782790192018c09f80f91df203ac78090e2814300cc434807f06261a2c0f781690c5e01ac69682df020e13e405084751a0e1cc407c4169a1ca00ce0198169012e0f347fd4169840a0e040198869062605a4132821b89f20cb2102c16906fa05a417d803310d20c4c388826506520b7c10241c381b619cc337832682d300cc7fd413f8b1a10242e941338266065a019c1c309f2099443481c309f201fc09f838f062600cc2d4861908023c3c3b6839303fa0a6c00383e7089500ce09f81c30e9600cc1c984f9191502861c9862f00d606541a08274806721a403f813f071e1d2c019866705860a7c2d782d7014100ce002807f10d2070c27c813f060204bc19f868d071e0c4c2de829b0c5e09c43b680071fb2434c6f68e01000237cc6f78df502d20b44019822914e6230a09fc1c309f2099403f813f0b063cac39685a90e161b9c1f38215109504fe002886903ea1a342c1812f062618bc3fe87d3027e38041918e3a83eb0bfc18241c3866e070c16f886906260cfc22641c390d201fc0fa81c30cce11ac161829f043616bc2ad41c3860a21a40fa853100fe070c1c7829b084e21a4002812f06261a3431782791e9a001c86983b51c010ca63178279019242720fac74b0886199c164884d065207d2221c869000a0c4c180862f04e21db46cb844288e3400473b84cd09b23efa235c74b1fc911a60d88737070d118e0fb8d46820f1e140838641179111363c684690c821f4a223c729062e0e3c85082350da2353a11ac317071e33246cb8234888704bc7238e371bca37ec15390d2884f186c66b41f9863207e2209c231053d0cb68548bbd1ef2136a17ac32d1a8a0bd21eec4b10a2a1c340a49106878b0e3c1ee43bb871e0a7a1c3c1f7070d0ed609f87d286e735246a8873e865f07bc3a042d785920b5c1cf407f80fe0a96178849880ff0ed4343837310d20ed4002831306ae0eec15286f50e3221643f1835703ca00dc82c835714260cbc03f8a9a877700143f783b586e61bf42098313000a0dcc1da86a906ae07dc3a583bb0789104e3738727195d100630c83ee87a30f441e08ad287bb18bc10d43db85e202fa1ddc1e507762f1c2a28ab4878b2b7c2a28ab0854b42bc15290ba87772b7c5e38ae2876b197c3738a270dae30821d7c74b0af2166a1d6c74b1b3e167c0ffc1ff103d0e6e3be8ac286e70e6c1b987cc87370dcc00287fc86fb13e41324373866e001440143538afe1a8219bc62f079a148c2eb432fa17a2bba195c71111c62a5a0e3c507038d0c9e28589648627181474a804484931bcc124430f9f6e1162182c65f0c4e1fd2181c35306ea03f2179c42901690b9e3008d0a85ab20ac41e42d3842220da08ac11513c615144dd41158aa60452156cc2d17f10a2630282ed0089099e23185c484cb0f3431785d684b71b4c5c14259804a058c07584f68497386416a423d877a009211dc5a111e508d63a98378845b1b4c68f41fba0123fb465c41f189fe292c7e341d18b4617920dbc6a108fa1b020d0c7170aa2150c4f0417d82fa15442a38a3a82ff22e42a3889482fb25bc2a1897082f32e242a48b7682e71da42ff4151a1b631142a18bfa82870684351413f8e8619cc23441359226153c492412d8096010c054411f8b6233847428602823b07ec2b7881f060504663cf816902f2382a024c0db0a921224383804909d10426609876316f1036e06d8f8d1f2103ee2db813f036d038e059869281b730646078c1481a30eb41ee81b8815b1d845f88547139902a624a865b08b102462a4889c80f31c9c3f640418a86248a00bccbb09b5001600282ad002e14c4073819d206a119c0488005002e14c403581fd032a160c020834507e21eac19384751ffe01e401380510269024600b80050a62160c020806b03fa06541a287ab07e20c9c23a87270269010600280170602160c298806b0f5609a40b985c71cfa1eb200bc00500823b6c00b40498ce631ca020c00500820ab403581191eb9010600282ad0a3e07c47ae4017855a3d72008c7490209002e314826e80130a542f04005800a194c004863505621fcc17f902709421e9c1c086b70cda002c0088e9d161e13e4233802714b61f4a008c0050012409c09687aa80170024813863505fe001425087ab045a1d2c35e84e105620e4407d86508013001432986eb00122c5424f8ed7065e0cac5bf823b0db630e400b809100161b0c1de849508a6109c223400b801200141978ed716fe0cac00b86d51a3608b407d80ac8013001432980e3045a03440028653016a39f40048477161d00260048151008200143a580e3064e0124088811d1cfa0e047c9823d045a036c08f8235021208ec10f86eb09f2145c1828ebd02fa002c23580a9068605fc22985df0c920b7c0a184a70022) (ReplayFast.packedGroup 6 0x23c32d8f0b005e3392001c22900060fa40e4822903de002c08d8ecd039e3b3a005c16f000608a40f7887305e202841cb873107020384194818b09f21224035800b08ea0f7c1fc418b80fe219c7d3818b0a9e152c55d418b95522ab42ae83e715490386070816f800608a40f7808f03960bc41c68256800708a414980e70a46000c0c581f906fa15140b7429383160e9400183b50a9623141ac8a8483f317ac1ac81f904c3153c462418b84521a2c11480030316000c3f480e186ae1f92001c22900060984070874b142a039c1278189070213e43d784631e6e0caa130d0850c7d073e66a85b281c303840e4c3a50a8205be1d6835721910566338836881c3000c8868228800708a400180e10452000c07384f90ad20b7c50a838102b21ebc19582971a9105660ce80038fe608a400181ef0f5e05bc0ac81f3065606dc1f185b108a506de6a4885f0eee1bbc2d185e282df08a400181ef0f5e0564231832b00973524275867110b2217c398875f036d000e4bb8003076e012c19581591a92216440d85c902de0c8c038416f887601c68888ff2809708a4038804b034e042c0e4404b80e208a4025816f00060a1c32d83bd06fe009422982930bc101c6114804b02de196c180807082df000c1db816f0656118c0ac836082df08a40b780ff00e105be0b7839700060edc1cd8ced1a921bbc42c9021087607920b7c229006e0e42041c1cf039601de08581b0800725dc1148261073a0cac3d786ef02b21c6442f875f00ee020c001839705be0bf47d1866d02dd020e0ac838114b63e9c33683e30b62114c67080831d7501de1148261073a0cac3d78391072e0a5403b81c887c7205c84a429585be1bbc32d80ff02b21c6442c885f0ebe3e8c353866d0ce611f422c843b220a425400f85b1052a33821cec22904c2012c1ce846f039e072404281a7050e114c22b83e30d2511be1ce82290096098432d810b050e115c1f18229016a021418743e38cb610a42378450873b08a41ce807080ef196c2fe807708521144237856c873b08a402582610cb60c0607f810b07220e5c16f830107370f8c244430199da352442c885f08761d7c1cd8fa30ce619b43cb8e8519e60c0484a426192ee09821b4cd4906d23cda038ca9d00e10986130832b0f5e05643778d4910ae39e42318cad0ce20da61c0839c84c30984114803706d20f8e1f185fc8913124c1ab84fc84c308a401b85bd00d6207427c87c50e6209821b4c391072d09861b4871910b220c401b8fb704c2114221dc35702f610ea068c3e101a1121632d81b11f6e425c791437f80d20dfa050c2f1014110560768c46805f07cc05a8429091600ba0acc15906ae0b62202c405081635ea1c6c38d1a7d0e7642c881b1a960edc42f875f10621dec35086a3082a11f416f84510e620e72239c6cf1125115e6c98ce105260092229c61102dd012e08b8bec800716e42db800315a6114c02581ce88a716e42db86df0cb60ddc001864b08ad0dfe04282fd1e610b66257850b0a1a2aea0b7c65b05e61592023cf6905b2011a070c1f703c2126c33082ff203205bc74e808501c102de388837f016d113606083e71239110e2268ad2829b3a4c0a6831f06f10ee624b8452855341cc6a8411d8cb6126c3a38631023a0aa2114c00504520ee41ab9080877308a41dc43ada18a2a22114c74b075a08a42398443076511ce11483ad00f31ba43a5807888d7225c2a388ca875b00141d6445f8e960e443b743ad88be0d5c36641ff8cb60bfc24d8d9f075a19b40ff84f9219a296a0b5cd4910be1d7c42c88310dde1c6c33886410c8e05aa234cd79098a05ea231c8eb03c9114e1e487c6889b0a4c86c44438792110a1d9c495079221f42918a7709be167c1d98ef508a5112e33686c080cf1c9c3348e870d92019a221c74b0d9629da005c06b05e2002a033c29100ce221c05a43b98d1215341dc442f885e15042a389ec885f31142a689e0884f109c2a0854712e5109e526854d12e10ee62a0899485eb148c1dc40a5814a342a065c2f5151e032c3dd44138c6a0a0a204c4751d0110061288ede828f051c31d423b8c7608ec6a741418b623472005c14100150fee30f828287eb001452343ef86b624221e2c35711b50ed62a5837c874b3174802437d86ae14e21bac8cf0a1a2b921b8c3f515dd0cde17883371fde09e413880c9109a0b042718e70867f13741b742fb804e011400282d705f60bd632b833e83870bd426e816982d22ec42a681c286df0d6c483433f8c42191219bc2f10cba3fba196c25506010ca68168ac6864f0bfc31a8d2c8627152c55542fb8e220d5c1ad90fa85eb0bec114871d05ea0b560fe874b215a20b40358531032a065c1fd85831fb239f416a830180d6422217dc229105a1d2c32980b50922094c1ad8e1708ee21f212cc84b15c2053a0f3c5230e961c3431d82eb15020efc095801f04b215bc0f342d7900e1eba114c229000a094a153c0050f5d08a61ab8370840b1e6445241f988e6237a0e1c4dd06dd0626374807882d31504356414589661762083c4ef09e1037e31783a48107020c1ba400d877e0032065c6350ffd01fe03f8ab0812f0edc26740958dd229f203fc54f158501f62a6898480670944217400780fe21a401980070b52025c30c80df1e561c2c7878095006e0a6c0fc83c10dce30dc03e8d3c8143)) (q (ReplayFast.packedGroup 6 0x40240b8401b825e009c080801799de03d200ac2f10e960e7c2b4876f032a1ba404a8e87077611cc15c82ab058600fc12e801680170bc4005400d9046070a005c01500161c2c019804f032a429c66b8255209600fc00682bf07c2009461b834f1e0204fa006c00d05420f9c12a85db004e1c441988073018214d46ce8d9b1ca238fc166824d1aaa1f2c0f587b91c59003666b90a7032a0f84006818a802b00cc048800b0066013c85380150e623bfc1cf401599ae429c01f8255032a1c2c00b83e70029005e739884d1f760f24267831b1ef9005666b90a7007e412c0ca86e90e160a840138331058a105c05781d30c1e1c1410a8577219e0364243801480170bc400580170a7a00cc0278283004e065413c808300361cc432e80c9073e0eec1608089033e0034267401b859202241ff8220802f0bc400581c30cd20b240468087058600cc027819504f20244739877104d60f2420684d1033203b480082f3053d002e1788017036600cc02782830542009c38885bd045608dc00d8437011e34fc028800b0d1a017c1dd876f0e561cbc3ac8fb7074d017e06085351ca239b46f282d1017a0202028c08f0cd200861e4830e803700cc0278283002e009c041801b0cba03241c082370456086c110401b802e009c02782830066020c11b822b00361444110401b804e013c1418033002e020c0288237045639cc00d8397044213e4116401b8dd2009c0f9801b016a116c0104051846e08ac1fc8b8d02260262010c0270042053c1a4825d00a20efc268405182b6070424385731caa396c6f38dbb1c3a01ec167806c802f0bc400b80330121005e00b8823002e00cc11b822b043e39cc7dd802100a2017c05983ec80bf0e5c1c080331ce6009c05a82411dda3edc1e484f903321c6c243842910ce1c7a028c6691d5202d404380dd0f11006e02887b8802f013c1418033046e08ac01385bd002e020c39687310e661974064839f04020354739827706860cec37182d300360eac26740178066013c1418027010600cc0278283046e08ac01386e91ce6005c386805f072e0e04028809310321dcc73c876510be0dcc27c8715099a1dc40bb864d01d603bc2aa834f0232168439e82450bce257a049c6e9046e087c2e180970b42319202fc237012608dc11582c5044a39cc374851102ee15d474440178066013c141821f004e017c1cb83810142005c1b940a1a1760e8c10b835b067e40243ad405f846e017c049c0cf0125017e050822b05060b14112805e81433aa401390011dfe02d406e823704561dc413e80ed013313e404b8e8306e5017e14f8ea90dd2087c01380b50b1601a413e84f906e6216440d85c30b42213c0dc40338c26013c17890b7041e013c14182f11a5a00cc0358277004e0ae404c8f5d014207bc7fa808f0e5e331c1a1833b0ba2042c02f4099809e0a0c1788033013207bc0538ff48067046c019810e832b09441158270827f03ac0e641358e16095434d83e107f20cb2040c2e51e76020208dd10d023503d639385dc812f087c1158237012e1722057d04b053d01ce12a870b04b1013e00280270c6a189402780af00e61c34178856900fe020c29e8d3f0456097c0178ec3053d020e002808301ea1fa2041c005016e0b641ad854b1e3101fe035851f065d01ce057804f0c4a18d400280270e22020c1788569048203041b98859103601cc29e821f005e1c6c0f2835b024501ce0028711018204d4194807f00e6152c0db8aac826b1c4406080f586b604d433a81b70f15020e057804f0c4a18d417885691fea07bc1c780a7011e020a053c381027e01ac27c8e7501ca06544e9834501ea09bc10f81fb0f150246053835b09ce024445040af800a02bc02780c381860d6c36640af815e06740278f5c815f013c31286350133070c10f85bd1ff61d2c04c876e809f02bc0278405079205140e38434809f0ff4027422d8702121c4338bbc809f0a3c05782f10236013c146822104a2095c116826e851b02bc027822b0441013e044823700c60f3c092804e84af007c18c825118d508863ab8794823701ac78f852b14ca0f3c1df86dd0dc212d45c683f904a20874137828d19fa046a057c257006619a431288230482088431a8005004e15cc24380af1e16023413584f90e32215c73c84bd085e3e6484086ab06b61d52135ceed085a028a057c0330cd20f24312882304821ba40028027043e08ac11b826b099e39cc3b8838b00aa03ac26583810f7213e4205830f015e1c6c4338451010e0bcc4b2428f8a2212c41f984ca84af088412b401790b2206c00b42578c4a18d4087c1c3043e136c8318567085d00ce33483c900d614ac21184cb028a043c36e86e10cf20fe4128803304de0adc7524221800a009c0fcc52301ce184c04a815508e2070c10f822b046e094c7398b8301fe088438985a503b90556291800510460f2477680a3018a0c840aa411b8a56046c2fd41cf8cb64244221865b078610ac22841c9811e331c20a81ca810b196c22a8565010a3a720e3c14507923bb4051818b024a0b1c1478e72831708ac11b867f07f1000e002800282df160415640e1811e1d2c2fa81f71c5d032e0e390e0800708a42de80030c12011407090e505f6032a070c229000618342de82d70d161a643c8860d06ae2022017c08f0cb63c2c00583c9109217c421583ea8017) (q (ReplayFast.packedGroup 6 0x292032cb090c0e2bfa030c01f1f26000402b405f80d6173c006401f849e007a025c2ff000a01ac193863503da090a00fc69900023f342968ed4802f15cc098400d8c4a429a005cc850a82319a000c0050002003400b800b09f2039c0614001801a005c061800d00161d2c000802703ee15a450a828b215a0b7c1c08387007601d40e28f690aaa219c030400d802e002c000804b09f2039c2de874b09f200341e4826b0146010c05483b2801b003427c81c30efe090c00f82570256096a028c5e910cd012e00b800b00960d6c000805100be25b42a38a1080bf005c005800100960d6c02885bd001a017c0138f4910b220c43a5825300ca079403c850305fe126c330844b0d7101e630b816a80cb01e4129405f80960d6c37240518e96009c0fb856901ce285414590ad05be143c1c080b51e9200ec1c3848d10b2062403a8f690f2607942aa886708c20abc550404b80161ba43a580170002009c02f8d4910b2206c0258729062e05b41c79001088e08ec50a88790cb604440e1404b80be005c0058001004e012c0bf80e7142a143c1c088b710ce158c45c404b804e352442c881b0dde1ba42de804b001a11ac111805119761b4c36c86dd0dc21a047428255024608140ff830c8097009c0738a150096143c1c08b4b10cd017e00b8001004e118446c822300be412c814895f055225a202fc00b002e000423088d9009622b42a389428097009c2b482df00be01d41c3400b800a002c00b804b05b2032c1ad806500e743b448c40658e2215242c4857d0a9602dc3f983651bc21132025c00b00e2002c00b8001004e0d6c3598ced1a92216440d817b1af2131448b8541123100ce45a85491175002e005801721020d6c01984c100c900ce2a0854d113d002e00b8001001601cc01980170002012a039c00b002e01cc85d88231fa501ce00b800106b6088c27c802700e624dc2a2836f028a01fc2588a8109b203fc089840f1292111c2d281dd11f101fe27c807b81460f2477681250f2a1b4c12b40738e221504482882305b5002e00b80010016012c25b8a1280970d6c45c85411175002e039800100160e3c01b8fb7039d002e00b807300f601fc0138d4910b220c4374808309623f0404085411536002c0448aea80170004013804b036e07940058ae6810312c47e080271a92216441886e91532020456f80898e920bfc08290270ad6079468480be81030004013804b036e0202041c01700e601ec03f80271a92215c40686ef0dd200042438a3710ce0e04813808315d62b2c025867304e607945738fc10015020e01388670702352442b880d0dde1ba4000854115922b7c139804b036e3f04040c1e515b6002e07d800a80ff009c6a48857101a216440d86ef06b6088c41180511976121c36986d90dba1b844338f5307020954139892c80f7005c849835b128615044a74073802e3f4c1ad890506de151449b404f84aa408a019c8af0a1a284a014c8cd0a96231200dc70906b6253c2a58912802f001400b802909f207f43a5859b170e11b400d8d750e8100a600b80010066093c01380291a92216442f817d0d9a206c0bd875f044635e468583b7098a092c02781a100f60b7c02f8073037e196c4e4407b83fa1d2c01390b90702071473d886680e71a9c730805e809f07f4027849b03c219845748e9d203101b60e1840907e100a600b8033049e06743e9401b83fa0eba00bc01700663d7200bc001005200cc00d84bd084e420411184f909ba05a4341831900da01942a38eed0792005c369842f03f63edc62086250f8d01b62a685410a02274200dc001005200cc0369081004e352442c801b071e40047d280ab00a2109a00dc0271a9221643f1881b084e26a4111805102f632ec25486e10036019435581bb06d606ba00dc0271a92215c73c854d0a82274400d89dc80db12f4019c68b00650186030805f14b2150c522405f8446017a030c701158d017e159813d0f821afc781403380be1a640f7800100da13e4039870d029200cc197819100c2058c883407389f207bc27684fd00d6065c0c780ff022e25dc73a802702f621ac82380730a0e3072039cb450d5e3b746bf866d070205bc1cb82870cb6422c2fe406d80fe017c0138d4910b2206c0f7869900021acc036807308d24122039c0271a92215c4068be706222f62036d047004e352442b8e7912ee152486d85410d5e05640db8beb0cda42d438582550c4a2e3a00dc2550035017e34c8cec801b0bac686812b003e090c0064051903605ec8388d78809f146c08e80ba807f34bc577403386321002014c027028e0f7200dc02716d215741c085590491005e31a83b8802b3e1c0f24001800a0002005c72702810006005874b0066013c141802705e2194c0ca876f0ad20e0400a86690cba070c7fc83bb043e005c097800101ae0404377853f0fbd00061988df51be600041a387cb1936355433d8df104ba0d046d48ded02ba00a200bc02703f2002a00ac00b0ca602d41f2800b05e215a40198027009e0054097874b0ede0e040ca8283002e0eec34682c3017e087c7438cef007e040200bc00b05e215a40198027009e005409786530e961dbc05a838f032a005c0e1827105921b2c0e2842906820cec04681ad033203f411e401780160bc42b48033004e013c00a812f0e961dbc1c08283043e006c00b803f81ae) (ReplayFast.packedGroup 6 0x44000800915ca0d6c4a28c6d0002017c6348c7104ce025c34c81b48023004404980110012009c025870d0c5e00ac027820f203e42bc00a854d0a9200fc1ad801a802b1bbc04d801505b21c6451b885f0ebe0d4c3de409b8dde0d6c2a488f501b622d4490891f123a0a04621848280970044317804b01361534384803f00c6005c4c7409b80120044025862f06b615342a4801b00a633b2041c71910be1d7c0f8401b803622b420c892480970024008802b004e012c2a0806305ee00548618ac880c70f2c1e687e8805718bc373870b07c23ea415d82550b522ebc0158006809700241ad80110a9a1524025808300a62f744df8be10dde009c3398c43012d012e0048011009616d402990da80971404013855d146e1504339893b00a61da2008c0111f2600043f9804b0626083c3f980010031012e00080110fe60bfc31a8f930112012c035801d04ee1d9c031408980320c4a008c0091f260004008820f010a0f9c000802701122bd41ba8af10ce643ac2bf8a3681130d6c2a4891b104600662a5808880230024008805f003101be57a8af9159a3bf45784019800200642a08c52803300042a0854d0a9201bc00c8c010d3227ca037c1930d322f6a00cc027000214042ae8a370ce6313a008c009004e3e4c0008085089e1bbc38c88571cf2004457a8acd21ea15741ae8af10a9619b4385862520962aac08f8d7f03c90046000835b12a624ac87a854912a2006448d40099f2600040088c6f01263e4c0088c8514c62bb40008c6f1902002438683e7009e31dc63e806f203e2e2a037c5a70dee0c240b388330f4a42bc86e400980223e4c0008c6f0012014c7c7402d82ce353413f83888013321461886f91902298c0048c7d046a2e2c0168c771f5202a41eb402d8ce2059c3bc886f0059002617b83cd00110046008806f0127197c25f406f80223e4c00087f3009b152c5e74011809a3e4c008800115ee0f9c57f804f161a083c58486f703ca19bc50c888111060cc4037835f18f22a7c3ed8d4d0ef220c4437884320a233e42af8561070a1e1c1718092809b00441f38011041e3e4c00880a5009a15248578c16809b013c0378549215e304c5bc8a43009a3032049c4810d49013e17b88690f020f043c1404d82ce20cc3ea80928057013c1a58783005603dc40a4017a14a0132008c0a71f26005c008870b065a0f8412a869b0f050046029806b0c5e026c0088cc91b2e0a6411782748023075c2a48011182e290c5f18c0d16f2304c1ae8f1102cd026e02982f707960f5a029c52b01be099445e83e1059616a41178704802f005c0608535001208d404d81d70d1a15241eb810904163a7c72440098dce1c9c43485ab0cb208bc07c805300121c2c12a82e880a714d40609001034e15cc02940178c5e0f3417b80a903ae1a342a0854d13c640e4279801681531c2c15d8f6d04aa16a43968f52814f3e4c052c0012135028633b81e480fb3f3c1ad807c810b021457c4053820604bc0294097804e3524674809680e701c41ad80728133251c1ad8ae6812f009c3398fa70d460e0416f8ff4812b1bcc3788c2a8127152c2a080571f2a2eec5b883d3214a199407f858d1f86087c0cd8b848117051421283a91dc502261f78bce810b255c1ad8c9080f701ec6d981651c0d01ee0b081751b5501e633782e680df407c386823480c718d439a40618e1a08044438181046e097c1fc8c370972052c1814053825237e2012c70b000a095c1e480630ee2018426740198c4a0f84385825704aa00140318e73004a090c0308275099a101c268400b858a0b2410683ba8003002c7c980010032127405685690bfa071401cc4771ed1007e11182e6802332142a48c1a80170044005807b00021bf408a8155003d00d60028088803f1d2c37e83b30229002e7c984bb0022007c0008085086e3f3400581b30fe6208c1e48479184a01e42b9893d0d1a075c39c8e5d10d621bc40d87930ebe00e404782f1086a37a472b83a1017a00d201cc3c91cba208c223809300721b4c25a825700a6131c03f4053899e022c2fc4039888e0f2472e8823086e12ec00285bd1f82134408985910362387c75d8e2b00a601bc07481d90072080c18c82511c823ec414d821d1f6e02d410f8e6708b63bbc6b64039853a090c0128e4b1c720e8410380390e99024e35186070b7e324c53a8ead1729021600090388023000400880191f260212048c65b016610a4246843c810b127405680818cb61d2c2b48eb70bfa071421480851ed100667c980568023004400c807b8a4a3b5200cc019003e0014000807b0a46028c096826a80f7045400cc0950e9607dc856818901210046000801f1f2600447e686e90e1a12c400c851101010066393831904a2084410c842080233f3481c807b0312006400886d304ae39ca008c1890dd2004400c83c909a2044c1438097004a094404940978cb60342049c113079204dc1a8838f0909006600c801d1f8204945f681370da60e54063834c81231d2c145803a811b248c2a189408113143c07381e68027004c4a6408392521504493408189b2088203fc145171a0f5409284d280f30f84385825700c639cc012806109a20f2481c40638c4a0954385801900c60f3c63582750dc2123a030c31b01d6013a00fc0610e3a007c03081fd000a1a2c035853105aa10240cb40758446)))) (q (q (ReplayFast.packedGroup 6 0xdc2a6804e80d3005c1aa805300c60bb2032c01706b200141aa800107020cd41998383153e01a401d80651d260dec1bc86df063e0c7478a809d0531019600b8359000a0194709868d0b563a5417690b1045e0f440288553009d0196000806480d3005c1c08001029a1424032ce7106da0dda02fc01700a6019402c835506b2001457640598002253462e80051199005e0298001002e016402f806516a9017e000835b00bd0196029861d00c314a4005405f800a2a2a02ec005000700040018a4680b3014c005854d0a82016402d85290c39016e2a080011691016600b80010e220d6c027800307ea00041198a88802f000402d88ef0006239c02988e500b20f342a5854d11ba005c44c405b80b214a400088f100b2016c470805311ca1f0c20d864f11da1b4c47484cb21ea0edc435881b09ea041c473405b8a26082202cc00b00a7014c01e803900b21e9c45540598f4e00f402980578a8e2502028c00116462aca01ec00500ae014c3d383550072013c028803900b2148c24a803d04d501663d3805300ae0d5401c9079009d015e02980390f4e013c00080558a8e2d22029c039000208a2028c5511589013e027835506b200144c6404f800226841ad800512f500e62b485fd1cfa00e201fc729000200840c28339007e2d7c2198af6809b0f341444049800210fa011c65f17020ec42f7401d80460074121403ba03a00ea019c12f025603c4265402f81c207dc0478669033a00640e480c4803f0c241118d0b0502139440c82df14623c941cc400b80160a847ae9047000a01c400f865b0cc2199402c90b5027205442518223005e015c69a81730c0e01e200fc00500e2007c0178056803f001403890471eba002c15081870e8a34d485a8037027211cc69986c50c0a18b4024801f094500be1ab80010319002e0008f5d208e1acc005802f00ae000c251402f805e00142b88745208a40d40c18355006500be82381870bda34d401782bd0d1a0f6a025ccad10de1d7c799853f028606a2023c1ab009a012c0008b650d16011a026c00515fd012e18a8c76808f0d544ae403f8002291a01dc06515ed00c6018847b0b3900d633986fb1cf21d94790833303a100be3198282805b270c44c402b8002000a012c223000a2a52010c6e703d1006e29180a2803312543c4401591820a0447f400f80023892006c00d0e06107a006c45d08721ec2005c2f1047214f2000c005000100261c987b70ee900060048413001a0174004800b000208e40034001801a083c00580010e22006c04480010e22006c00688230a9200b2005c009001a002c333870d009e18bc07c8231001d002e000800b1f260134637400b80120034005800118de208c834400b8cd20bc415e800b011e0052005c2f10e8a0e7c15e8ed50a2634d46b785210cd204bc100808701c6002c6c98060801b00342098008800f082c003400d80120064006806b0c5e034a00cc00d0012184c00c80010cfa0034004811b004200640068009026a01ac00082f10056070c13c8c910c0a0094647402b845608dc34a4025804a31ba010c5330019006600680090c26002400680190002099a00cc08f05e207bc7fa8cc703960e3c03b4015830e002a006c009002a0034004800105e215a42d6800105e215a40aa86b4801b002400680158cce2dec31780f904623c54368800f83be03cc14f400d801e00240008f930042005400d801905e2003403485ca8033000400c854b179500967ea8bcf186a322423f855d0a6d006e572894506b631ba00cc04d003201ba00ac2f10cd2023c0178d3f0a7a002c10680af0d1a005403f801b1f6e030405840218986323a00dc25f00aa0d2443c81cc802b023c33480210a69003e0048015003608e4007862f066d006e000906c802b002400080150426195200ac0090002084c7c98085004a0d9c01384c3089e0dcc42b8e79090e01f47cc8c688023149c1ec8e73078e132a004c009002a004412781fd0d160674298806b00d90056004801505620bfc00d83050055006e3f9801580121d2c00a803503ee0a2c00d40358022030c00480150a7600ae00085ac802b00243a580150c5e1f8200ac015002200243a580270e22000404284c30056039c04084f909d6150c626402b80021a7a00ac009002a004400480270e220004042802d0056039c50a84f907020714028402b800200ac01a868e805b1b1c55e402b8e961354061849510fa0ecc0488578802b18bc20140118012005428c802b002214ec056402b8e9607dc2b4828b215a17f42b7804700750056004874b0022107429d862f002a07dc14587e1003742b401d401588ce3ea415a4011801200047c987b313f2039c29185f280130054008800900021fcc0498ae5177e0d6c4a290e520d5005600a801b0012004410790af00e5006e0088009002a00ac04a80271f260cc400d8053007e1a34024805f0e32039426b84ed02de012c4218845108220c43d08e790e761ce40f1828503aa3534016805b0cf5017e029802b007e0124346809510be215c3af804b185e31d45fd8aeb18f61a4425585a7006e3e6c0bc404b8c5e01ac0138053007e1a8c16f82771b2e332409c8e4c807f0bdc1e590468037025401383710132033400d84f90182027c13283cd04ae08fc3ca401b8e32215c73c84871f310056008800900022b941ad8945041e) (ReplayFast.packedGroup 6 0x172001c6650026000c1e484cb014600cc36e8d5c8027008c0008013003600ac0018019101d008e21181210026000c840401b8006004c7e640198a56022a009c019033a004a00cc7310cd2196c1d940138036006402185230006001413540038ff6000c004804c800700c409383c91e3e000c009400f9ae214a4297800a801b00340074021801200b200fc475026500560048014803b002401140178d32002a00ac0170052003a009c009001f004c529874b0af6012c4b18005004a014401788c1001e255419c801e801f003c3a580210dae25045388040801f005400780ff14a600740478ec8803b0014529804f001f294c00e803d0e5200543a58005048e248c232874b03ee003c663401d800a009410f804b12c6011c4aa85a503ba181402940158096258c02389550b4a087c0028025118200dc4b3801d00920054184803f004e2cdc0ee87d70c0a089c3bc8a791d8a190c2208910807f007402488c1008e25542bd804b12c60014012805500ae22aa00ec03712ce001401288c1008e012c4b18955003a01544558103210a043200ec005004a00dc4b38047205223bc183801d009610c44608955043e258c0138b370fae0edc3b982f91222388c17a8922806f001401288c1008e012c4b18955043e15ec34b8059004e1f5c3b98037007d01660028047118225543a5857b0096258c01280551156040c3748057007a05b41d9866a80af00dc03a405581fe1d2c2bd8ec900aa007e0248037003d015619c80b9172613e42c340478096258c0fa89670af608e446080550092000402f88ef0c0a186c036804680ab1b9c2bd816d0b9a017a028c0571155013e07f804d0205012e02589110cb61c9c04686e91d0e004a026c0230145012e2a28940801f091c097808f19c900360028009801a0d541ac8009001e35c42bd8060801f00341aa83590012069401a400d801a055c31b8016801b055c00b862f00960d6c006805b001d00360ab804b06b6005c000804d009e039c0fb856907d2104428b815304d2003403d404d8002012c1ad80548097055c00b863702ae005c004862f0005012602580490046002a025cd71007901260d2803c807f342c0028223004900f647f8005004a00041e240338066134a01bc60500bd00d601a8aed00c235c201ad081000200ac5458ae506b2018c4668f1f0015003e0078008806318bc20c400d801a28a2011c52b0a52148c0118012804f0c94000830711dd008e29580270046000415340238e921444295805d0c4e18541e68023081a0122014c00506ae0092013c5230a5214ac02c852b0a52009c002800112d5009e29584f90dde152c013871910ae39e40148031006a076c87a890d1f52256201ac3cd0a2214ac27c8903125e19947d48083125900c66548029805614ac7e740278a56009c306804d07e90096018803711aa00f446b8035119e0094014403da0ae00c64638261006e235421b80310016188c17788d10aaa00f4467862b0f4d00f601b88d5037a2362018c8d7006a00c44674037806e00f40d2800a807b00dc46b8035119e00ee0fa800a806f236401e803711ae00d446781f50c4e18541e6887b21760bb44688289007500de0838529006e233a01ec51d11ae00d4467803d215e231a01ec51d11ae00d446781f520cd00ee0508a36806f00d46b888d6806b16f400140298a7600a2018c8c5004b00947d488d10de200c438c885f0ebe0f2c33282f703e20792018c035104600c416c4035a17614ec1fb40318c5e014a012c60b0c1a23447d488ce801b00945af400982ae0014586800915ee18bc02f80690c5e055c7d487f3006e011a004c005001a00140188b09001201440008157161a2a5401e86050c4a011c33980351032210427a84450d4100c60ab80310c6a00f2018c005001b01bc004c0051ece055c01d8001000a00245868a950e96194c0328b09001a07dc2b4803f067202d439986c9085200c42b2400d82ae00f430286530e9615ec1b186fb000a00040278067073209b413180b5038a02440f28ebf0b4a012c33882e11d260cd4199881b106238346d685470b82003431e406786c60e0405a804b01220792032c6530e960bfc33082b1093602d47f5843c807700ec0028065204e2c22032c697000a2a7c0008157001211245868a951612019c032804680cf0e0c33988510c0e3c8401a886b10821f8c35182a31b4900ee0008390801300040028a95161a1bec0ab803b15ee01c401e874b07d21814681876f00e601dc58480090002117a004c38106c6012c0f2865d00ce0022025c671009501de16e807080e71d2c3b78381000a00ec57b8b0d000209ec1c8829103ca00040028a950df63ccc338867716120fec02340658c4a0192038c0051ecd01be0348aec80db0a0418586ff0b4e19bc0b3900b02bd01a62a5805080cb001400b835906aa3e7c02f403b80020a9201bc5db002e0d541ac8005161219cc0328f2110da21bc3d0875f007601a401b8af680d319cc37f885103a2087c0d186a2806f001400b835906aa2c24437875f00be04ec028886b1062014c00090b1042601a42d0844903ca35cc01b8c788077005c1aa8359000a2c242ed867300ca3c844358831000200ec03481e51a9a09ec0ef844918f2001400b83590bb60d5401d8b090ce60194790886b106201a40f28d4d04f6077c02f8053006f)) (q (ReplayFast.packedGroup 3 0x6cc0158805000200ac003805d002606742a98b1c800f1c44317801500d6001c11f822f002606cc00840138002004c00b802100562664003822f047e01ac008c01b03fa14c4008801e80371a5400540178036005c02e401b8e2218bc00b80148027004c0048357004a005e3458016802700241ab802500562614009897d067a0066001800a80270d5c0158985000e08fc1178009004a006402280130d2a00ac4c28007047e0024012806b12fe006c27c8507003e07f401a401b80562614000898f00761fc4275854b0e9600d200cc3570056261421b8ca90ff9004e00281e48007415c0028013003a000a009c01b0026) (q (ReplayFast.packedGroup 1 0x2c00180068003000408a4007800241ba002c00d0003001400981b3001200041ab802b000e23da004c00106ae0024012819d0031000600080070026) (ReplayFast.packedGroup 0 0x1e001400186990001000e0008039001500060008005033a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34378 : (runProg 6 (evenMask 217) (s34378,get4 s34378 0) p34378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h87 h94 h96 h99 h100 h109 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34378 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u79 79),Z5049,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 (R u99 Z1854 99) 100),Z5774,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨(R u99 Z2659 99),Z7172,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z271,Z4305,Z271,Z271⟩,⟨Z1032,(R Z5311 u127 127),Z1032,Z1032⟩,⟨Z2050,Z5850,Z2050,Z2050⟩,Z2851⟩,⟨⟨Z452,Z4849,Z452,Z452⟩,⟨(R u84 Z1227 84),(R Z5411 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2248,Z6212,Z2248,Z2248⟩,(R u57 Z3034 57)⟩,⟨⟨Z577,(R Z4944 u109 109),Z577,Z577⟩,⟨Z1553,(R Z5562 u109 109),Z1553,Z1553⟩,⟨(R u46 Z2458 46),Z6596,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z5215,Z873,Z873⟩,⟨Z1894,(R Z5792 u109 109),Z1894,Z1894⟩,⟨(R u84 Z2699 84),Z7292,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z306 7),Z4744,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R Z5339 u127 127),Z1076,Z1076⟩,⟨(R u100 Z2073 100),Z5956,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z482,Z4865,Z482,Z482⟩,⟨Z1288,Z5461,Z1288,Z1288⟩,⟨Z2278,Z6288,Z2278,Z2278⟩,(R Z3120 u92 92)⟩,⟨⟨Z623,Z4964,Z623,Z623⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨Z2507,Z6704,Z2507,Z2507⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,Z5274,Z910,Z910⟩,⟨Z1931,(R Z5818 u109 109),Z1931,Z1931⟩,⟨(R (R Z2743 u54 54) u61 61),Z7631,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4782,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5378,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u46 Z2147 46),Z6030,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z2946 57)⟩,⟨⟨Z518,(R Z4881 u109 109),Z518,Z518⟩,⟨Z1384,(R Z5482 u109 109),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6384,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,(R u126 Z3301 126)⟩,⟨⟨Z679,(R Z5013 u109 109),Z679,Z679⟩,⟨(R u100 Z1741 100),Z5733,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6886,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3530⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),Z5295,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),(R (R Z5834 u109 109) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),Z7841,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z386,Z4804,Z386,Z386⟩,⟨Z1186,(R Z5395 u109 109),Z1186,Z1186⟩,⟨Z2219,Z6112,Z2219,Z2219⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z552 28),Z4898,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5499,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2411,Z6476,Z2411,Z2411⟩,Z3341⟩,⟨⟨(R u7 Z723 7),(R Z5033 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 (R u99 Z1794 99) 100),Z5758,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨Z2631,Z7015,Z2631,Z2631⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z5054,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1860 100),Z5779,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2668,Z7199,Z2668,Z2668⟩⟩,⟨⟨Z290,Z4407,Z290,Z290⟩,⟨Z1046,(R Z5319 u109 109),Z1046,Z1046⟩,⟨(R Z2056 u36 36),Z5855,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2863⟩,⟨⟨Z461,Z4853,Z461,Z461⟩,⟨(R u57 Z1242 57),Z5415,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z6232,Z2255,Z2255⟩,(R u121 Z3058 121)⟩,⟨⟨Z585,Z4948,Z585,Z585⟩,⟨(R Z1574 u32 32),Z5569,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u46 Z2465 46),Z6656,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z5220,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1900,Z5796,Z1900,Z1900⟩,⟨(R u84 Z2705 84),Z7395,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z311 7),Z4748,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1088,Z5366,Z1088,Z1088⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,Z2907⟩,⟨⟨Z486,Z4869,Z486,Z486⟩,⟨(R (R Z1336 u92 92) u94 94),Z5466,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2282 100),Z6304,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4972,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),Z5715,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6746,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z5278,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R (R Z5822 u109 109) u127 127),Z1951,Z1951⟩,⟨Z2761,Z7684,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4790,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),(R Z5382 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z6044,Z2177,Z2177⟩,(R u121 Z2951 121)⟩,⟨⟨Z529,Z4885,Z529,Z529⟩,⟨(R Z1388 u92 92),(R Z5486 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6408,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5017,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u100 Z1749 100),(R Z5737 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6890,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3546⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3881,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1009 84),Z5299,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2007 71),Z5838,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),Z7849,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4808,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5399,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u99 Z2224 99),Z6136,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u28 Z556 28),(R Z4902 u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5504,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,Z6500,Z2425,Z2425⟩,Z3355⟩,⟨⟨(R Z779 u32 32),Z5037,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u99 Z1805 99),(R Z5762 u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2638 u35 35),Z7035,(R Z2638 u35 35),(R Z2638 u35 35)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5200 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1864 100),Z5783,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7225,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R Z294 u69 69),Z4693,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1058,Z5323,Z1058,Z1058⟩,⟨(R u100 Z2061 100),(R Z5862 u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z2875 u87 87) u127 127)⟩,⟨⟨Z472,Z4857,Z472,Z472⟩,⟨(R u121 Z1268 121),Z5427,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2270 100),Z6248,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3071⟩,⟨⟨(R Z595 u92 92),Z4955,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5577,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2489,Z6672,Z2489,Z2489⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R Z5234 u127 127),Z897,Z897⟩,⟨(R (R Z1921 u69 69) u109 109),Z5800,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨(R u100 Z2709 100),Z7486,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z317 7),Z4769,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5370,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z5988,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2924⟩,⟨⟨Z490,Z4873,Z490,Z490⟩,⟨Z1341,Z5470,Z1341,Z1341⟩,⟨(R u100 Z2286 100),Z6332,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5004 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5725 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2544 121),Z6762,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R Z5287 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1971 u110 110),(R Z5826 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2769,Z7728,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z363 71),Z4794,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5387,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),Z6060,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z543 u67 67),Z4889,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1392 u92 92),Z5490,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6436,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3319⟩,⟨⟨(R u7 Z707 7),(R Z5021 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1754 100),Z5744,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2607,Z6896,Z2607,Z2607⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5303,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5842 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z2827⟩,⟨⟨(R u65 Z422 65),(R Z4812 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5403,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u99 Z2233 99),Z6168,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u57 Z3020 57)⟩,⟨⟨Z561,(R Z4929 u109 109),Z561,Z561⟩,⟨Z1484,Z5535,Z1484,Z1484⟩,⟨(R (R Z2449 u79 79) u109 109),Z6520,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3373⟩,⟨⟨Z797,(R Z5041 u127 127),Z797,Z797⟩,⟨(R u100 (R u99 Z1846 99) 100),(R Z5766 u109 109),(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R u99 Z2647 99),Z7105,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5206,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5787 u127 127),Z1879,Z1879⟩,⟨(R u100 Z2695 100),Z7287,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R Z298 u69 69),Z4736,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5332 u109 109),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u100 Z2069 100),Z5869,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2884⟩,⟨⟨Z478,Z4861,Z478,Z478⟩,⟨(R u121 Z1276 121),(R Z5456 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,Z6272,Z2274,Z2274⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5581,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2502 u110 110),Z6688,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z5268,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1925,(R Z5810 u127 127),Z1925,Z1925⟩,⟨Z2719,Z7565,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),(R Z4776 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z5374 u109 109),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6016,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2928⟩,⟨⟨Z503,(R Z4877 u109 109),Z503,Z503⟩,⟨Z1358,Z5474,Z1358,Z1358⟩,⟨(R u46 Z2299 46),Z6356,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z657,Z5009,Z657,Z657⟩,⟨Z1729,(R Z5729 u109 109),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6879,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3521⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5291 u109 109) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1976 u110 110),(R Z5830 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2803 126),Z7792,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4798 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5391 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u35 35),Z6092,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u121 Z2959 121)⟩,⟨⟨Z547,Z4894,Z547,Z547⟩,⟨(R u28 Z1404 28),Z5494,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2404,Z6452,Z2404,Z2404⟩,Z3324⟩,⟨⟨(R u7 Z716 7),(R Z5029 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨Z2612,Z6900,Z2612,Z2612⟩,Z3570⟩⟩,⟨⟨⟨Z267,Z4093,Z267,Z267⟩,⟨(R (R u84 Z1022 84) u92 92),Z5307,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5846 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z2839⟩,⟨⟨(R u65 Z430 65),Z4819,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1223 96),(R Z5407 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,(R u57 Z3030 57)⟩,⟨⟨(R u28 Z565 28),Z4934,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1496 u94 94),Z5549,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6580,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3384⟩,⟨⟨(R u96 Z801 96),Z5045,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 (R u99 Z1850 99) 100),Z5770,(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,⟨(R u99 Z2655 99),Z7167,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5051,Z811,Z811⟩,⟨(R u100 Z1855 100),Z5775,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2661,Z7179,Z2661,Z2661⟩⟩,⟨⟨Z287,Z4307,Z287,Z287⟩,⟨Z1038,(R Z5312 u127 127),Z1038,Z1038⟩,⟨(R Z2052 u36 36),(R Z5851 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2852⟩,⟨⟨Z453,Z4850,Z453,Z453⟩,⟨(R u96 Z1228 96),Z5412,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2249,Z6216,Z2249,Z2249⟩,(R u121 Z3046 121)⟩,⟨⟨Z579,Z4945,Z579,Z579⟩,⟨Z1566,(R Z5563 u109 109),Z1566,Z1566⟩,⟨Z2459,Z6600,Z2459,Z2459⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z5216,Z882,Z882⟩,⟨Z1895,(R Z5793 u109 109),Z1895,Z1895⟩,⟨(R u100 Z2700 100),Z7367,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z308 7),Z4745,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z5363,Z1077,Z1077⟩,⟨(R u100 Z2074 100),Z5960,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z483,Z4866,Z483,Z483⟩,⟨(R u28 Z1302 28),Z5462,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2279 100),Z6292,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z3121 u92 92)⟩,⟨⟨Z624,Z4968,Z624,Z624⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6708,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z5275,Z915,Z915⟩,⟨(R u46 Z1933 46),(R Z5819 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7632,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4783 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5379,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u46 Z2149 46),Z6032,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z519,(R (R Z4882 u109 109) u127 127),Z519,Z519⟩,⟨Z1385,(R Z5483 u109 109),Z1385,Z1385⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6392,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,(R u126 Z3302 126)⟩,⟨⟨Z680,Z5014,Z680,Z680⟩,⟨Z1743,Z5734,Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),Z6887,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3531⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3868,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1003 84),Z5296,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1992 7),(R Z5835 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),Z7844,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,(R Z4805 u109 109),Z387,Z387⟩,⟨Z1198,(R (R Z5396 u109 109) u127 127),Z1198,Z1198⟩,⟨(R u99 Z2220 99),Z6116,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u121 Z2964 121)⟩,⟨⟨Z553,Z4899,Z553,Z553⟩,⟨Z1447,Z5500,Z1447,Z1447⟩,⟨Z2413,Z6480,Z2413,Z2413⟩,Z3351⟩,⟨⟨(R u7 Z725 7),(R Z5034 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z5759,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R Z2634 u35 35),Z7027,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z5055 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1861 100),Z5780,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2671,Z7200,Z2671,Z2671⟩⟩,⟨⟨Z291,Z4541,Z291,Z291⟩,⟨Z1049,Z5320,Z1049,Z1049⟩,⟨(R u100 Z2057 100),Z5857,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R Z2872 u127 127)⟩,⟨⟨Z467,Z4854,Z467,Z467⟩,⟨(R u57 Z1248 57),(R Z5416 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z6236,Z2258,Z2258⟩,(R u121 Z3059 121)⟩,⟨⟨Z590,Z4949,Z590,Z590⟩,⟨(R Z1578 u32 32),Z5570,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2472,Z6660,Z2472,Z2472⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z5227 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1903,Z5797,Z1903,Z1903⟩,⟨(R u100 Z2706 100),Z7396,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z314 7),Z4749,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),Z5367,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),Z5976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2908⟩,⟨⟨Z487,Z4870,Z487,Z487⟩,⟨(R (R Z1337 u92 92) u94 94),Z5467,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2283 100),Z6308,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4973,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1695 65),(R Z5716 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6750,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z5279,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1962,(R Z5823 u109 109),Z1962,Z1962⟩,⟨Z2764,Z7686,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R Z4791 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5383,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u110 110),Z6048,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z2952 121)⟩,⟨⟨Z535,Z4886,Z535,Z535⟩,⟨(R Z1389 u92 92),(R (R Z5487 u109 109) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6416,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5018,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u100 Z1750 100),Z5738,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2593,Z6892,Z2593,Z2593⟩,Z3547⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3882,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1012 84),Z5300,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5839,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2821,Z7850,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z415 65),Z4809,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u32 32),Z5400,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u99 Z2226 99),Z6148,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z557,(R Z4903 u127 127),Z557,Z557⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5505 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,Z6504,Z2426,Z2426⟩,Z3357⟩,⟨⟨(R Z781 u32 32),Z5038,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u99 Z1808 99),(R Z5763 u109 109),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2642 99),Z7036,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5201,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1870 100),Z5784,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7226,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R Z295 u69 69),Z4709,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1067,Z5324,Z1067,Z1067⟩,⟨(R u100 Z2062 100),Z5864,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨Z473,(R Z4858 u127 127),Z473,Z473⟩,⟨(R u121 Z1270 121),Z5428,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2271,Z6252,Z2271,Z2271⟩,(R u28 Z3080 28)⟩,⟨⟨(R Z596 u92 92),Z4956,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 Z1640 96),Z5578,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2498,Z6676,Z2498,Z2498⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,Z5261,Z899,Z899⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5801 u127 127),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u84 Z2710 84),Z7510,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z322 71),Z4770,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5371,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z5996,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2925⟩,⟨⟨Z491,Z4874,Z491,Z491⟩,⟨(R u28 Z1346 28),Z5471,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2288 100),Z6336,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 Z3204 126)⟩,⟨⟨Z652,Z5005,Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z5726 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6779,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z5288 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1972 u110 110),(R (R Z5827 u109 109) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2770,Z7729,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z364 71),Z4795,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5388,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),Z6068,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4891,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1393,Z5491,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6440,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3320⟩,⟨⟨(R u7 Z710 7),Z5022,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z5745,Z1755,Z1755⟩,⟨Z2608,Z6897,Z2608,Z2608⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1019 84),Z5304,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2018 71),Z5843,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2830⟩,⟨⟨(R u65 Z424 65),Z4815,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5404,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2234,Z6172,Z2234,Z2234⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z562 28),Z4930,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1485,(R Z5543 u109 109),Z1485,Z1485⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6524,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3375⟩,⟨⟨(R u96 Z798 96),Z5042,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 (R u99 Z1847 99) 100),(R (R Z5767 u109 109) u127 127),(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨(R u99 Z2649 99),Z7116,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5207 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z5788 u127 127),Z1885,Z1885⟩,⟨(R u84 Z2696 84),Z7288,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z303 7),Z4740,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5333,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2070,(R Z5870 u127 127),Z2070,Z2070⟩,Z2885⟩,⟨⟨Z479,Z4862,Z479,Z479⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2275,Z6276,Z2275,Z2275⟩,Z3114⟩,⟨⟨Z609,Z4961,Z609,Z609⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z5583 u127 127),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R Z2503 u110 110),Z6694,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z5269 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 Z1926 46),Z5811,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2735,Z7566,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z4777,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5375,Z1114,Z1114⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,Z2929⟩,⟨⟨Z514,(R Z4878 u109 109),Z514,Z514⟩,⟨Z1378,Z5479,Z1378,Z1378⟩,⟨(R u46 Z2304 46),Z6360,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u46 Z659 46),Z5010,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1734 u36 36),(R Z5730 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2556,Z6881,Z2556,Z2556⟩,Z3522⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3860,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z997 84),Z5292,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1977,(R (R Z5831 u109 109) u127 127),Z1977,Z1977⟩,⟨(R u126 Z2806 126),Z7794,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4799,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5392 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6100,Z2212,Z2212⟩,(R u121 Z2960 121)⟩,⟨⟨Z548,Z4895,Z548,Z548⟩,⟨(R u28 Z1410 28),Z5495,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2406,Z6460,Z2406,Z2406⟩,Z3326⟩,⟨⟨(R u7 Z719 7),(R Z5030 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,Z5755,Z1763,Z1763⟩,⟨Z2613,Z6957,Z2613,Z2613⟩,Z3581⟩⟩,⟨⟨⟨Z268,Z4095,Z268,Z268⟩,⟨Z1023,Z5308,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5847,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2840⟩,⟨⟨(R u65 Z431 65),Z4822,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5408,Z1224,Z1224⟩,⟨Z2243,Z6188,Z2243,Z2243⟩,(R u57 Z3031 57)⟩,⟨⟨(R u28 Z566 28),Z4937,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1497 u94 94),(R Z5551 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z6584,Z2454,Z2454⟩,Z3385⟩,⟨⟨Z802,(R Z5046 u127 127),Z802,Z802⟩,⟨(R u100 (R u99 Z1851 99) 100),Z5771,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨(R u99 Z2656 99),Z7168,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5052,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1858 100),Z5776,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2666,Z7185,Z2666,Z2666⟩⟩,⟨⟨Z288,Z4313,Z288,Z288⟩,⟨Z1041,Z5316,Z1041,Z1041⟩,⟨(R Z2053 u36 36),(R Z5852 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2854⟩,⟨⟨Z456,(R Z4851 u109 109),Z456,Z456⟩,⟨Z1235,Z5413,Z1235,Z1235⟩,⟨Z2252,Z6220,Z2252,Z2252⟩,(R u121 Z3047 121)⟩,⟨⟨Z581,Z4946,Z581,Z581⟩,⟨Z1568,(R Z5564 u109 109),Z1568,Z1568⟩,⟨Z2461,Z6620,Z2461,Z2461⟩,Z3413⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3787,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z884,Z5218,Z884,Z884⟩,⟨Z1897,(R Z5794 u109 109),Z1897,Z1897⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7387,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z309 7),Z4746,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,Z5364,Z1079,Z1079⟩,⟨(R u100 Z2075 100),Z5964,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z484,(R Z4867 u127 127),Z484,Z484⟩,⟨(R (R Z1313 u30 30) u58 58),Z5464,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2280,Z6296,Z2280,Z2280⟩,(R Z3123 u92 92)⟩,⟨⟨Z625,Z4969,Z625,Z625⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5713,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2512 57),Z6712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5276 u127 127),Z917,Z917⟩,⟨(R u46 Z1935 46),(R Z5820 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2757,Z7641,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4788,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5380,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 Z2154 46),Z6036,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z2949 121)⟩,⟨⟨Z522,Z4883,Z522,Z522⟩,⟨Z1386,(R Z5484 u109 109),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6400,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z683,Z5015,Z683,Z683⟩,⟨Z1744,Z5735,Z1744,Z1744⟩,⟨(R Z2584 u58 58),Z6888,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3534⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3875,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1006 84),(R Z5297 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1993 7),(R (R Z5836 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),Z7845,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4806,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5397,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2222,Z6124,Z2222,Z2222⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u28 Z554 28),(R Z4900 u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨Z2417,Z6484,Z2417,Z2417⟩,Z3352⟩,⟨⟨Z758,(R (R Z5035 u109 109) u127 127),Z758,Z758⟩,⟨(R u100 (R u99 Z1797 99) 100),(R Z5760 u127 127),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨Z2635,Z7032,Z2635,Z2635⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5193,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1862 100),Z5781,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2677,Z7222,Z2677,Z2677⟩⟩,⟨⟨Z292,(R Z4633 u109 109),Z292,Z292⟩,⟨Z1054,Z5321,Z1054,Z1054⟩,⟨Z2058,(R Z5859 u127 127),Z2058,Z2058⟩,(R (R Z2873 u87 87) u127 127)⟩,⟨⟨Z469,Z4855,Z469,Z469⟩,⟨(R u57 Z1254 57),(R Z5417 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2261,Z6240,Z2261,Z2261⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z593 u92 92),Z4950,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1579,(R Z5571 u127 127),Z1579,Z1579⟩,⟨Z2485,Z6664,Z2485,Z2485⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),Z5229,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5798,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u84 Z2707 84),Z7484,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4750 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5368,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z5980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2914⟩,⟨⟨Z488,Z4871,Z488,Z488⟩,⟨(R Z1339 u94 94),Z5468,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2284,Z6316,Z2284,Z2284⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4976,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5717 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2541 121),Z6751,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z5285 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,(R Z5824 u109 109),Z1963,Z1963⟩,⟨Z2766,Z7687,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z361 71),Z4792,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5384,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u110 110),Z6052,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4887,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1390 u92 92),Z5488,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6428,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3317⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5019,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1752 100),Z5740,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2599,Z6893,Z2599,Z2599⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1015 84),Z5301,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2012 71),Z5840,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z7851,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4810,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5401,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u99 Z2230 99),Z6152,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3018⟩,⟨⟨(R u28 Z558 28),Z4921,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5507 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2427,Z6512,Z2427,Z2427⟩,Z3359⟩,⟨⟨(R Z783 u32 32),Z5039,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5764 u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2645 99),Z7051,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5203,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5785 u127 127),Z1871,Z1871⟩,⟨Z2693,Z7261,Z2693,Z2693⟩⟩,⟨⟨(R Z296 u69 69),Z4734,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5325,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u100 Z2067 100),Z5866,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R Z2877 u87 87) u127 127)⟩,⟨⟨Z476,Z4859,Z476,Z476⟩,⟨(R u121 Z1271 121),(R Z5430 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2272,Z6260,Z2272,Z2272⟩,(R u28 Z3081 28)⟩,⟨⟨(R Z597 u92 92),(R Z4958 u109 109),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 Z1642 96),Z5579,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2500,Z6680,Z2500,Z2500⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z5264,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5805,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7520,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),Z4774,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨Z1103,(R Z5372 u127 127),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6008,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2926⟩,⟨⟨Z492,(R Z4875 u127 127),Z492,Z492⟩,⟨(R u28 Z1347 28),(R Z5472 u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2291,Z6340,Z2291,Z2291⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z653,Z5006,Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z5727 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6790,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5289 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1974 u110 110),(R Z5828 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2771,Z7730,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z365 71),Z4796,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R Z5389 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4892,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1397 28),Z5492,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,Z3322⟩,⟨⟨(R u7 Z713 7),Z5023,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z5750,Z1756,Z1756⟩,⟨Z2610,Z6898,Z2610,Z2610⟩,Z3566⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,⟨(R (R u84 Z1020 84) u92 92),Z5305,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2019 71),Z5844,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2833⟩,⟨⟨(R u65 Z427 65),Z4816,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5405,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u99 Z2235 99),Z6176,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z563 28),Z4931,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1487,Z5544,Z1487,Z1487⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6528,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3380⟩,⟨⟨Z799,Z5043,Z799,Z799⟩,⟨(R u100 (R u99 Z1848 99) 100),Z5768,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u99 Z2651 99),Z7126,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5212,Z859,Z859⟩,⟨Z1888,(R Z5789 u109 109),Z1888,Z1888⟩,⟨Z2697,Z7290,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z304 7),Z4741,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u69 69),Z5336,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2071,(R Z5871 u127 127),Z2071,Z2071⟩,Z2888⟩,⟨⟨Z480,Z4863,Z480,Z480⟩,⟨(R u121 Z1279 121),Z5458,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2276 100),Z6280,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3118⟩,⟨⟨Z620,Z4962,Z620,Z620⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5709 u109 109),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2504 u110 110),Z6696,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z5270,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,Z5814,Z1928,Z1928⟩,⟨(R (R Z2740 u54 54) u61 61),Z7601,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4778,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,Z5376,Z1118,Z1118⟩,⟨(R u46 Z2141 46),Z6024,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z2930⟩,⟨⟨Z515,(R Z4879 u109 109),Z515,Z515⟩,⟨Z1379,(R Z5480 u127 127),Z1379,Z1379⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z663,(R Z5011 u127 127),Z663,Z663⟩,⟨(R u100 Z1739 100),(R (R Z5731 u109 109) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3861,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z5293,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),(R Z5832 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),Z7816,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4802,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R Z5393 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2216,Z6104,Z2216,Z2216⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z549 28),Z4896,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5496,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2407,Z6464,Z2407,Z2407⟩,Z3333⟩,⟨⟨(R u7 Z720 7),(R Z5031 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 (R u99 Z1792 99) 100),Z5756,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨Z2620,Z6980,Z2620,Z2620⟩,Z3585⟩⟩,⟨⟨⟨Z269,(R Z4221 u109 109),Z269,Z269⟩,⟨Z1025,(R Z5309 u127 127),Z1025,Z1025⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,Z2848⟩,⟨⟨Z436,Z4823,Z436,Z436⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5409,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2245,Z6192,Z2245,Z2245⟩,(R u57 Z3032 57)⟩,⟨⟨Z573,Z4941,Z573,Z573⟩,⟨(R Z1498 u94 94),(R Z5559 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2455 46),Z6588,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3386⟩,⟨⟨(R u96 Z803 96),Z5047,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 (R u99 Z1852 99) 100),Z5772,(R u100 (R u99 Z1852 99) 100),(R u100 (R u99 Z1852 99) 100)⟩,⟨Z2657,Z7169,Z2657,Z2657⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5053 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),Z5777,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2667,Z7188,Z2667,Z2667⟩⟩,⟨⟨Z289,Z4405,Z289,Z289⟩,⟨Z1044,Z5317,Z1044,Z1044⟩,⟨(R Z2055 u36 36),Z5853,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2857⟩,⟨⟨Z459,Z4852,Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5414 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6224,Z2254,Z2254⟩,(R u121 Z3048 121)⟩,⟨⟨Z583,Z4947,Z583,Z583⟩,⟨Z1569,(R (R Z5565 u109 109) u127 127),Z1569,Z1569⟩,⟨Z2463,Z6628,Z2463,Z2463⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R Z885 u20 20),Z5219,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1898,(R (R Z5795 u109 109) u127 127),Z1898,Z1898⟩,⟨(R u100 Z2704 100),Z7393,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z310 7),Z4747,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R Z5365 u109 109),Z1082,Z1082⟩,⟨Z2080,Z5968,Z2080,Z2080⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z485,(R Z4868 u109 109),Z485,Z485⟩,⟨Z1322,(R Z5465 u109 109),Z1322,Z1322⟩,⟨Z2281,Z6300,Z2281,Z2281⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z631,(R Z4971 u109 109),Z631,Z631⟩,⟨(R u65 Z1692 65),Z5714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z5277 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,(R Z5821 u109 109),Z1937,Z1937⟩,⟨Z2758,Z7683,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),Z4789,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R Z5381 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,Z6040,Z2166,Z2166⟩,(R u121 Z2950 121)⟩,⟨⟨Z523,Z4884,Z523,Z523⟩,⟨Z1387,(R Z5485 u109 109),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6404,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,(R u126 Z3304 126)⟩,⟨⟨Z689,Z5016,Z689,Z689⟩,⟨Z1746,Z5736,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z6889,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3545⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3880,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1008 84),Z5298,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),(R (R Z5837 u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z7847,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4807,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5398,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u99 Z2223 99),Z6128,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z555,Z4901,Z555,Z555⟩,⟨Z1464,Z5503,Z1464,Z1464⟩,⟨Z2418,Z6492,Z2418,Z2418⟩,Z3353⟩,⟨⟨Z765,Z5036,Z765,Z765⟩,⟨(R u100 (R u99 Z1799 99) 100),(R Z5761 u109 109),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R Z2637 u35 35),Z7034,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5198,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1863 100),(R Z5782 u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7223,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z293,(R (R Z4645 u109 109) u127 127),Z293,Z293⟩,⟨Z1056,Z5322,Z1056,Z1056⟩,⟨Z2059,Z5860,Z2059,Z2059⟩,(R Z2874 u87 87)⟩,⟨⟨Z470,Z4856,Z470,Z470⟩,⟨(R u121 Z1265 121),(R Z5423 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2269,Z6244,Z2269,Z2269⟩,(R Z3069 u127 127)⟩,⟨⟨Z594,(R Z4951 u127 127),Z594,Z594⟩,⟨(R u96 Z1580 96),Z5573,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2487,Z6668,Z2487,Z2487⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z5231,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1920 u69 69),Z5799,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7485,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u7 Z316 7),Z4768,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5369,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5984,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2920⟩,⟨⟨Z489,Z4872,Z489,Z489⟩,⟨(R (R Z1340 u92 92) u94 94),Z5469,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2285 100),Z6328,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5002,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5718,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2542 121),Z6761,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,⟨Z943,(R Z5286 u109 109),Z943,Z943⟩,⟨Z1966,(R Z5825 u109 109),Z1966,Z1966⟩,⟨Z2767,Z7723,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z362 71),Z4793,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5386,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z6056,Z2186,Z2186⟩,(R u121 Z2954 121)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4888 u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1391 u92 92),Z5489,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6432,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3318⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5020 u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 Z1753 100),Z5741,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2605,Z6895,Z2605,Z2605⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5302 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2013 71),Z5841,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,Z7852,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z421 65),Z4811,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5402 u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u99 Z2232 99),Z6162,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u28 Z560 28),Z4927,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5534 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,Z6516,Z2432,Z2432⟩,Z3372⟩,⟨⟨(R u96 Z796 96),Z5040,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 (R u99 Z1845 99) 100),(R Z5765 u109 109),(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨Z2646,Z7093,Z2646,Z2646⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5204,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z5786,Z1876,Z1876⟩,⟨Z2694,Z7262,Z2694,Z2694⟩⟩,⟨⟨(R Z297 u69 69),Z4735,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1071 u87 87),(R Z5326 u127 127),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u100 Z2068 100),(R Z5868 u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2878⟩,⟨⟨Z477,(R Z4860 u109 109),Z477,Z477⟩,⟨(R u121 Z1274 121),Z5454,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2273 100),Z6264,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z598 u92 92),Z4959,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5580 u127 127),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2501 u110 110),Z6684,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z5266,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7562,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z334,Z4775,Z334,Z334⟩,⟨Z1105,Z5373,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6012,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2927⟩,⟨⟨Z493,(R Z4876 u109 109),Z493,Z493⟩,⟨(R u28 Z1349 28),(R Z5473 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u46 Z2297 46),Z6348,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3231⟩,⟨⟨Z654,Z5008,Z654,Z654⟩,⟨Z1712,(R Z5728 u109 109),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6791,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3519⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z958,(R Z5290 u109 109),Z958,Z958⟩,⟨(R Z1975 u110 110),(R Z5829 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2800 126),Z7731,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4797,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5390 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z6084,Z2196,Z2196⟩,(R u121 Z2958 121)⟩,⟨⟨Z546,(R Z4893 u127 127),Z546,Z546⟩,⟨(R u28 Z1398 28),(R Z5493 u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2402,Z6448,Z2402,Z2402⟩,Z3323⟩,⟨⟨(R u7 Z714 7),Z5026,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R Z5753 u109 109),Z1757,Z1757⟩,⟨Z2611,Z6899,Z2611,Z2611⟩,Z3568⟩⟩,⟨⟨⟨Z259,Z4023,Z259,Z259⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5306 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5845,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z2836⟩,⟨⟨(R u65 Z428 65),(R Z4818 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1222 96),Z5406,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2238,Z6180,Z2238,Z2238⟩,(R u57 Z3029 57)⟩,⟨⟨Z564,Z4933,Z564,Z564⟩,⟨(R Z1495 u94 94),Z5548,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6532,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3382⟩,⟨⟨(R u96 Z800 96),Z5044,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 (R u99 Z1849 99) 100),Z5769,(R u100 (R u99 Z1849 99) 100),(R u100 (R u99 Z1849 99) 100)⟩,⟨Z2652,Z7158,Z2652,Z2652⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5214 u109 109),Z864,Z864⟩,⟨Z1893,(R Z5790 u109 109),Z1893,Z1893⟩,⟨(R u100 Z2698 100),Z7291,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4743 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5338,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2072,(R Z5872 u127 127),Z2072,Z2072⟩,Z2897⟩,⟨⟨Z481,Z4864,Z481,Z481⟩,⟨(R u121 Z1280 121),Z5459,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2277 100),Z6284,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R Z3119 u92 92)⟩,⟨⟨Z621,Z4963,Z621,Z621⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5710,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R Z2506 u110 110),Z6700,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z5271,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u46 Z1929 46),(R Z5817 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7628,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4780,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,Z5377,Z1121,Z1121⟩,⟨Z2145,Z6028,Z2145,Z2145⟩,(R u57 Z2939 57)⟩,⟨⟨Z517,(R Z4880 u109 109),Z517,Z517⟩,⟨Z1381,(R Z5481 u109 109),Z1381,Z1381⟩,⟨Z2313,Z6380,Z2313,Z2313⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u46 Z670 46),Z5012,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u100 Z1740 100),Z5732,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3862,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1000 84),Z5294,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1986 7),(R Z5833 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z7839,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4803,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5394 u109 109),Z1182,Z1182⟩,⟨(R u99 Z2217 99),Z6108,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u121 Z2962 121)⟩,⟨⟨Z551,(R Z4897 u127 127),Z551,Z551⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5497,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z2409,Z6472,Z2409,Z2409⟩,Z3335⟩,⟨⟨(R u7 Z722 7),(R Z5032 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 (R u99 Z1793 99) 100),Z5757,(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨Z2626,Z6990,Z2626,Z2626⟩,Z3586⟩⟩,⟨⟨⟨Z270,(R Z4249 u127 127),Z270,Z270⟩,⟨Z1027,Z5310,Z1027,Z1027⟩,⟨Z2044,(R Z5849 u127 127),Z2044,Z2044⟩,Z2850⟩,⟨⟨Z440,Z4824,Z440,Z440⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5410,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2246,Z6200,Z2246,Z2246⟩,(R u57 Z3033 57)⟩,⟨⟨Z574,Z4942,Z574,Z574⟩,⟨Z1499,(R Z5561 u109 109),Z1499,Z1499⟩,⟨(R u46 Z2456 46),Z6592,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3388⟩,⟨⟨(R u96 Z804 96),Z5048,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 (R u99 Z1853 99) 100),(R Z5773 u127 127),(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨(R u99 Z2658 99),Z7170,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34378 ok34378)
