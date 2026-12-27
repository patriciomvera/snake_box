import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s18857 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918839885153534016) (lf 90117) (lf 90117)) (lf 819750800901554310) (lf 14698569875) (lf 3506557)) (node (node (lf 81000834017446539126980612) (lf 5682263784414951669772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 105564995944592) (lf 7449976881) (lf 102260219002891)) (node (node (lf 10403111059) (lf 7305631311597431685142) (lf 10403111059) (lf 10403111059)) (lf 106115691405471) (lf 3326223) (lf 837764092583575592)) (node (node (lf 1279038238836817932) (lf 7305766433879904206896) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14698520779) (lf 3227973) (lf 100060390408244))) (node (node (node (lf 1335431) (lf 119854821277786) (lf 1335431) (lf 1335431)) (lf 26941055131661) (lf 1558297154224275530) (lf 837755296490422283)) (node (node (lf 647199) (lf 7305604284502109274124) (lf 647199) (lf 647199)) (lf 34638307581975) (lf 958549) (lf 8053751819)) (node (node (lf 1252017190627065862) (lf 720660607338283034) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 106115691389089) (lf 3440925) (lf 100060390408232)) (node (node (lf 4228112407) (lf 936859778536783940) (lf 4228112407) (lf 4228112407)) (lf 121509793849485) (lf 3211601) (lf 105561169854516))) (node (node (node (lf 10000375941) (lf 7305586267904576503816) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 53332690034719) (lf 94561490010123)) (node (node (lf 1695919) (lf 891789696731480076) (lf 1695919) (lf 1695919)) (lf 12886417590) (lf 210014640521278) (lf 837755296490618908)) (node (node (lf 1515669) (lf 101165807730720) (lf 1515669) (lf 1515669)) (lf 13624729795) (lf 3244331) (lf 8053751848)) (node (lf 53330676293661) (lf 14027448523) (lf 3244383) (lf 837769594302578742))) (node (node (node (lf 79791760605864921497911300) (lf 828759097586614280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 1630375) (lf 4832264203)) (node (node (lf 14026940557) (lf 828753600833699860) (lf 14026940557) (lf 14026940557)) (lf 12953559227) (lf 3211529) (lf 8043618171436002656284)) (node (node (lf 120409073885339) (lf 101166210383910) (lf 120409073885339) (lf 120409073885339)) (lf 1630403) (lf 3522871) (lf 837764095133827116)) (node (lf 1368227) (lf 5436448841) (lf 3391859) (lf 864793388674187322)))) (node (node (node (node (lf 155659) (lf 981890278326222912) (lf 155659) (lf 155659)) (lf 1400875) (lf 1827027) (lf 3408255)) (node (node (lf 112711552868493) (lf 6493920523659648335884) (lf 112711552868493) (lf 112711552868493)) (lf 3557187619) (lf 202317522370608) (lf 102262634921995)) (node (node (lf 7748434236364146507923) (lf 7305703369191469744150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864796144299327662) (lf 3211543) (lf 981879282806915112)) (node (node (lf 8117414157133615939732) (lf 7674737344151785357360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1679437) (lf 3227975) (lf 864793387331960884))) (node (node (node (lf 1335443) (lf 5682227753418909384712) (lf 1335443) (lf 1335443)) (lf 11068532859376786292748) (lf 122610245066955) (lf 85768349646855)) (node (node (lf 1187975) (lf 7305631306099873546252) (lf 1187975) (lf 1187975)) (lf 105015777091763) (lf 974903) (lf 8053850123)) (node (node (lf 1237139) (lf 101165405077530) (lf 1237139) (lf 1237139)) (lf 106115557105825) (lf 3211553) (lf 918836583665713192)) (node (lf 10805829783) (lf 120960239378572) (lf 3375445) (lf 981896874993221684))) (node (node (node (lf 73735) (lf 7305604282303086018568) (lf 73735) (lf 73735)) (lf 4228243499) (lf 6376087583) (lf 918828887084204043)) (node (node (lf 2214731789) (lf 8781541968785162420236) (lf 2214731789) (lf 2214731789)) (lf 1414164371814629402) (lf 3195139) (lf 85768349843484)) (node (node (lf 1515657) (lf 7305766425083811184672) (lf 1515657) (lf 1515657)) (lf 46734143692867) (lf 3457325) (lf 918828887084269612)) (node (lf 10625756967207516225564) (lf 13893198023) (lf 3375457) (lf 918834384642572342))) (node (node (node (lf 106507) (lf 101164197117960) (lf 106507) (lf 106507)) (lf 26941189365801) (lf 1949898) (lf 119856096297012)) (node (node (lf 11879587985) (lf 101165002424340) (lf 11879587985) (lf 11879587985)) (lf 12953559197) (lf 3326217) (lf 864776895999770652)) (node (node (lf 6862900449933387776138) (lf 999900283486847014) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 44535120437257) (lf 3522875) (lf 8043645201829859950636)) (node (lf 12013854883) (lf 14027440332) (lf 3424633) (lf 918836584202731578)))) (node (node (node (node (lf 548883) (lf 8053751880) (lf 548883) (lf 548883)) (lf 11745468587) (lf 1826967) (lf 3539327)) (node (node (lf 6346382602072256233604) (lf 7305577262904345001996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12282388627) (lf 958547) (lf 105561169854475)) (node (node (lf 46731190509573) (lf 936849887629803542) (lf 46731190509573) (lf 46731190509573)) (lf 860289795624386718) (lf 3326231) (lf 102258474123304)) (node (node (lf 1302559) (lf 936857586492899398) (lf 1302559) (lf 1302559)) (lf 42336231399437) (lf 3457353) (lf 981886979388424244))) (node (node (node (lf 872488965) (lf 7305541231908302716936) (lf 872488965) (lf 872488965)) (lf 97318390292621) (lf 999920078253801626) (lf 85769960259595)) (node (node (lf 1302667) (lf 7674593209172499939340) (lf 1302667) (lf 1302667)) (lf 101717107859607) (lf 25502318700) (lf 85766739132444)) (node (node (lf 1237141) (lf 936833390257668122) (lf 1237141) (lf 1237141)) (lf 7121298999747529801888) (lf 3162407) (lf 105558753935400)) (node (lf 12819095707) (lf 6376005711) (lf 3539285) (lf 6443139124))) (node (node (node (lf 1122439) (lf 7305631303900850290696) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 122610177917086) (lf 94566053412875)) (node (node (lf 3288473609) (lf 828747003763834900) (lf 3288473609) (lf 3288473609)) (lf 105015911276715) (lf 3350935) (lf 819740898920677404)) (node (node (lf 85231410240267290920763402) (lf 999887084515262496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 11953832472922519257092) (lf 3375413) (lf 819749695013699628)) (node (lf 106113677910173) (lf 16040714439) (lf 3514795) (lf 8043699250522946633782))) (node (node (node (lf 1155211) (lf 855758700554993672) (lf 1155211) (lf 1155211)) (lf 4362477609) (lf 893005) (lf 837769590141796363)) (node (node (lf 1204243) (lf 891794094777991188) (lf 1204243) (lf 1204243)) (lf 4362592315) (lf 3260685) (lf 85769960620060)) (node (node (lf 8043618172539877081226) (lf 7674737338654227218470) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12175202411205714526218) (lf 3408193) (lf 918828890037256236)) (node (lf 11544051844) (lf 14027440272) (lf 3539321) (lf 981886979388637242)))) (node (node (node (node (lf 1138821) (lf 981896877006602316) (lf 1138821) (lf 1138821)) (lf 12550791339) (lf 14966907031) (lf 85771235426332)) (node (node (lf 385041) (lf 8781316788803793485836) (lf 385041) (lf 385041)) (lf 169332575739954) (lf 13651122103079349665842) (lf 112155823800331)) (node (node (lf 10537312403) (lf 1071939182068793366) (lf 10537312403) (lf 10537312403)) (lf 175926223028256) (lf 3293467) (lf 119852807651368)) (node (node (lf 6375612447) (lf 7453376422963449479230) (lf 6375612447) (lf 6375612447)) (lf 12249124497688531386380) (lf 3391821) (lf 918839882200645684))) (node (node (node (lf 4630618117) (lf 666607516205088776) (lf 4630618117) (lf 4630618117)) (lf 12684992653) (lf 14832738461) (lf 9060286504)) (node (node (lf 1433735) (lf 7674638245168773726220) (lf 1433735) (lf 1433735)) (lf 828762948696850582) (lf 17181671612) (lf 85769960357916)) (node (node (lf 1237129) (lf 7305676353091263610912) (lf 1237129) (lf 1237129)) (lf 4765294659) (lf 3424553) (lf 5637734440)) (node (lf 8191210140627843104918) (lf 7449731147) (lf 3490139) (lf 8053850164))) (node (node (node (lf 1122313) (lf 7305658325498614562824) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 1585320401457250336) (lf 102258474123275)) (node (node (lf 5436219409) (lf 720657308803399700) (lf 5436219409) (lf 5436219409)) (lf 855787295844221098) (lf 3514795) (lf 819740902141902876)) (node (node (lf 102815008792731) (lf 8781587015776552484896) (lf 102815008792731) (lf 102815008792731)) (lf 12027628456416746422278) (lf 3506485) (lf 819749698234925100)) (node (lf 106113677893777) (lf 53331750412361) (lf 3441009) (lf 100062001266742))) (node (node (node (lf 1155085) (lf 7674737322161552801800) (lf 1155085) (lf 1155085)) (lf 864788446912544912) (lf 909391) (lf 100064618807350)) (node (node (lf 5570224147) (lf 8781541973183208931348) (lf 5570224147) (lf 5570224147)) (lf 4228341815) (lf 3211535) (lf 981870487116922908)) (node (node (lf 15944730714125) (lf 101166881472560) (lf 15944730714125) (lf 15944730714125)) (lf 120410416455883) (lf 3522881) (lf 981879284820557868)) (node (lf 88858040197222780681601030) (lf 1794259) (lf 3391869) (lf 102262635233338))))) (node (node (node (node (node (lf 155653) (lf 981890277923520576) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 1531287650685304900) (lf 3539325)) (node (node (lf 95117487743109) (lf 5903624713299868942348) (lf 95117487743109) (lf 95117487743109)) (lf 1466419) (lf 7449747505) (lf 981886979388424199)) (node (node (lf 14161207443) (lf 828753600967917590) (lf 14161207443) (lf 14161207443)) (lf 105015911309487) (lf 3178773) (lf 94562832187432)) (node (node (lf 121506572230797) (lf 891809487940780080) (lf 121506572230797) (lf 121506572230797)) (lf 14698537163) (lf 3342661) (lf 981884780365135924))) (node (node (node (lf 1597575) (lf 666609718516678668) (lf 1597575) (lf 1597575)) (lf 1351106279510458380) (lf 1558297154224275482) (lf 837755301926486044)) (node (node (lf 647215) (lf 7674539165976971395084) (lf 647215) (lf 647215)) (lf 11437512784544503578662) (lf 958517) (lf 119854821228555)) (node (node (lf 1252030384766599174) (lf 7305631313796454940698) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 141300197744825) (lf 3490077) (lf 981884780365135912)) (node (lf 6375596055) (lf 120960239378634) (lf 3244369) (lf 112155286896692))) (node (node (node (lf 1155205) (lf 7674521149379438624776) (lf 1155205) (lf 1155205)) (lf 4228259887) (lf 6510338127) (lf 819749693805658123)) (node (node (lf 7600842271574581133446) (lf 936825693676273676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1531963) (lf 210014103650366) (lf 864776894657495068)) (node (node (lf 12416458889) (lf 891813892027105312) (lf 12416458889) (lf 12416458889)) (lf 14161633475) (lf 3309867) (lf 119853210615848)) (node (lf 53330676293649) (lf 14027448519) (lf 3277151) (lf 864791189650931766))) (node (node (node (lf 9740205152083120300038) (lf 792708305771692040) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16040452263) (lf 16040648871) (lf 112155286732811)) (node (node (lf 10805715081) (lf 7010555462912068419604) (lf 10805715081) (lf 10805715081)) (lf 12685107373) (lf 3227913) (lf 837755299040804892)) (node (node (lf 120407194820755) (lf 891813892429758502) (lf 120407194820755) (lf 120407194820755)) (lf 44535120453701) (lf 3359035) (lf 837764096744439852)) (node (lf 1400995) (lf 6510223437) (lf 3252619) (lf 8043645209526441345082)))) (node (node (node (node (lf 286731) (lf 981890279936835648) (lf 286731) (lf 286731)) (lf 90067113590792198824411146) (lf 1728711) (lf 3441023)) (node (node (lf 112710479093893) (lf 828743704692031500) (lf 112710479093893) (lf 112710479093893)) (lf 3959873587) (lf 1657385143260282928) (lf 105562176553024)) (node (node (lf 1220629) (lf 7674638250666331865110) (lf 1220629) (lf 1220629)) (lf 864796144299327646) (lf 3227927) (lf 94564442800168)) (node (node (lf 8117414157133615939724) (lf 108863999754308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 44535388921925) (lf 3260743) (lf 102259413696564))) (node (node (node (lf 1597587) (lf 5903588682303826657288) (lf 1597587) (lf 1597587)) (lf 1351139264859291660) (lf 122610245001371) (lf 85770967449628)) (node (node (lf 1302673) (lf 7674566187574735667212) (lf 1302673) (lf 1302673)) (lf 101717107957927) (lf 206716307161204) (lf 774704900767809564)) (node (node (lf 1302679) (lf 891813891624452122) (lf 1302679) (lf 1302679)) (lf 106115288670369) (lf 3244321) (lf 102260219002920)) (node (lf 12819112095) (lf 1695823) (lf 3391829) (lf 112156629106740))) (node (node (node (lf 188423) (lf 7674539163777948139528) (lf 188423) (lf 188423)) (lf 7449468971) (lf 12913153249393756454942) (lf 94563637493771)) (node (node (lf 3288473613) (lf 8781587004781436207116) (lf 3288473613) (lf 3288473613)) (lf 1414164371814563866) (lf 3227907) (lf 85769960456220)) (node (node (lf 828750302433935496) (lf 7674701306558673305632) (lf 828750302433935496) (lf 828750302433935496)) (lf 46734412161093) (lf 3506477) (lf 981879282806980652)) (node (lf 10625756967207516225552) (lf 14966972619) (lf 3408225) (lf 100061195862070))) (node (node (node (lf 221195) (lf 891813890416492552) (lf 221195) (lf 221195)) (lf 35737416605737) (lf 1949866) (lf 9328918580)) (node (node (lf 14027071633) (lf 891813891221798932) (lf 14027071633) (lf 14027071633)) (lf 12684992669) (lf 3178765) (lf 8043645193033766928412)) (node (node (lf 8043492070650799079562) (lf 1071957877524906022) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1477224663142154248) (lf 3309887) (lf 864785694508711980)) (node (lf 12013887651) (lf 114912791199888) (lf 3449251) (lf 8043699252721969889338)))) (node (node (node (node (lf 548899) (lf 119854821228616) (lf 548899) (lf 548899)) (lf 11611234467) (lf 1630359) (lf 9060024331)) (node (node (lf 7526974222789667537028) (lf 7453151215494289850380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12550824099) (lf 974931) (lf 6443040775)) (node (node (lf 46732801187861) (lf 1071957876451164182) (lf 46732801187861) (lf 46732801187861)) (lf 1581121) (lf 3195163) (lf 105557411659816)) (node (node (lf 2214846491) (lf 1071965575314260038) (lf 2214846491) (lf 2214846491)) (lf 59928551710733) (lf 3195211) (lf 102261024309300))) (node (node (node (lf 1409359877) (lf 7674476113383164837896) (lf 1409359877) (lf 1409359877)) (lf 12684992683) (lf 990912328639266970) (lf 85771236081692)) (node (node (lf 1433739) (lf 7010555458514021908492) (lf 1433739) (lf 1433739)) (lf 105015642841255) (lf 2105565) (lf 918820090991149084)) (node (node (lf 12416458903) (lf 7674737332057157451802) (lf 12416458903) (lf 12416458903)) (lf 9445602264933595480224) (lf 3227943) (lf 981890277923356712)) (node (lf 14966579355) (lf 7449747535) (lf 3359067) (lf 8053751860))) (node (node (node (lf 1237127) (lf 7674566185375712411656) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 53332689952801) (lf 94567329103916)) (node (node (lf 5435957257) (lf 693635711039127572) (lf 5435957257) (lf 5435957257)) (lf 105015911276699) (lf 3416479) (lf 819740899725983772)) (node (node (lf 85232590831888008332066826) (lf 1071944679626932256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 11953868501719538221060) (lf 3391797) (lf 7527091331768779194412)) (node (lf 12953329823) (lf 16040845519) (lf 3285391) (lf 918834385984782390))) (node (node (node (lf 1269899) (lf 7305766411889671651336) (lf 1269899) (lf 1269899)) (lf 3288670225) (lf 892973) (lf 864791188308672523)) (node (node (lf 1543675923) (lf 936830091722784788) (lf 1543675923) (lf 1543675923)) (lf 4362592311) (lf 3293453) (lf 918820091528314908)) (node (node (lf 1286173) (lf 7305703380186586021930) (lf 1286173) (lf 1286173)) (lf 12175256455500821782538) (lf 3440961) (lf 981879282807242796)) (node (lf 1368103) (lf 14027423888) (lf 3187075) (lf 102261024522298)))) (node (node (node (node (lf 1204357) (lf 112158239883340) (lf 1204357) (lf 1204357)) (lf 12550758563) (lf 122059885166742) (lf 774704900767711243)) (node (node (lf 647185) (lf 6493929530858903093260) (lf 647185) (lf 647185)) (lf 1387172460461703188) (lf 1728691) (lf 981896874993221643)) (node (node (lf 10537312389) (lf 7674737329858134196246) (lf 10537312389) (lf 10537312389)) (lf 175926222913568) (lf 3326235) (lf 6442876968)) (node (node (lf 2080595991) (lf 7674737351848366751806) (lf 2080595991) (lf 2080595991)) (lf 12249124497688531337228) (lf 3457357) (lf 105558753935412))) (node (node (node (lf 4630683653) (lf 7305577260705321746440) (lf 4630683653) (lf 4630683653)) (lf 846773498580123788) (lf 1826911) (lf 5637472267)) (node (node (lf 1695879) (lf 101164465553420) (lf 1695879) (lf 1695879)) (lf 855785096552431766) (lf 7449862207) (lf 8043555121041219354652)) (node (node (lf 1515671) (lf 7010555469509138186272) (lf 1515671) (lf 1515671)) (lf 5033730115) (lf 3457321) (lf 8053653544)) (node (lf 1318945) (lf 6375989319) (lf 3539291) (lf 837769591886659638))) (node (node (node (lf 40134925950981) (lf 7674593206973476683784) (lf 40134925950981) (lf 40134925950981)) (lf 11745452199) (lf 193520556703776) (lf 102263909990452)) (node (node (lf 9731940489) (lf 7305631310497920057364) (lf 9731940489) (lf 9731940489)) (lf 855787295844221082) (lf 3547567) (lf 7084387479601361141788)) (node (node (lf 120407194837147) (lf 828755801064947750) (lf 120407194837147) (lf 120407194837147)) (lf 1468216364308684806) (lf 3522869) (lf 837764093523214380)) (node (lf 864779649745649808) (lf 5436465225) (lf 3457393) (lf 100063611879478))) (node (node (node (lf 42334217805837) (lf 8191291192222633558024) (lf 42334217805837) (lf 42334217805837)) (lf 105564995961004) (lf 909359) (lf 100063611633675)) (node (node (lf 10403094675) (lf 7674755343157132083220) (lf 10403094675) (lf 10403094675)) (lf 96111964126363120197550110) (lf 3244303) (lf 981870488727535644)) (node (node (lf 18143888187405) (lf 891813893100847152) (lf 18143888187405) (lf 18143888187405)) (lf 13893214411) (lf 3547567) (lf 94566053838892)) (node (lf 10846892702916925472774) (lf 1728707) (lf 3416479) (lf 105561169920064))))) (node (node (node (node (node (lf 286725) (lf 105559559405632) (lf 286725) (lf 286725)) (lf 162730942472230) (lf 1531287650685304852) (lf 3359103)) (node (node (lf 95118293082253) (lf 6124985642184786214924) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 7315529777) (lf 981886979388424203)) (node (node (lf 12013756563) (lf 7010555464011580047382) (lf 12013756563) (lf 12013756563)) (lf 105015911309471) (lf 3195157) (lf 918828887084204072)) (node (node (lf 6936696433977169445004) (lf 936845484885573680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 14698504387) (lf 3162439) (lf 100062001020980))) (node (node (node (lf 1204363) (lf 855771897982861344) (lf 1204363) (lf 1204363)) (lf 1351139265060642858) (lf 1558297154224209946) (lf 85770967253020)) (node (node (lf 81605370723245044590002182) (lf 6493974566855176880140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11437512784544503578646) (lf 991351) (lf 119856096542810)) (node (node (lf 1252030385236402182) (lf 7674566195271317061658) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 106115691323553) (lf 3522845) (lf 100062001020968)) (node (lf 6375858207) (lf 114362968260748) (lf 3260753) (lf 6443040820))) (node (node (node (lf 1220741) (lf 5903651732698609958920) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 6510338079) (lf 837764092583575563)) (node (node (lf 1187857) (lf 1071933684510654476) (lf 1187857) (lf 1187857)) (lf 34638576050203) (lf 2105536) (lf 918820090991247388)) (node (node (lf 1319049) (lf 936849888300892192) (lf 1319049) (lf 1319049)) (lf 115462278529219) (lf 3391789) (lf 119854821228584)) (node (lf 10625612834976808796176) (lf 14966989007) (lf 3318163) (lf 8043645207327418089526))) (node (node (node (lf 79174032212100) (lf 7305703361494888349704) (lf 79174032212100) (lf 79174032212100)) (lf 16040583343) (lf 15973531814) (lf 5637570571)) (node (node (lf 11879456905) (lf 792714902841458708) (lf 11879456905) (lf 11879456905)) (lf 12685107357) (lf 3260681) (lf 837755300651417628)) (node (node (lf 120409073901723) (lf 909828290939273254) (lf 120409073901723) (lf 120409073901723)) (lf 40136939708425) (lf 3391803) (lf 864785691287486508)) (node (lf 1466531) (lf 6510223433) (lf 3375481) (lf 864793391090106426)))) (node (node (node (node (lf 548875) (lf 105561170116672) (lf 548875) (lf 548875)) (lf 10994466657705893576714) (lf 1728663) (lf 3473791)) (node (node (lf 112711552835717) (lf 7010429357724455305228) (lf 112711552835717) (lf 112711552835717)) (lf 12550856883) (lf 202317522141232) (lf 918839882200645643)) (node (node (lf 46731190509587) (lf 101165136642070) (lf 46731190509587) (lf 46731190509587)) (lf 864796144299262110) (lf 3277079) (lf 94566053412904)) (node (node (lf 8117414155484147122316) (lf 114361557975108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 44535388921869) (lf 3293511) (lf 918836583665713204))) (node (node (node (lf 1597603) (lf 828739306377019400) (lf 1597603) (lf 1597603)) (lf 1351139265060642828) (lf 999920078253867210) (lf 85769960259591)) (node (node (lf 1433745) (lf 8781370831999322030092) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 206716307161204) (lf 85765396955164)) (node (node (lf 1499287) (lf 999900282681540634) (lf 1499287) (lf 1499287)) (lf 141300197695665) (lf 3277089) (lf 981886979388424232)) (node (lf 14966595743) (lf 5436465227) (lf 3424597) (lf 112158239719476))) (node (node (node (lf 319495) (lf 828750301493461000) (lf 319495) (lf 319495)) (lf 4228243495) (lf 14967070927) (lf 981879282806915079)) (node (node (lf 5435957261) (lf 6493929535256949604372) (lf 5435957261) (lf 5435957261)) (lf 1414162721943142426) (lf 3252619) (lf 6863008536317934354460)) (node (node (lf 1269787) (lf 891800691847757856) (lf 1269787) (lf 1269787)) (lf 42336097181701) (lf 3522861) (lf 94564442865708)) (node (lf 10625756967207516209168) (lf 16040714443) (lf 3440993) (lf 100063611781174))) (node (node (node (lf 352267) (lf 936849886690279432) (lf 352267) (lf 352267)) (lf 3288703017) (lf 1654954) (lf 8053489675)) (node (node (lf 14027202705) (lf 909828289731313684) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 3195149) (lf 864776896805077020)) (node (node (lf 8043618172539944263818) (lf 891803990382641190) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1663051) (lf 3350935) (lf 94566053642284)) (node (lf 1417379) (lf 114912791199888) (lf 3473785) (lf 918836585008037946)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053850184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12550774955) (lf 14967005383) (lf 105562176487435)) (node (node (lf 7527046280383705464964) (lf 7674512144379207122956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12550824083) (lf 974899) (lf 9060679752)) (node (node (lf 46732801122309) (lf 891795194289618966) (lf 46732801122309) (lf 46732801122309)) (lf 35738356162593) (lf 3244315) (lf 4832264232)) (node (node (lf 2214846487) (lf 891817184522174526) (lf 2214846487) (lf 2214846487)) (lf 44535388872717) (lf 3244363) (lf 102262634922036))) (node (node (node (lf 4630585349) (lf 5682263782215928414216) (lf 4630585349) (lf 4630585349)) (lf 11611234445) (lf 14832853197) (lf 3489988619)) (node (node (lf 1695883) (lf 792710504794947596) (lf 1695883) (lf 1695883)) (lf 855785096552530086) (lf 2105533) (lf 981870486713860124)) (node (node (lf 1319063) (lf 828753601639006240) (lf 1319063) (lf 1319063)) (lf 9445602264933327044768) (lf 3260711) (lf 105561169854504)) (node (lf 12819095703) (lf 5302214727) (lf 3391835) (lf 119853210615860))) (node (node (node (lf 1368199) (lf 828753600028393480) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 193520556818512) (lf 100059182432267)) (node (node (lf 3288604689) (lf 7305604288900155785236) (lf 3288604689) (lf 3288604689)) (lf 105015911211163) (lf 3449251) (lf 8043600157037493141532)) (node (node (lf 85232590957989897410068490) (lf 7674737335355692335136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1630279) (lf 3424565) (lf 819749695819005996)) (node (lf 10805813393) (lf 1712209) (lf 3375473) (lf 918834387595395126))) (node (node (node (lf 1400971) (lf 7674701293364533772296) (lf 1400971) (lf 1400971)) (lf 91880723694654925561987088) (lf 7315497005) (lf 100064618414134)) (node (node (lf 1812111379) (lf 1071938082557165588) (lf 1812111379) (lf 1812111379)) (lf 4362592287) (lf 3326221) (lf 918820093944234012)) (node (node (lf 18143888236565) (lf 7453376411968333201450) (lf 18143888236565) (lf 18143888236565)) (lf 12175256455500754599946) (lf 3473729) (lf 94564443127852)) (node (lf 30239321546787) (lf 1728595) (lf 3219847) (lf 102262635135034)))) (node (node (node (node (lf 1597573) (lf 119854821228628) (lf 1597573) (lf 1597573)) (lf 6862972516324592599178) (lf 1794139) (lf 819740897712504843)) (node (node (lf 253963) (lf 8781325796003048243212) (lf 253963) (lf 253963)) (lf 169332575739924) (lf 1720498) (lf 112159246712908)) (node (node (lf 85771907383428) (lf 8781541974282720559126) (lf 85771907383428) (lf 85771907383428)) (lf 106115691421881) (lf 3375389) (lf 8053489704)) (node (node (lf 4228112411) (lf 999907975236206660) (lf 4228112411) (lf 4228112411)) (lf 121510062301387) (lf 3490125) (lf 981890277923356724))) (node (node (node (lf 9463472261) (lf 7674512142180183867400) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 53332690034767) (lf 9328918568)) (node (node (lf 1433759) (lf 891813890684928012) (lf 1433759) (lf 1433759)) (lf 855784546461073558) (lf 210014640652382) (lf 774704905868115996)) (node (node (lf 1319061) (lf 792721499911225376) (lf 1319061) (lf 1319061)) (lf 6644342851) (lf 3162411) (lf 112156629106728)) (node (lf 53330676293663) (lf 7449731143) (lf 3162463) (lf 8043618185729653817398))) (node (node (node (lf 9740061023700435124228) (lf 7305676339897124077576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226795) (lf 1958087) (lf 105557411659787)) (node (node (lf 10805715085) (lf 7674566191972782178324) (lf 10805715085) (lf 10805715085)) (lf 855787295844155546) (lf 3383707) (lf 7527109337371195686940)) (node (node (lf 102814874558611) (lf 828759099599880230) (lf 102814874558611) (lf 102814874558611)) (lf 1468216364241534982) (lf 3359031) (lf 7527109346167288709164)) (node (lf 2886000675) (lf 6510223439) (lf 3482023) (lf 981884782378696758))) (node (node (node (lf 80999653353768227677749252) (lf 8781587002582412951560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 97318457409680) (lf 1958095) (lf 864793387331960843)) (node (node (lf 12013707411) (lf 8781587009179482718228) (lf 12013707411) (lf 12013707411)) (lf 106115691405495) (lf 3260687) (lf 85769960816668)) (node (node (lf 1279039888305635348) (lf 936849889374634032) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 120410282221763) (lf 3178821) (lf 837769590141796404)) (node (lf 10846928735012479320070) (lf 1728659) (lf 3441021) (lf 918839882737614912))))) (node (node (node (node (node (lf 548869) (lf 105561170018368) (lf 548869) (lf 548869)) (lf 162730942472200) (lf 1531287650685190164) (lf 3383707)) (node (node (lf 112710479126669) (lf 6272559594774731063308) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 202317522370640) (lf 102262634921991)) (node (node (lf 14161240211) (lf 792716002353086486) (lf 14161240211) (lf 14161240211)) (lf 7084410014100092207262) (lf 3162391) (lf 94563637493800)) (node (node (lf 8117288054694580748428) (lf 7453376415266868084784) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8043708269824413548682) (lf 3211591) (lf 100063611633716))) (node (node (node (lf 1335435) (lf 5460866824533992112136) (lf 1335435) (lf 1335435)) (lf 11068532859376786292748) (lf 1558295504352788506) (lf 85770967351324)) (node (node (lf 1187979) (lf 720652910756888588) (lf 1187979) (lf 1187979)) (lf 11437512780695877238806) (lf 8121147447) (lf 9060679776)) (node (node (lf 10256632915856606773254) (lf 828753601236353050) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106115557171377) (lf 3178785) (lf 100063611633704)) (node (lf 10805829787) (lf 120960038027404) (lf 3342673) (lf 8053653556))) (node (node (node (lf 1105927) (lf 828747002958528520) (lf 1105927) (lf 1105927)) (lf 3154468903) (lf 6376087631) (lf 864785690750451723)) (node (node (lf 1140957193) (lf 7674737324360576057356) (lf 1140957193) (lf 1140957193)) (lf 1414164371814629418) (lf 3187075) (lf 981870486713958428)) (node (node (lf 1515681) (lf 855771894694527008) (lf 1515681) (lf 1515681)) (lf 42336097181763) (lf 3440941) (lf 94562832252972)) (node (lf 10625756950164884652048) (lf 16040730831) (lf 3342687) (lf 864791192066850870))) (node (node (node (lf 1138699) (lf 7674638242969750470664) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 16040681643) (lf 119852807651339)) (node (node (lf 14026940553) (lf 7305703368091958116372) (lf 14026940553) (lf 14026940553)) (lf 12953559213) (lf 3293449) (lf 7527136358968959959068)) (node (node (lf 120409073868947) (lf 936849888703545382) (lf 120409073868947) (lf 120409073868947)) (lf 44535120453641) (lf 3440955) (lf 864785692092792876)) (node (lf 11476983971) (lf 101553310987325458780586000) (lf 3408249) (lf 102262635036730)))) (node (node (node (node (lf 286739) (lf 112158239719496) (lf 286739) (lf 286739)) (lf 10994520702000933650442) (lf 1827015) (lf 3506559)) (node (node (lf 112711552966797) (lf 666609715228344332) (lf 112711552966797) (lf 112711552966797)) (lf 12282388643) (lf 202317387923504) (lf 105562445086784)) (node (node (lf 46732801122323) (lf 891813891356016662) (lf 46732801122323) (lf 46732801122323)) (lf 864796144030826654) (lf 3293463) (lf 100059182432296)) (node (node (lf 8117414157133615890572) (lf 130854232637508) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 59928551710789) (lf 3342663) (lf 102260219002932))) (node (node (node (lf 7158066364012550996100) (lf 630578719186059272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879686315) (lf 999920078253867162) (lf 85770967646236)) (node (node (lf 1695889) (lf 828753600296828940) (lf 1695889) (lf 1695889)) (lf 105015777091735) (lf 206716307161204) (lf 837755296490520604)) (node (node (lf 12416376981) (lf 891797393312874522) (lf 12416376981) (lf 12416376981)) (lf 141300197630113) (lf 3326241) (lf 102262634922024)) (node (lf 10671579287) (lf 5436465223) (lf 3490133) (lf 119852807913524))) (node (node (node (lf 581639) (lf 720650711733633032) (lf 581639) (lf 581639)) (lf 7449468967) (lf 14967070879) (lf 981879282806915083)) (node (node (lf 2214731785) (lf 828744804740546580) (lf 2214731785) (lf 2214731785)) (lf 11584834533905444192282) (lf 3318163) (lf 7084369465202851627036)) (node (node (lf 50031738724379) (lf 936836688792551456) (lf 50031738724379) (lf 50031738724379)) (lf 46734143692805) (lf 3309873) (lf 94566053478444)) (node (lf 10805829789) (lf 14966972615) (lf 3490145) (lf 918834385179476022))) (node (node (node (lf 614411) (lf 1071957875511640072) (lf 614411) (lf 614411)) (lf 4362477613) (lf 15973564586) (lf 9329115188)) (node (node (lf 7674638256168252833928) (lf 936849887495585812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244535) (lf 3244301) (lf 864776898415689756)) (node (node (lf 8043618171440365453450) (lf 936839987327434790) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 99739700883462732043010058) (lf 3375425) (lf 8043699245025388494892)) (node (lf 1417349) (lf 114912791199888) (lf 3506553) (lf 918836586618650682)))) (node (node (node (node (lf 1106053) (lf 112158239785036) (lf 1106053) (lf 1106053)) (lf 11745452195) (lf 14967005335) (lf 9060483083)) (node (node (lf 253969) (lf 8191020978444014092300) (lf 253969) (lf 253969)) (lf 837769598262853778) (lf 679987) (lf 9329115208)) (node (node (lf 10182981046450943836164) (lf 936831191234412566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 175926223028272) (lf 3277083) (lf 112155286732840)) (node (node (lf 4228128799) (lf 936853181466968126) (lf 4228128799) (lf 4228128799)) (lf 12249124497688531386436) (lf 3342667) (lf 105557948629044))) (node (node (node (lf 1409392645) (lf 5903624711100845686792) (lf 1409392645) (lf 1409392645)) (lf 11879686285) (lf 14832853149) (lf 102258474024971)) (node (node (lf 1302663) (lf 7305703363693911605260) (lf 1302663) (lf 1302663)) (lf 855785096552530070) (lf 1810621) (lf 85768349745180)) (node (node (lf 12416376969) (lf 7305658338692754096160) (lf 12416376969) (lf 12416376969)) (lf 1597507) (lf 3309863) (lf 112155286896680)) (node (lf 14966841503) (lf 6375989323) (lf 3440987) (lf 119854821228596))) (node (node (node (lf 1630343) (lf 747672309497905160) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 193520556818464) (lf 102263641554996)) (node (node (lf 5436088337) (lf 7674539170375017906196) (lf 5436088337) (lf 5436088337)) (lf 102816351084699) (lf 3482023) (lf 819740900531290140)) (node (node (lf 87421711769747) (lf 8781541979780278698016) (lf 87421711769747) (lf 87421711769747)) (lf 12027628456416746422278) (lf 3473717) (lf 8043600165833586163756)) (node (lf 12953329821) (lf 5436465229) (lf 3408241) (lf 981884780365381686))) (node (node (node (lf 1663115) (lf 936823494653018120) (lf 1663115) (lf 1663115)) (lf 106114751766673) (lf 1957999) (lf 100061195714571)) (node (node (lf 1812127763) (lf 7674737328758622568468) (lf 1812127763) (lf 1812127763)) (lf 34638576148527) (lf 3162383) (lf 85769960718364)) (node (node (lf 18143888236557) (lf 7674737340853250474026) (lf 18143888236557) (lf 18143888236557)) (lf 113813212455107) (lf 3506497) (lf 94566053740588)) (node (lf 30239724199971) (lf 6107603027) (lf 3375485) (lf 981886981401952314)))) (node (node (node (node (lf 1204359) (lf 8053850196) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 52232909840411) (lf 837755301658050588)) (node (node (lf 385055) (lf 693631312992616460) (lf 385055) (lf 385055)) (lf 1499191) (lf 991349) (lf 112158239719435)) (node (node (lf 10256632915856606773254) (lf 8781587010278994346006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106115691389105) (lf 3391773) (lf 837769590141796392)) (node (node (lf 6375596059) (lf 1071965570347876420) (lf 6375596059) (lf 6375596059)) (lf 114912724082829) (lf 3178833) (lf 105559559241780))) (node (node (node (lf 1122437) (lf 675614715459846152) (lf 1122437) (lf 1122437)) (lf 3288719403) (lf 6510338139) (lf 8053391371)) (node (node (lf 1695903) (lf 936849886958714892) (lf 1695903) (lf 1695903)) (lf 12953526455) (lf 210014640652350) (lf 819740897712701468)) (node (node (lf 1220745) (lf 7305703374689027883040) (lf 1220745) (lf 1220745)) (lf 5033746499) (lf 3195179) (lf 6443139112)) (node (lf 53328528777233) (lf 7449862223) (lf 3211615) (lf 837769592691966006))) (node (node (node (lf 9740205138888510980100) (lf 7674611221371986198536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452267) (lf 1958055) (lf 9060286516)) (node (node (lf 11879456909) (lf 8781370836397368541204) (lf 11879456909) (lf 11879456909)) (lf 846779546229620890) (lf 3178761) (lf 837755298235498524)) (node (node (lf 120407060603027) (lf 855785095410728998) (lf 120407060603027) (lf 120407060603027)) (lf 13893165251) (lf 3424567) (lf 8043618180232095678508)) (node (lf 6644129827) (lf 53331750395977) (lf 3506545) (lf 100063611977782))) (node (node (node (lf 81000833945388945089052676) (lf 5534689831825006821388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105564995960976) (lf 1958063) (lf 918836583665713163)) (node (node (lf 14161191059) (lf 6493974572352735019030) (lf 14161191059) (lf 14161191059)) (lf 106115691405487) (lf 3293455) (lf 94561490010152)) (node (node (lf 1279039888305635340) (lf 1071957878195994672) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 13758980291) (lf 3195205) (lf 864791188308672564)) (node (lf 12282290339) (lf 14698569923) (lf 3473789) (lf 918839883542921280))))))
set_option maxRecDepth 524288 in
private def p18857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ec2cc45458bf6151228fc5fb0a3d00562f1801489ef17cc27b45798af615e22b4c57b0ad1156e2bd855a8a9b15ec2a645258af614922e3c5d10b9d16e62e885b88b5f17442d7459d8ba21672291c5d10a45166e2ee859a8b2317742c8456d8ada171a2d3c56d0b4d160e2b685828a5b174c29644c98bea13222bfc5f50afd12c630184b08bff180425845f98bf212c22fec5ff0961132e2fe84b0802b132c00a44c9899200520cec2c5033a092417d4a0d809a2832512c0f70096289251fc193147d295e02a8a56949f128c52749e180ea2782119c07504650e1e03b8386812b01c404a420180aa080210ec075043926e603a89b8812701c4049409180e202424d5c073135505ae039816a82d301cc0b4416f80e605ba4e3c03f138d2a960738a2c954709945254a3f80d603d40ba81508b8b131425c45498bba15220c3c0d1147d06160c384b7030915ae22884b587f210ca19ac5c50ad50cc619a84b50661165e2b685968b8703cc08f44fd8352030a052c0a509fa174c2e1844a954313f40524a9f81da0f0c0614a9d81da2a6e1e280c28a6314c40404a9984b209fa54bc58509bd2a56024806f099e0d62549c5130b0d28361238a0c952303b45464a8f8b0e164e2fa8592951b01d412980c294530124514805e9517015412a80c295130da41f34a83833a01ac5414a87818209f2542c2a10a6d2a0e07b85898542290a27dc0a509f6178c2c48a30950300c40404359875a012419f835894ff01241acc36706b128be024836706b5140628080a48243012409040bd815602f413e4a0f89c6168a27bc4f70149178650781fa893317ec2f08498942b033c10182410a6f012451785c50a6e07e40078005142928be02484e70a1e28ba53ec0490249286e0528a1b039529ee10f827894f3142c28a4a21802a029451084c88a8717142a145818bc616022c7c56d0b1d14c629880a494ef010c11a8a7583c607c227cc4f9014929ce52c831a944f07845134a718092031c03e805f14df138c277420b858a082a2edc0550bb529b6036820a94d7081429d85ec895f127c2574a6985e20c5a260c4950981299e30485658bf61592532c049019e06540e2811f14c7142c2954a6181d209fa52fc5a70ada13d252ec25504fd296e21f8560947701c406f8237147529662f4857294af095410044ad895a12c42f385fb0bf114ee2ee853a89b313642d745db84aa176a2dac5fb0b69295613883168bd317ac2f444ff89fe02922d5c5fb0b55294e25182870535294614382c88adf111c5214563862e15bc2b14a4f850e0a62526c28b05f20b22525c3c7018529261e9845089a3036c2684a4783c207c229fc20d014a288429f453d8be614f2299c5e30a65138e2f184e2947f01341018a3e948b012c0904a438096049a303c6070ac5290605f8310947f00cc02e44ed8bea13b251ec4dd098128ee0218090946f17d429f4a33809a28ca298c4f70be613aa268c071007a0242267c58f014a134428044c78a6214dc26384cf09be163451b4a3989f6029251bca2900c128d62f18588946707740fd4a31867e0d72517c05d0006047a516c03f00c928ae03b83c10185133626680a48a17178c28544cd8a16178c27d4127814a13ec266850b024d153e267854e9453001c1ac45078be6141a50cc04b1431282e02e80a51416137a513c26100aa0ab410045178ba6145a512c19b023d288e2f985308a2717d428945858be61612510c5f509f1287e29381c6943b03540e280a51437282c293416d80e605b250cc0f7142f029427d84cd0a160482286c50d0ba614d250ac11f00ba284e28385f309bd14162fa85049423133c29b4a0f8a6e029426784fe82e301cc0b84a0d83ba07e20b8c10102e1282e2f984f6941302ac05683108bb7078410044d789ae176a503c4a5097e26be4d784aa940b007401681f08c0b12fc26ec60509ba17de2fb84b0936301cc0b8430b894a26c2184c30b017a0c22501c2bf025a0a3c15b456187ca277226dc4db0ac127ae4f5856283d307a424e49e385d210e44f144d989b217ba4fec49f13fa12ba500c12d057127fe0a7817c93fb0bb421d89fb8bca137430289f9894a13024fbc43b07ca11524f7c5e70aa717ec2a944d58bd213542b9831688b312c422c89ef0bf112be25284ae93eb273c017456f89ba15ba269c5b509a618244f9c4a909811576303855c93e311542d589ef8bf6172a2aac555063213542b949ed8c0a27ae303855093d30a6c4e8c4b113a215522d6c5eb0b5916ce30385b293cf13542af82a493cb17ac2aa49e383b2021c0c549e184ba08724efc43507020e8a2eac4bd090e181430385d493bb12ac1f9c4550bd217ac2e643e987d202bc1f949db83ca078c16f423383c608cc10e49c5868227124ecc2e305bd275e05580af08a127562c589d38ba614324e8c5eb0bf9273e0f2849c939b0f4c06145bd8be616f24e5c76b05c61f92032c05100c927261e283f0938f01440728064938b01dc1e4838693870f141f880ab08a1270625883170bf217ec2b849bf887212e24dec421137712c42d986070bed26e60f3821c936f08944dac4b10a9217742ff49b3893e12942328477136312b425f89af8bca26b630386049357041c0b549a9893e129c25749a785160bbc163439788e20e5a4d2c26f08e60892255c49f0955268e1f083e51035) (ReplayFast.packedGroup 6 0xe042344125854209340924837811e0ea2267c4cf06b90dbe19f836e906b066c50c482b8bce154c14c4829905220dc4138177106920a6414882b02f22112414c17b02ea20a25e5cbc310d52ba6009800515d12ef61728bbc979300d402f8bc786a215fc270483b80ae20ec5e2c36706d223c241dc05700a220e641d836310712f0e1b3836913152ade1428ab695b309c418d4a1586722b622efca150bbd2f0617682bc977f0c4c5dc4b4385d62d0a5dec43702c206225ddc0f3142d2ee605c80a904fd009e0138a52976f004c1ae4bb5817602a41f84bb389ca162c1b38a2895bf065c56f4bb184821782263c4c703f52ebe12781fa954f0f9c55385a28b0316042ca4bad848a032c51c41e983d208024dfc2e5137d2eae20f815497530fec24e4ba7848e07f25d2c1a1023d2aae0cd80f702ea2aaa5d1c0db00c926c607d89b0968b0b845a245b1892612542d84ba1831606240208094846711b41198468973f0e041d3439b8bfa166c1cd4b9d887e10822cec59d072d264e175808f0475263e179831890df263c437836513252e6e25189d0973321544b0836512c52e5e2a9829a972b132c5c9c9e505312e461f08486971f2d4c22b4b8d8b32179c2574b8b94c6072a5c4c4db05352e1e2528b74970b0a1414d430b893e0be418545258a4a12c24e8c9d1149d2e0e2f38553149d2e062538b7496e70fdc20245b1880a0a6c013c55b0b61006600c802703e1279e2fe84d7090d0a9625382a48c17279c30544db8ab62dca152c2a50956136c2f84b7f850e27a25bec43f0845228e0bd817511452dee03b807508d92de6133848a96ef135c2fe4b1b9636132a59dcb3b08052dd624f84ac96e717c42554b719426047a5b7c55305392db60f5849c96d709340d28a3896d306c416a816896cf03a40d680c296cb078c10e4b6387ee108a5b0c26f13812d7e2448b5d89ae17b25adc0eb01ba22525acc51709e201fa5abc1dd04192d565a8846a96a7171c2ff4b5180ea09740614b4f81e603dc4404b4d820a26c25a5c5710631285e0258a1696930884266c1dd14d9022613b82e7011208ea092c195099a04925a3c1b105aa0974183428185da082416c427b850202b413d457393ca15ca5a2c2fd051a0b625a1c439011e063a2eac3e30ba92d062e3860e8467097c11945258a4a0602203cb3b080d2cfe2fe84d7091d2c0e58185fc967b0a142ad8298967716bc2ff4b39887e115a59bc49f0b310b2e17882ca966b11c42654afb88e22bea598cb3108d12cce096841a966311dc21d84bc965f0a1417982a4965b04b415b4b2b842a2762594c43b085d2c9e17682da964b10d41c0842c9647172c22a4b21887e109258fc3f7163b16dc58dc5ad080917362e585cd0b5617a42028b19892612aa58bc3e3162b11c41cc4b1386fe00ba588c3f9085d2c3e17184b8961b296418c422984de08a2585c11303012c261768318960f08542354b0582820622581c54904552c062fb82870c0e0b3257fc21505b12bf614382cc95f701bc03483e3073105fe0358069038205fa57cc5b70bd212aa167c28b05f20b3a57bc3f7084d2bd6026858d146a284451c800b03f52bce03880dd01852bc600d81f093c710e44f182e9018601c40c54aef886a10ca55fc1c5157e01f2576c4ed0b0d2bae06980c701a222e2574c357152e0182459c24504a222ca573c04b0bd6275408f4ae5806e012c0648ae10b862b8e28384ea95c305ec03e4adf84860c5417d4add84860c5427f833505f52b6e0658391007214c256cc03506ca2b5e1ab8a9700bd2b5601e8092889b11341fc842c95a706bc080816895a30684150811e959f033401c839501010cbe12b831f15950ca6197832909712b361fb8420959703b413f4ac9876213da193c327097129be537807e943f141c50f4ac7861a0c3c1728ac689fb014c27e4a6184ae2982563c28d05bd2b1618f825704fd2b0e18080c2939b06dc4e64aa3836a014c5514ac1838e01fc55fc4ed0a51273613289cc941f283c1f34abd850e0b1a55dc39500fd2ae60738064956f0a642a98571062d1436522850d03f92ad611c84b89567298c0e24ab1864612e2541ca8309bd298e5318a44955f13dc50f4aad82e60472555ca4514f2054a010c02103e12aa6161830682a30b0c0a84aa789c6018254fc33906ad2a560cd80f714892a264e98a449507141c0904a81896215e418c4a7f833e13da538c265061d137626e84bc946317fc50ac5c708a9180e07583ea8b3b16742ff460187ee0d2c20145fb8a6a274c512456f834a15ba298c0690a61178602685e08bf30ed454a44c7809e131a105c06d041517d60698a888be7093454145eb876e28c22f1c06914e1170e0ca85c28bbb015c54f4121832a04822e9c195142917461d78a7e8b9f01a454040618092018202ec04900b9017e024805e80c70124031415180d605420fcc04d03f102060348080841b01b4106415380d6054a0aac06b02a901f6034807c86e301bc1b84357809e0d5a1aec04f06b90d6e027835a83fb01340fe41fb809a07ea091c04b024504960258124823f012c08f436f80de0dba1b9c06f06e501fe034807e872f0f8c1cb429b89460a6a14ec4a30539101e2508406880b1284202429989460a62107c06d041d0dd6037837488071284201455f8bd6157a29cc5eb0a7116662fd85f88af7)) (q (ReplayFast.packedGroup 6 0x65407980b700a2007c00b8ad10542143c28583350a562b7c0e282c302e605d40b4884a802f014443b803b0672051c427819507b603cc43a804706462acc02880b70152007c00b817302ea0244049884b156a10d40b54047832a03cc02880470c2a298c0e284f309b2217c26484f8822f0144092823700422fac0fa8147109e0c4c18a8117075e136443a411780a2049411b802117d607d408b883a8a070a7c5a34117828e213c1ed824101aa065408b8bba89e7014400f817302ea2da4425411784e2184a00ac021024a0f6c028823717d609040fa8147109e03540ca883b01e6011c034803702f6298c0e381c507ca0c4c18a887710ea0ce426c84f7002a140c1a5811689b3014405b83bd077621f443d8a710552102424e4237824a07d40a38021107601445da884f032a2f745dc821f062608dc417803702f613360648abe87b70154028885b10ad04965da802106ce0d9441d81f5028e015409284cd12de0d941b380f3064e0f6c4c244cd86ca015c4a74125804207d41b2814700ae253c010836706ca20ec05b801f024a10e421a816b12622aac0ba862f0c4e12bc1fb84d8824b00841b28367107603cc05d8023024a10dc1c389a1076a0cfc09085110b1e0d72092c1f500420d941b3805512de0654067883b0152011c00b8093118601a40bd862b0c5e12bc2f785c708aa0eec0928be3132e2fa44c2434781aa285a0fac02100a207d45da885283ef0d8c4344015806e01a407981951582032427784eb0a16005427b81f7023d0bee0ca827981e62912118c1a3148907d6010836506ce2f32010c0bb0152015c11880211786248a0c3ca59095d00860a38020824f09bc18d4021846220ec02b81271286061c49f8021046e2f72010c057006622a406381f504f213bc010807c84f3015c029890101e6015449b850b15a22524197894d06d225520fac0571152014c48080f300aa24dc01980b9016e02a400f8173114205a416183471292068412682a115a2143c19a82fb062609e410f822f03ea24e21a3c01f016e05a416180b90152015c18f8b69127229ec0fac05500ae24dc0ee8247018e01a40238a6d0a82150c00a84f30b9e0d1c4a641879076015c0298127120203cc02a8937046202dc00f81870482137c29e850715a225240fa8173099a22a44508b6902d224e41618b48899b20ec118812700ae07d40b98055126e061c26f8a230482080c05480170122015402b8937046a28cc49c41f580ae014c48080f300aa24dc0c384e10a0a13b40688033008e045c4a6834b069201fc26488a914ee24e2093c23100ae014c5da812703ea13340ca891b06d22452266c2311076015c02a8053099a25c448d898901e60f6a266c2311076033c02b805506d20f940e3852b09c613340c3896c899b015c4c141f5906207d41f2823106d2049c41d80cf008e185c0ca84cd063e071c295850b0b860a7c16044cd907608c409381f506d2212430b80f3177e1332424c05700aa25b230bc05700a62452266c05714ca0a844ca41f5824e2ed4118883b00ae0154029899112e2246c0798bb906260c7c5ec8a64824f2ed4118883b019e02a402b8053002e05cc0bd8175024e246c4638933032a024410f8a3b003e02dc0b482c300a6015c48d805512e226240fa818704062a1426f899b0a7a2da42668976824f08c402b805306d22454118836900ae01544b6883b02e608c41b4884902f6015c09388c087b72a0c0c34127816e007c0b5823100a220ec08580a900a6005c0498127029610d4193412787b607d405b801f02d605a4161836900ae10ac4ce84530762185c09343db83ea02dc00f819502d20b0c067805710a20f6c093485180da01bc4ba898705aa080c542899883eb015c00f8241049a091c4c08b6912e5049e05480170122087c0ca80f3019e00cc02b804709ee13e409384df146e01740c381f517da29b44b9484982ea015c49748319076042c02980510295008610f8017004108c6028805700a6210441d886b028e21440ca80f3148a142c2958bb510f2035c1f281c702e605ec41880d700a2015c0298841032a03cc52289d300aa21640548047002e024410f884910ba08c41f283db10ca185c1208aa09093035c028805700a621040ca80f3148a142c2958509146e015442c80b7003e01b412381dd142e29b41ec82c3038e05a40ba8848958305ec5604bed8152005c11a8090899301b40ee84c89583032403f498b82f62b0241dc0bb01520fc44c5805700a220ec435885390d20d8c436483b9316050441d484f80ae0144427885306c6214242dc36310b520be4198363105d2fae431836310cd2f3e0298051107e210e1b188429077014441d883c93172ed44c58369179e015c4c8814111ed2f4615085d29317015c5e7898b028223c25e7c367017602a402b8bd107e22f3a5e8c36506ce05045e8432d889615b4288432797720cb41934be9863e2ee25f3c55b05392f9624d841a89b313642014be381a2080c1208be189ee285c26f800300b92f7e0ee85e093f727ec2574bdd817202a413e4bdb82c20a3416d494f929a0d9c4a74bd98542266a5ebc58b146a274c51c800914892f56215845097a709345424bd1976a23ca1f9c3f3095d2f3e4c8898d86ca26325e6cbb51319248e1f88990914322844918179115122860bd81751141286625284bc908b) (ReplayFast.packedGroup 6 0x1f9417c87c682af055c08c81cf03092b861fe829109392b1e09581b8958704b415d4ab788e2128c5804a678fc20be43e149ed85e60bc43e049b385e20b1c53384c2901b202c21f880c931703f407f849c820f041c24e41d583aa262a4a6c439074d1f4e21b842c87f70fec1a247bf850e0a143df4679970612ba317c9ed1331124623683cd06da008c17581ed08ba131425c843708720e1c0158343093a0a0c14b862f094625bc24882988c5f11dc599843b0c5e07d43d387b30f5a2eb43db462f83ea1ee22ecc43f1775175621f8bac892315442ad85b3096211c440d8819129a205a05bc053016e0c3415d41b587c22c520c1c401085d056617c89b2810b11c45ba402385d6085423585d50046058421b862f05ba09940db8ac680470854235846d079a17641c38343036a008c04289c50baa01dc1b682eb0fa611fc33c849d050605645f582dd029a060c2488af7172616da248c7db100e207c40b84710921060e3c387a10f661ee417984d282b30bac0ac80c305ba04ac0c147d38baa1a9e17585c48d3b2c8c25f467995c2202c3db87450fba09c455b45d98baa0854236807708d60bac047843903de264c1bf825903da09fc05480e9005e05740c54085842a11ac23683cd070e0d0c0da808484cf0bb450341b5851a12720c1c9cd0835021610a846d08d60f341c385d50686008c4e2836d03060bac042823b04ce11dc5f582d905ba0a0c0a681b50bb2122425781f5087e17944d684710fa517662eb85d90b6a17a458c8426836b2c24238896f0f51060e2ea821508d611b41e6807705d61314587815905ba09944e681b50835056617581590306030c12c823a8bab0854235846d00ee11dc1758b45122a2fb45f78161086e18bc16e843b139a2b0c34e86790d4e12a42ea4bef97da0854236846b079a24541758077070e008c17f82dd02b211fc06145d588e217525f6c21508da11ac1e68915011e10e41f883a8958711dc1758161086e18bc48bc43b03e90bfe17f8ac2922b0bac0428277047520fe48b883f06ce24525f5c0ad01560c3a5f4c34503192f9e179831688470fdc58e842297672ecc2fb4491887e12a442582f30c1228f42da84910845125e24b8422957f179c2f285b5135a2afc2114bdd8a8a15c2269c43f09a62df25ecca5f07cd2f565d985508043022c01041278b3215c409349ed93da28ea5e6cbcd062d2f3e2b9829a979b135c2ba4bbf84e21d92399c26f04da1cca5ddc9af08412ed613684888c2b09b430a4bb38b66108a5d6c34b07be27c64f88236975709c43844ba784de1222582c14716092e8e2cc860909852e7e14289e8971715f41a84b7f825a0af25bec3f716f92b5621c8ad496df12a425f4b6b84da08925afc4c5137d2d4e13583169693063416c448787c6121a59ec2db05ba01d40c64b3b80e601d416e418d85260a54017407180e601c40c649e9894627a2593c3e314612c8e4f6829a961b0a0c14c47d38ffe26643e94b0996be12ba0bec11302f92be62cc857106352ba61f1807b07312b9e0e0845695c31f74179880a95ab022c1d444ad893e12b2560c3df08a922a64b3820310d912b625684cb092a22a255fc9f9029a2c9a55dc4a314d92ad617989c089ab13542554ab385e62ada53cc3f714f125b60e0896c954f06ec5844a83894a12b253cc4a1167520ae41589a8905f10dc172882e94e72f9c2584a6d967a12c2531c2e1051a0bf416d4a47822621da51dc285053121de2d8887692db0bcc4b644ad894612b2519c113163527be4ec82d9036205aa415c2851055253e4a784aa93d70a0c4b749bb87ca116a34ac0150d291a2e00a868a9373070417988c2935f16d459149a187f600ba4ceca730955266625482f3097d262e0e780c2930f27ac55e498189462dfa4bbca5313de12ba4bac9bb15ed25ce0d7810102d521de25585e70aa616ac43b497181d60fc24b7c82b095d25b62aa8b84929f2dbc2f3494d87ee2e72497c113125d24e614a893787fa1272499c3fd021124c621f89fa925f07045c285730635248e2528af892032bf44f58a4e91872c344d448c18ace22a64f2829a90fb127c25087b290f7069c0614879857e0aea32fc0150cbd189600a862482fb07040be4877880a125c14d486b8942044c29241178382045a434c0d3154d0496064812490bf034c5d9485d80d22eb242dc04d16d521660d18ae68bf3034c2fc4857833e2eaa429c435173d21460668aba806f00dc570420b8492082a2f5c04f0bd5178e01885e2906310dc41843db83660f6a023c1b3008d213e01b8ac0906f10e441b484b85e627ca424c1b714e1170e02585c28b9f031c2e7403d807a2e8a41dc25b137120c60b08430905f0584317c42f09360b7a315c06b00da2bf2313c3e308a9185e0f08200856b0a3415a4615891e2d74257461389360ae22a0ca1300bd14f601f8a46898f2ba4263452b87a614160db845089e707745d344d9808a0472264c0db15a907d625281f488070c4418782e105bd0f6e1e58bd4868f0dfc23441b5836a0c3a191ca7902a9008621c818e802b00540108bb500a62f3c1b28367122d08de1fb840283eb26bc25e4125806e262a08bcb5308b5011e215816a802f06541a34015976a00840928051046e2fac0fa8147109e03540ca883b01e600544178117002e0f945c5401787b609040a3884f01aa))) (q (q (ReplayFast.packedGroup 6 0xf1c5484137834a04dc157888c8ba30ecc1de83b9112a224444980770bb9000e0d080031426034c02f8367187e2242001c1a10096034c00080070006047c288850b0b1e1744448846311320ecc1288a38942b0134443806d09be13dc4458133911a068443f81970265283e1f38389138a107422548fb84b2292a2c4c589034a0664446888318b229822c4c3bd049601b402780d30a02163c517420d849608322a0cad706ad06b62308884832322541d98c70828731cc0a18c53112a0da4447414398a622540c883b1112e050c0d3c40f112106466398c53112a034c0d68885032201ac0008009110206bc0d8887f111a15045684191834e220c629889501a606b444285891132223c0c8824d048e223444381b708ce225c29a88fb08a6283a0c8c88f18a6225406981ad110a01340c88a3909c614d22c4cc53112a034c0d68885009a064412781ab9472138c0d4c535111d069e629889501a606b444281910352069c0d5887f11022d3c446806b049a1622069c0d301ae285263ac363153d050e0a1812b10fd050e62988950286220c1d780d710be31ca0a1cc53112a0ebc0d688850286069c0d588271102223406985f298e7311c4134c7188ba2262637c3bf0776226422e889098a702fc05583f081a303540688a1598a6220a0d6cc47142a220c0d5888d035a225c22f84bb113131b61de8898942b209c06784611122117c44c83bd142931ae25d889698d308bc13e4c6784860944444889901da0f1c5454c658796225a27ec0e909f90cee1d6833b06e11436233888683fb068402582a10a1a28e45218533001e07f2286c009001614325d8c06d03ba2ec41018a2d104d17ee11e825504ae221444681dd054217ec0fe4c63841211fc2354a13942629f2630ca27111507ee00781fa98bf0b0c0b9816898bb065c12184f698b701b41248a389523090412388891522221a62cc31f11152a6e1dd8a9b112d315e195888a80c3034c03041438286222a62ac36718a705144134c51855a222a5efc06d17bd313e14f8b47910e2d1c4404c4d882221fa625c203104e31262418aa51129311e0a4888a982f0364127820306ce305a54dc3b5075e224c44a80771535311643f8419112d2a16542887e988704dc445435b946a0d6a620c13b111504de09b8132882f120c44c41378322064c0cc81971102225c4468419112204dc413841718822264132831105a61272620c3bd1882285650a888e9883033c099c133110530fe205849c987b033c0e249d985c6276261dc8070dde044c3d0415b886e056a1d1c439074523ee61d88fb0722225261dc3950716224a61cc0f314850476020811c986f285c56b8c3580220d5a4ecc9d903620b6258ec3f7163a1082619c4511632030a618c10502d130be23a822a985b0f8c22d49e9822627a258cc0b5016201dc0398b1896c311cc5b04bcf850e2f3a57cc1c115f130ae2778a93946a2fe246ac07500e60a344ec48a1914223522f5c5eb1526215a614c02d00560a5a577c02b07fe2bbc2c1842c82cf00ac10a8295160e11b44ec83cd02ce0e1a5f7c2f117de2612613c26508d5309621d8b2498470c8442444db89b628ea610c0cf00bd298e0b08a62952f2a5c5fc43ed873e03841e083ec968b08545a2457d8b0a15f2204c0d30a6907a6232840903d20acc24e41e984c207a260fc3e1091d1f4e3e9802e90630e044184c1d87a60f2c2344b9383662e4a60dc04901a208fc5504a19887e28622c0c33b06e216041a84c1985f20a2c1634c17877a131a490c0c700c1158e4d382ef0ac5229e2508598913f227c0bc8175114d227e44f817b1241235644888db02ee23525aecb5d091d30562398b3e9827080c0024c11843a097c2344c0f806201f207bc0f702a5085e23f821708d53036174818a96db2db410e4c0b883a05aa604cb6d13c1286e1218a1a980f00c402f4b0985160b222c1c1b302d113d62c184f48bc32c2416c41e783ce096c1004013801a004c2f04c05877e0ecc22a42a7809601341534c0387022bba23cc479088612f2600c3f106f60e9a5ffc3850859182e254860b13e52ff60d3816897f7068c13c4a9b81ce01440db8a9a97f30ed419f835697ef03d40c98152808f04040234ae3909e2b8c2e1445987c611625f7cbef0ae12fd62b2857113092fce1778a5097e30db42344bef8aca294243cc05500a621e25f6c11317092f5e0a68a4c96bb2d742554aff85c62bfa4a6c08f129900de064803682bf10dc0af4add832e2b7256bc04b17ad14d61b4803500bd001629a84e500ba00140fd485f90be0d9c4e981210022000c56b44078942101a5f5c11314a52f3e5e7898497d310fc4f94be380e601dc21947d3817224da084c18d005e04640ae83fd0211113621b87d3086611340d980c2967b00bc0ae8b3c821304a40844bc1851a280226acbc109a92eee3d882370f692eb61438b82972706dc16d4b8385e20b220c1c0b9165d057e0af8182965f0fe424e4b198ad610c2428c03910a12bc60148af0962b0d0c1c345558aaa0a62584c49b17d127b623b846a90fb128c43e498989522cba4c2c2f10631219e1c284688573219c4c283651311056e0ad842e851f02e424e41cf93da073a081c2b90206127205cc28f161102de02a80b9016d1036206849c961f0fe43e94491892211aa584c291005d2c060268be2839f) (ReplayFast.packedGroup 6 0x68c43f419180da13fc2a1819082ab222404d80bb87860fc204dc09b07e2026c4488143112a02ec4498155110e01d45468a8b110a0674029887f188e209c10685f9049a09da106c195034209520aac891188e209c44a80bb11260d642c68a11041a0974442824709e605542fc829f188621fa12ec2090176117c237420d8176224c4488895041a2974442420d988e209c1ac8587146e077412385f91532222c44c8133041a095c53d40bb912222541d78c47104e0d9c069809b009202ec0ce888704fe222c12b888d02660d6c62d419d82862ee454640bb8136050c03b8a8b110a224405d889904b2030c029887f0a1a05561d78c47104e034c024888b063e223409982a118b614cc27940bb875e311c413836701a60124127888b06560c7c441888d032e06744438a1518b628d4514409b9122030413f8a870756311c413809b110a315c44180cf017622540aa889907a60f3412e8897112628d4037885b04ef31644464155988e209c127888b045e0c7c44381330b1217e40aa40bb988e209c62b8883019e0eac06080bb016a01240a18a9d07820abc44b8893033201bc27d425d988e209c00d83cd083e225204dc45f1132097404d889484bb311c4138c1d112e1624443800303cd095644683251105094e444819d84a631a20c8c27d043e08320aacc65112502a6054816882530ebc63a41238332220a054c2c315bd000e445829f05620ab4155887f00062232051c87f03422a1204dc3c108d1006e05180e7104e026c44480a908be2214101824101a2117444881230036131a091cc6f112e007c626410396f6030a054c0eb01470f1c1f8409b878e03b41f84025862a072a00fc883104e009400f888900ae22441da8893111602a41d58327073a0fba012cb7b0286009412c8a9c803f007c0a1805500ae221444885d317a20ed414f888d11260f6c1888b4f11020b0c04d40259106209c444802508be2212012c01f0286174c5e8829f111a0c441618025169e220404dc0a10a5610741918120804b0b4c1ed8893076a224420a849c803f098c132888517a22232002c0050135006e1b2888e8027312c57a801306b900160ce888d004a028c4448155003e050c06881030186095444c8123110a04a40a68005112221fc015801b03220ed41d78a9b11262d6c41388830ba60a7c233825c832306744468025014622240aa801f028604a40a6802b0036064414f8311031a24ca0c8c06b025221fc0cd80a3111203440c8419d8146067444440a384aa2264094887f00d6001444880a3003e00940a1825904ee040c06180ed112a0ebc41a410384aa2264094887f033601ac00288910096028c1d583cd078e140444988950b1e0cfc081835684bb0c440c68402833b05540688123110a04a443f85f3000a2244094887f003e00940a183ab075e030c44a80e716b6209c5e8888282ab034412a889902462214094887f0336001444880a301e2050c132825f111a221c15082c5033a0ff40aa83bb083a292444b425582462214094887f0336001444880a3077a0954148888901a2312415b882705420974446429184aa04a443f82530bf6221a12ac0051122048c442812910fe03c400f802502860a4418380c501a6034412a80c3112a222415083c507822234445889711260c7c55485ea860f001444883bd02462214094887f033601ac02580a309fe1404508858f060e2224625832e860f04a443f8123110a0adc44582a1111a0a440a18306883f0d6444942b7800a107c4484291800a22441de812910fe066c03580a301e20a7c5218255800a2244094887f01e2007c0128143018a034c0618895078a0f0444b88591125048e014812304c231441004123825200a409180d301a222544448a5704aa2a945658291056e209c19580cf1105048e22f8123000a224444c841f877a0ff6094887f00d6066c0c8c0f10146290a091c29f03210016094887f000a066c04dc881020a041a002c12910fe048c230888511160a844468c47104e026c14f80a3028609740028889060f0c7c1874005825221fc6238827014603c406882031512001212ec25704ba222444380d104062f7a04dc30701362232183c123053e04a443f82a1110a118c0c8c1e708d5026e04d88270756007c01281430322030c5a88c268323039c0c8409b8136048c094887f08c2117444288990542080c1d9888d11120c1c44a409b81360284094887f014603c452289d3000a06b21bac9d309ca06a2105c2d5110d048e094887f014603c409183ab079e0f241e18897112622540d1806f01a6290a091c01b041622540918ab9104d048e1ba888901a2028c09189d3182606b21bac20b112a007c012814301da23ec546846a8417082c20788968417034c1fe812910fe028c07881a30762290c0358881020a1272091c12910fe03c4091419d8a320cd42a185150a660774150820b03f209ac0ce432f976e2eba183c32f111509de00f80250286031406980c3078e2252051cae1014608f4014820082070d9c63940a39272221412088890286009411e80a3049a223400f80c3048e221c01489e104ee2b8418340a3910a0904444824d111a08f40a180a306220c34148831f0205028e1278899079a224c1e88891067e0f4c44b8247110e093444680a301e20b0c16a8881083e215c28d859706e90abe12788990286)) (q (ReplayFast.packedGroup 6 0x4c4298043046a003a0a9c9f90287182409bc5650b6a125c164413382d205bc0d9842c82070e2c1c78a308083062c020818881ff03fc4d040d385c608540b3802313dd034607d816a815321844be836912f1028e01c80c902ee2d640a9409d89462702048c4ab04e229aa030cbcd091101763bd83e30ee1007e23a807b1605006e10a846c80270e04236400f812203844ef400b8762069427b400985d20cca002c0d71591000e1bd8468800300040018885048209341238889111a221c445831f0135000e0008013014e311c413814318c222341218c671112225400185da8003310400980c5188e209c000801b000a00245ad83b10766003c44b8899110a028c4458c23111900160058889188e209c1018005110900266238883188221fc4138005110a002426f8507144607ec09040098012223a002c0050001002e000800b1122004c05681430ba231c200dc0010142310443f8013018a311c413829f000a221400d888f142614d200dcc4110fe004c6238827112a2d6c07688830ba62222007c00b11220ecc23188988017310443f8013188e0ebc1de83bb112a2d6c44c801f112d0016230845f18da2242000c00500023184442400180160014620887f0026031462388270092208c007888900360c4c00084df09ca139c054852d0a9e220c13a8195187a11cc27b806b0a4900060058013018a311c413805d013a000403040a98642222a00dc00f1112002c0028c4110fe004c0568c47104e050c00d80610336068c0ca8881112e220c5ad809d09be288c0548891182e2264424829f061a283410540a98026310443f819511062d6c2418c70813b004c620887f032a220c5ad81a3112e0314623882700c631540d34061801e2224620887f188e2c04413401b988221fc00980c5188e209c036806b013a221c44085030a6d003e0058005188221fc00980c5188e209c0748883032a14dc445829f063e003c036806b168d003e620887f002603a44418195018a311c413804917c1002e0028c4110fe004c0628c47104e01241018889111603b4074831f112a220c0ca800f09ee137c005400f988221fc00980e911060654036806b189e0342005c06100250016620887f002603146238827009222340d08005111203b444a801b110a0a840814005800a311c413800b040602a40f088848017004c0628c47104e0124620887f111a06840058a390a66142c00d88850542034c0078ba48037001400d4123815a0802004cc47104e00d4004400b800a2234620887f002602b403680010016221c0f180a90012137c51180d30c2e2212069c2a103f102a600980ad188e209c10182011109002600980c5188e01744134005911a048c442888f02660024000829f188221fc0d08013018a311c4138005111203b444a836916e2017a002c13300d62204004829f188221fc0d08013188e209c002814301a62d6c4418315023e29942878173066a02a2099c29f188221fc0d08013018a311c413804909ee28e42938a350a1604cc447846102522242099cc4110fe068400980c5188e209c0248005028622545ad80ed11062224512831515ba220462f8c3c82470a7c620887f111a068400980c5188e209c0248bd3040622240768895020706ac068c01301da2254620887f018a311c413800906ea047a04dc22f04f501860628c470352209a00dc013015a185a009c0131122006c03083cf026e225a030c0131122104c0a180131122015c030888d16a2221c00d887f033622040398c630185018600d801302aa224200dc061110e01d400d88950026224402b809b02860344061825f082d034604d80131122006c44a83d1082d018600d88950246026c08188850482311c413820301a201240368a3909c6223c01a836900c1006e00d813282ab06840d28c44826722640aa888d00262244091809b01a2040c442824103fa04ca0aac01311220f0c09180570136040c44280d102862d444438bb10826103c43f81a3112d048e0a180131122015c0aa83ab0136040c442824101a2311c41382030246028c5aa888c82ab055444b809b0206221412080d1188e209c101812301462234009889100ae2dec4e641558136040c442824101a2311c41382030246028c44680131122015c0a183b1077e0edc44a88991126099451541238026224420c8c6f112d004e009815510fe104409a8123112d055600981951106051c44540138136040c442824101a2055444c83bd002505560aa801b1129055604d8103110a09046238827040603441b383af098d040e08184611121040e08182631132096c443806d04c2223411e809b111e0ce41de80d1188e209c024888b111e0d941ab8a35027628e40d0887e8207015404d80d1188e209c024814302062254515889300de118444883b5067e006c4458899144e185c1588245111a21fc0d084ce826f04dc44541038136034e22f84168137222404d81ad02aa2254444809b00ae050c0ce80d307660eb444c889304b201dc06140d3833a222404d80570286034c44c8259020504ce43f841918d5034e4448253110e091c0aa889501a6311c4138049026601b451c853309e613fc2a181dd0322095c10782f9111904ce4458889158a04ca0cec253110e07741238c47104e222c0aa889501a6222404d804901820eac1e783d1112e22640c88137826e) (q (ReplayFast.packedGroup 6 0x11c40c3878c82a70b8c175810d037a054c089861f0c462e1c23886dd030f2b840f781ed162608ca0a9c2e305d60b9c08882e305d61b7c3f981c10e56061c56c410d82a60b9c17182eb021a04440d3811313721e4a0d3c2e305d620ac360415385c60bac08686df094e12ac08682e305ce0bac08887f3038217c42bc898e82231b6c3c481130fc1043617382a502a602e414584a7093e12ac2f385e50bde15942d5855d0b8e0a9c199810d022604443cf879d0cba1e5c0a783f7046e15841f28b09059a069c19e843d0882116c17b81df037e2882199c2eb05ce20ac361415381720b9c17582a505c60a7c40288030dd2299c21f8152854b0a2c253821f05de26a446182a50bce179417d85650aba14244d382a3146e091c5ab432f879a0e1a0e1c79503861b92154c5bb0b7215a430782a8864f09c435c4325829e207408987b68633061c18c4323841211aa184c47f08d10bce10489ec85770db423b846885630fdc5ea8a5284c7129414281131711092e1b6820908d9054e0a7815283f7044c58e41c382261fd20dec77d0d9a044c3dd41918c2e098c235417d890229a20b1c5ab16e5009e0138b728173058c0be84b707f210bc17382e305d602e421d821f083a21f42fb8607032207ec15d82f1174628f42498495058e092c0de881f0f7228cc37e41bd80d616642e58b8f15ce30140de81c30c5a1bdc5508b1b0a2e0ac20fdc87d099627940fd417d81722e1a0b1c0b9170e0b8c17581630876053417380b9043e05f215dc2f10bee28f43038495170506463fc89cb0dca1e540e0819082fb21f42cc84cb0bee17fc30489e50c0e148c15d87f913961b943ca817d0fe90aee0fd82f1055313045c141fb9876294c3d0416382c60fe417582e315a6106c05c82bb170e0b9c17183f9093a0bac15481fb0506053405c82f30f721b2c3d0879503820bc44128a8085e7128c2fb860705e61bbc5d686e485e7128c2fb860713d2201c5d687f485772b4c230849d064e0aea0b1c2e307f20bcc0b1849d139e0a5a179c3f905d60b8c618849c8543044c130c4a314e5093645385cb09420d2c1ef840708b605ec1cd420d838226120c8c4a3171d02e605c843b05c60bac23882e704c2083412681910ffa1fa410086f2849b1ffc19587ec83230644523824c84c30b8c17580b9089e0982126c6dd0dce1b1437a8287049909861fc81cf839e300a126c4a506562e243f481130db9083637a88170f5a044c12641918f321e3419587ac817308341fc84b7085a064417582e316222b4c20d834100ae2f8c23082bd03de02e2100c1c10401083617582e3096e2c440d881cf98622cba0c8c47105d60b8c173821f05e6073c178821f05ce0b8c175847105e6064410687d90612207a106c2eb039e0c8c0c8821f05ce0b8c23882f303821b4c18486f683230c8c13081cf043e0b9c17182eb08e20bcc1fc841d096e0a840e0820d14a20534217843b032227ec36c420d85d6073c2b385e9041a12bc36c420d8aca15c42b48611041a2662150c287083a0c940c8843b03322c440a68bf30ace15a44f2855f0c220a6c4c48999077e0a82192c6d7022621dc3ef4323843e0b9c17182eb08e20bcc1308287039e0fe420e84b7063215c42bb85530aca171c14d8a51029a10bc21d84570646044c0c886d6864706443ec4261839e087c17382e305d611c417982610d7e1e140e08787040308042574261843e0b9c17182eb08e20bcc18481cf043e0b9c17182eb08e20bcc14584b70f721b2c0e0826108762c440a68bf517050986130884a839f0b9c0e787a108e20b9c0e7877f043e0b8c17582f3061312a417c84b713f612ac21d85e7162215945eb41cf843e0b9c17182eb08e20bcc14383230f8e30ec0e7832508760c22192c2e705d630ec3e38287096e2c440a688c116110c8e173821f05c60bac23882f3096e0fe419186cf148e1f0a191c4a70956179c2f28565135a0be4526832313e50bce17987e10f121b6c089887713950bce19286c10f261df417981c111861e52192c3f9064a0cbc0898332865f21dc19787f8864b0c943dd43338dba1b3437282f3184a27ea197c32f050a12a44b68b890dc90cbe3dd88770f810c963fa86df13721fca0c8c2ef051606444254133820a04ca184cb2313e509363d686f50fde2004192881a84930934124895a85530aa4184432d82ea2612195c2f113f50c9e0d88c30864b07045e74323829a2ca2099c13308650c86082816e863f0be44f9431188e62e9a186c19514f90c1e1be8aee85fb01b460d42c9876a0dba162c38b06750b0e0638c06856f00c449042b182ea2fda0b8c1af02e10abe1728b3c855b11cc30a42ab8786180a150c32d04f10a4624f84a30f6d09fe02289f484fb074c19842778442303a13acbcb1321040e1fb85ff14f216e4081842084c32d04573425d89420d2c2ce425b8a9208b212cc58f025107d623b81f484af11c42434255829e2eca107c4a50956083c2f8425388e62e1a107c57917cd08362408316841711cc265420194b226120fec47316d507ee146810517f9056e22683830186113c0ad407b80f626d411641f980da14fa0f1caf109b106b6138857114d106ae1388af883530bf41468b2c834f0a2c24c419d87f22c920cdc48f09ae155a0c8c60b0c1218442a985650af2294c4c28aab170505561d7885e801f) (ReplayFast.packedGroup 6 0x29a20a1c2f917d210fc0a78142811f023c21c818a80cb11f423f80b6802b005403242a7802a0a9a158c015056109fe00a827e82b700540ad40ff802a03fa193c01514550a3e00a828e864b0054619431f802a2d2217fc0150bc10abe00a82ae8213005408441d5802a07520c1c015030508e600a82fe831b00540c641e9802a2d9a0e6c01515e5030e00a89e2816f0054061402f802a00ba02bc2e303d101561e9856a80a700541538bff005d005634a80b700ae01540298015047219d415f88790c2627f459941c9935a0c7a04bc1cd012e072217bc2e517b50ace20e8386854b11dc583425f85da2dfa05bc68b016e197c34a80150c7209c44b7805500a60a0c24a84d484b3025c02f40b7858202dc34a80150cea08e6415865e816f01545e080b683d3085459582dd051a06dc5388b0683c3127416b8b6c83bf11a4236825f16d906862388b9082470e342e7411f823e05e40bb88dc823f00040ba88aa80cb01cc43d403988c2117c01c405188e22e6a01cc13f03d200f401c8149117900e612c81e903be047c01f806500a2029c0f08123053e03140a980690072236c4ab80f30766290c0d082b3129100e612c81e903be012c01f803d03c2048c032811f053e03140ca82a511f223c41d98395007208e429842a5832a01a40798ae314860ecc17b425983d2077c01f806503c2048c14f80e702a600f44638955027e23dc11c8ae483d3052401f8065007a039c0f488bf007e019402880a703c2048c0a980c501ce0a7c08f81df03d204fc034825911ba256407983bd14860acc192425980d2054c0f0803f02460a7c03280e7018a00f412c83bd04720cd212cc195148603cc47741e983be047c01f806503c2048c06289c702a600f412c81e9054a04a42c589d3027e0a7c00085c3090622b2152c1e9007a052445d41e983c200fc091815300ca031408f81df075e0a7c034832b027e052415288d901e6290c0d081a3128e07a44a842a5875e065452180f311d1096609f829f054a000445288b504b2170a152c3af00d20cac49e88e5032a30e20efc03f00ca039c4e38153007a077c19382a511fe226c485813f119a05ec483833b90a20cce5768128854b00fc03281df064e039c01e82a5123e227448c832b872a00e41b18339025215f41a842a5807e01940a4832701ce120c48841df82720524487411f807e0784091829f138e054c01e811f0a7a087c152813903bd0a9615282451192255c572813f11f10a9649f88b7027e0a920efc91d048a242208fc53d013e00fc03281e102460a7c0738153007a087c1958333066a077c09f88df01e6254c12c811e83bf00f40a9803f00ca039c0f08123053e087c19a813f053e077c57285c3118a096612c851083bf000447a81df02510cd64ac88cb027e2b9447e43338656014401f8065014e0784091821f053e271c0a9803d0566091412888b312762b9409f88e286570cac1288245027200fc0328051014e078409189c7120a0ace15982b0865704e40a48912864f00fc0f0812d0245003661b800d0a810c960ca81a112950c8621483cb16290bde4cf839511910bbe17182d885930eb41c683e714be0202158cba90fa50a9e20083ff005d0a9657288e684771c3413787348473087c29e423380360f34583420d842611aa100c2e3042a08ea0efcaed159d070e0358a7e837b06c41698c308247048c0324185823206120b6c3d308d1058e036823f147104de1648a8f17f1043621f84548173043405c81630f721edc21f810d05c6058c3ca816d01721edc0a782e70f421ee40e081bd026e2d2a0dec79505e21e820b1c10d05d602e40b682e7043e058c4e5880b029e30ec403880d0561058e0de810d017205b417181c30ff21fdc3fa81c102c615c418d82710e5d070e52985510aa6181c2b88bad029e083441041bd821a0bac05c816d05c6044c40f81c103860c945f7416d821a0bac37e82e705d6043425b86ef02da1b2c25186250c661bc41f2832715c22cfc23886f503de08e41d381ed162505b6175810d0dfa0bac08686d905d6043417382e30dde1b9417783270ac60c5c104857508d6135c378847707ca1232088c1630bcd04360b68111021a25da0d3c3e3091d04460b682e30222043443b87f28223069c086816d05d60b8c43b86df038204420d3c2e302da043417388770fc10446088831b133a15c40c0c495172d04460e084ad095e17bc2e3811082db043405c82e305ce05b40c087930f121e443c781c10b9a2ce20c0c0b9021a069c3da87b1030216a45b94181896e02e4086816d034e1ed43d8814f093e16cc57b836d095e179c28f8599030201e41c983a70f55069e0b680b905ce069c100879c834f05b4173810d029e069c0e0843f08461e6a0d3c9ff0a42148c2d6857716e608343cd416d85d602e436386c905c61b04173823282a7038c5164117864205b40d88b2c821b045c05c82eb021a0b9c0de8153034e1ec20dec79d03be1ed20a9c11705d60b9c08681bd0d86054c36441bd822e043425b814f037a2e1c25785e70b5616d411b8af7071e0db43d58239074d06f6086814f037908ce0a986c283bf080436341bd92462df20d3c7af02a61e6a0c3c1c115b1054e21f832a822f19e40864111890a116a086c2e302a60bac3608793021a06f41738111093e061c08b83e50f15061e171865b0cae))))) (q (q (q (ReplayFast.packedGroup 6 0x3141dc80a589ee02942cf841d07ce0e241c682768773079c349436f890625aa13bc9c512c9079e0f3845d12d609dc4b0432982f6287c17d42eb802e120c4b34277802e259c1b4885501ca120c4ae41e7802e259c4b1836312c1076609c890281d7213c073c13f11c1005e06280e101ce22bc42a803101d6017c5cc8017038b11744b540eb802e25ac07380eb08ba2e620b8c46712d503ee11080ed88ce256a075c0eb126a005c4b580fb08ba258c26f8507002e25ac07388550092038445780ed12ba05c41da824712ca10444818a9507b6249a0b8c4df0b0a138c279895b01e32fe4023c46712c9005e073885501c222bc01880c501e22e6402f80f112c60ef400b896901da257412280e710aa012407088af00d203ac49a80c509be011c27b8193124d03c600b8037881e25a200bc0ed12ba0914073885500920384457803100d203ac49a80c5077e066427c84f709da149c1b7801711c205ec01b826b0389005e075893503320384457806901ce21541df80ed12ba09144b0804910ba138c0b88b99014e011420989030816005c4e780f1005e0d044b28adb043e28120b8c2c310a9011e27084ed09be2584076895d048a039c42a804901c222bc018806901d624d406281d906ba13dc4af819512060404040839112ca10ac023817102e609dc16a895a8103020403f822102e62da44ad41d98772259421589d681f706640ca8969005b1044481402b803a00ac016834708d611a418781e7138a119202bc161042a015a047c2eb087212e426282eb03b22d0c04780fb16f612b426341d988720ca40ec81d1132608444a68327106d022601180888a372fac2a885b30c0e2bdc1258afc8a3311cc130405780ae20ba288c4a31669096e239826d04b628ea287c9e51475143650384af0be215e41ba83168a07033c55745018db2044c3ed446f83b202da201c47317690a3e4c38a52811307bc1718485042a100c0c68b2b0112276423789ab051d0a065b08281136d13fe1388ab283ff126c0ff432d8af2156c2b4832c898f07bc0f6802e806700cc02f41d383a62b1a031c0cf00c50c7e027806f076a28e2184c4c705e626da132c46d06122d920d8c2e3160e08540f78403063e063413281b0865709c419544fb88e626da243c5e70bca16d44d6848689e7032c0b143c5878a003a1d6c3ad071617d2118c5070b0a0eec61a823089cf09c41368766844b09ac11244d9917a20b41b288ba848f258c1dd896883bb23bc474836311d5013602681dc83f311f423541dd83ba091c0fc411f823e249408f88a311ad1356239874e899f0fe40ef449782262c7c24b44c788e62ddc5da44079076101a154c2f1087e125c0a782a88983044c3a044b78eee044c35e43df829e1eda1e8c3df07a112b61bf894c85d30ba40eb802089330a3457f43c590a60cd41e289de83bf0e040ef4119807a28b407383a880e30464038448d89360ac21e3c37f07450dee1bf802e80ab0b9402a4053886e057c029433586f60cd4234415d82ba04640c4433586f60f1c1d1411b86fe0d62010c11b0041015621c8381108a20c40b0833500a90abe24682ae892f053c5be41b1842a06c2246c21b063d121e50c82bb173912161c0801a8113085457f8233011208e2237c215160e11fc0d841d58bce17c42a985650af20cb2088c111095d01ce2388b2680e301c40ea405380e6014a051c19301450b2614282870e3d0af66148ba880e701cc03b8430819b033416441ff83fe0af220dc98b09b106a615f81a887fb0ff4017849b06c2106a185c30b08c70bcc60c445787ca08b21cbc5ed09ae179c2bd8396889b11cc2388752834f11c40d34441966e179a12dc25b0aad10f623884730e9110be2398b8088530e945c34397872e0aec12b442388ba2714234441f88e611c43ae423b883e08ea09dc13b0835107e138841e844b08945ee8b52844f09b4113441f84da1daa1e9c47308e21dc21d2c47308e21c1215cc2b907a60e92187c46b00ea219c01742df87ca16020d8c2d9061e0b640d882de83b7076c4b84419896e30041d44415909a10544a0434589360d1220bcc1108d90f0e4d183c2882b0d944a1440788be11aa183c307086a2c64017440386fe11b21e7cb7b07f90ece098841a86cf0d9c1d9836506d2266a1b3c99710e20d9c4ca4001914220a41b2889f00020f3c0bb88d287fb24dc5d4802e87bf2f14479836511ed0f4e1b4836713050f4641c883c879f23641b288da878b021c1f843c3901e0f8c40a43b390e60d8c43a419183ce06421d5c3ab10a909d641f8275108621021d5c96306ce259a1d3c97b12f20d944304033806600c400043a590c60d8c432439d819e072a13ac36906ca246a0fbc27503ee263443641f7978607da060c0c114810e6e2ef848e865b2eb41968a5287270f8c2388257185a189c2478c05048a066450e438f807a21521bec23507490dd62408b86855b0f941564277818e09da0aac0cf02a90c1e21a830686df012450542ff96760bfa0adc3f902b50d7606a8c5c800b0664002435b88ea2ba218fcb3b063d0d661b083fa867b09bc534433582ca0cd4218849b17250cd60b2843283ab07540c7431d88ee245a182c31d1561076e05780bf03b50bde085833505ed0c0e1818305016d08b6252843f13b90496092822c866b2a9c5de407b88ea01ea195ca4f0ae6) (ReplayFast.packedGroup 6 0xfa42d789670bde26a41e1400792c200140038b99001702ec4b3400786d204fc42a4005800e22bc06d885501be25740518969001624d400b896703ce0314012895b046a0012012c0490332114c1d882fd02c614b427181cb04e2018a002c007115e036c42a804901be25740518969001624d40cc801712ce114c1d880050936031405681eb043a0784168892712be01ac18a8a1a800f028c4b4800b126a066400b896708a60ec40f380c5008e0f9c2d2852d038e0094470800b126a001c055817302ee0202012c01712ce028c4b4800b126a114c1d881e7018a05ec08089608017028c4b48005015e02ac05681cd01d222bc4ae800b11c2009428a8031043e0884052895b124e067c0f5821d02f203d40a84031804a13bc05580ad015e0734457801712ce2b3c4b04025815602b405781cd115e038c0e18854801702ac05680af039a22bc07188550062001424d81e7002e259c05380fd008a079413f833703e2087c4b08395159e13d41a84007883a001c0058927004a22bc0bc88e1008a001420e80070016249c01288af02f2238407e8aac804b001420e800b124e001c0b980dd126a05d447080fd0239002e0038173002e259c0518969076200140558105037a05a44af82d7034a256c00588af01b6037c06e885512ba24d417e8453062a14b41ce400b800a001c0b981bd12be0414055816905ae256c0518969034a005c4b383b1018a002c4ae80e510aa01240e18c5a801700140038173020a02ac0b482d712b606f44af8249014625a40d2801712ce0314110800b10aa038c49a845301f60092005c01712ce028c4b483b1018a012401883b90a61001e00b8967014625a41d881e7018a039c45780d1126a038c074885512ba002c0038963013e104c481812301ee03c449341238062012403485150a2e138c2788aa1056e09a403e40f181d22574071885503ce02942f1409f8146001c4b189690346104c481400b81a224d407480e301ce22bc05189690246027c00582d512c603c44b24123818a005c4b381e7014625a41d880e7115e034449a80e310aa03a44ae844b006217042df84e309da0adc136807c81a3005c4b380a312d20ec406280d082030e545ec885081f7028c4b48199002e259c22980690762079c06285270a5e169c1f384bb071a25ac4b284670492002c27b804f12c5039e00b8967014625a41d880c501ba24d4068c4530332112c2b6852f038d0296002849b015a087c11080a48147005c4b389610146215420484df0b0a04a406640a38146033620789628147258406d80a3115d02960f0895a810303444934005800a02044b180cd115e02944b080a3802e259c072895d06de013c00b8967075e0e54073895f014614aa075c12307cd039e071893501ca2574034835d09d603aa051c01712ce0e540f3841d0146249c215813712c9028e00b8967072a038c49a80a301ea039a052c0cd115e02044b1800510aa029407d8961126a005c4b381e70672040415b8333014e02bc05681e912ba09b42e741238b4628d4094410180622f1a07dc389000a0334457801712ce0e344b283210939029642a8017014a259a066c01712ce0014040896301b6215406e8935014b10440aa89028103103c002c005000e30fc4b14007802e259c4b483e3000e259405580ad015e005c4b38453126a073445780e912ba020411080a4810302ac05680af002e259c2298935039a22bc07188550b9e13bc51a812912c1001e00b896708a624d4074895d015602b405781cd115e038c42a83b103ce0cfc0038c2b0245001e00b8967071a079c1b8859509c609b415b4005802e259c4b483b103ce02044b18007115e001449a80e301d221544ae803101e225941c682d5019a09a443440f181c62154074895d0202005c4b383b103ce031402383e70b4213b407d85ce808f005c1dc8966800b01a4027801712ce0ec40f380c5008e001420540478202005c4b383b103ce09dc42a80e512ba08fc4ad80470b4628d4078404783ce005c4b380c507ce0e340234277802e259c1d881e7018a070c2d183bc8387079c27182c2820325ac175895d01ca03a4027847b10aa24d4034801712ce079c00284df0585001e040896312d2001c4b280db10aa005c4b3896101db0eb42d085930589001e06e89350332037c4ae804f002e259c1d880c5000e138c0b180a5890603b2003c0dd126a066406f895d009e005c4b383b1018a120c4b5846712b6058c0038a350149001e06e893501b621540f38007184102960f3801712ce0ec41ab4081810225a4052810112ca070c42a80e512ba091411f80ed81da25aa0e1c10112ca027c00b89670762079c06281c309be13a42de85a7141d070e0f382c28203005c4b383b1020216842c9801712ce0b144b0410183ce005c4b380c507ce0e2c4b040a58016020645780df12ba005c4b384830389002e00b896712d20ec40f380c500d2002c481804b03460292005c069002e259c4b483b1018a02bc05680a704ee24d407184fd10aa012425681c30016249c4af810110aa00c44ae81e7002e259c06282c309c213b41dc8080895b079c00b8967018a102e2cf83bd87ce0ee61ca896085ab2154018804912ba01a400b89670762079c06280ad071a03341f3821f0442167c4ad81c300162d9449382d512bd09de4b4819900d2005c4b383b103ce)) (q (ReplayFast.packedGroup 6 0x16ec4f285690c561a240d48a3b0cf5039e33680e70c6201ac03680e9011e008c34f8ab70d1103a607386310cda194431f806b00d201b412d867b14c6240434440e78cda01ac03480e701d221ac35040e988e61942073c6a100d601a4585851d0c0e18ac34480e5890a028a045c43907460ea404580dc81a3034401540e387be1e5206ec07706f5036e235832f08d9036614c802a81af08e416d40d194a600da067c08104da2efa066ca4f006d032e57580d9019620ca064c08f001d031e13881a68177127c2878b34817311cc55d40a585f22dba051cb7b00290286172815c800711f4001409f88e608a2040c7150e760204032873681330a3400a80d281031cec38a8081011e1ac4523873881031c0c129873a80ff1fec137876c80f311cc238876d011e203a03ac2e505b1018e03187c90f9a019625785e90a21018e03187cd095e179c2a986d1053a044c3e540638e42023c3a8805f84da002a027c4a5009d011e523800680571ee40238785009219ac4d485e70aca017c00d823301120054015838680bf00dc1858784808f1ee4023804980921ee2027c4ab0bce17b42a284d700972694179831080931d3423984a50956179c2f685ab0a76135c3d2871b04da2d741038c1f06d21eac1e28bba805712943d284ab0bda135c02487ab034211dc01540498f0a19ac0448347032200dc22e8158808f2e1c33584710f56046c022cae1098d00ee0898006806f001c3fc8793148e1b8c541847108e61fb40478760806b10fc5184033865a12c2018c345098d00b62808786804b053c28d401780ca2c1a00ac01b03da07bc0b38385005d00361fb8486800f207c00387d910561ec2003c81f001a201400387f305e21432003c0070eea004624c82ed054a281a006c0070eea00345a287f2801b207c33c87b0800f004400688050352001c3f940118fb211cc55d87b0801b1cfc13787b1001711cc2518308800f11cc5cd87b0800b00344b48961002a21540038005002e274c2728409001500362078007802224d409a800711c2240c006896512c60ed44b0801510aa2e6401d8a9f0b16163c4e984e904b209e200ac011028a24d2008c961002a0094457801112ce114c006896501da0e3a00ac961002200344b2800711c200544578391109e13bc276850b006a005c4b14015805a00440cc800d12ca001c470803312c6005418f80370a1600c45cc4033805a00344b28011076e06640378413002e240c4e9804b00662a8201bc02d002206640068965002a2a4c18f4035805a00344b28011076e0664037804f002a13e2019c0cf071d00b604c800711c2258401d800d12ca00b4481803310aa104c4b18b99013d00ce01689030066271c4ae4033800a090c11f824512be256c4b58075154500b60068965000e238417d803310aa011c016403393a6139404c800711c2258401d800500b2017c05d8b98806304e4022401192d2103c0088031004a00b41d5403192d200144e4402d807a22ba008c01112d1009600388e102f6018a00ac0c9019e0e3c4574011881e258c0068965000e23842088bf900f2240a006c00d004a00da006c00d115e005449a800711c205ec0318961007600c41c4803510aa2e640084025802a24d400688af000e23840bd80630782001400b850909da00941f5400d802a24d40068969033201241cf8967002a24d4006896908a600cc06b83a112c201fc0b981cb062600b426f840910aa134405c85c4801b0034066407f802a24d406b89690066114c0e3400d800e238400a8935001a249c0c9806b010201fc024839f12ce0e244b08077000a028411e80b7036e257c1288171049102861b183af0672013c06b803b09ee2e2a006c08100fe01241cf896712c20d8c1d78015126a035c03b8005036602dc11e841112060654006408180920e7c4b3896106c60ebc00a893501ae0e244b4845301d501fe024839f12ce25841b183af002a24d406b8389000e23841e5837912d200cc0cc8453038e0f9c0b981750b3e249c1188973120501260188967002a24d44b0800711c20124207841112c6240c1d78363153e01e64ea82fa8093005449a803112ce035c4b089690332114c01981c702e6132442a8409005a137a019c02d0a4d00560028015115e00cc1e0839f07dd00ce4b38961005a137c204814510a900b64b085850a0e04a40408962802b051403c8069000e23840028855018e01240bc8927005a0f242078413002a25a4481823d01e6068c50b83bf038900b642a8961000e23844b18b990066137c2c28507153e028412382790059012642a80c7000e23844b0803b000a018c1e08049173200441c483ee8093018c00388e112c200ec155840f071225a4024807e813f2a5c02f4081881e005c4b4406392ce258419d8963081e25a400b850909da21444b0404989de142c00bc00711c2104c00b4047800e238417d850909da213c1c88960806b001c470839f004a22bc27784ed00d203242858047124e00d42098044808f2a540ec4035800e238401a8411008b0bec481403592c6013c00388e1000a25a4123819909f209e411e8903035e0c9a018c3c1000a0faa012c00711c20e241cf884f115d005e5fd890280230b0c0638a6e800f258409f8855006a04f449a80cf0262240c085800700be137c27085070afe0c34090801101f22f241a98389080a) (q (ReplayFast.packedGroup 6 0x27943db8091149e06a43fb409181221edc3ee8291014a1de406cc47314d9029604880a5103211c43db87dd050a0a445ca40a581221f7437d87b701b212a405240d982262072052c0910f6e1f7414286a501121fdc17c80a5041211ac23b869c814b0be414787b68123024425280d90cd21e0c0528089095e1e4409ac5e705160be42b28a0705e60b1a06cc4a5014a02442528b7b0112028a052cb7508e21ea441587d0812302442398291171902463a587570d76098c3b9408188e611c43b7407985f20a8a031c2ed029a134a02bc62f09022aca018c05704a6015c03c80630062129404084af0be215e42f385530532036414181a90eca024403fca5503e6097a03cc0630062015c0f784af0bce154c5bd81ed026900c602b80630e8e2b840f784af0bd22dec24f81ed098e0ac41b0803106fe01e2031c05700c626a421785e5135a179c2b285e900ae127c415874700fe1e2c23180a480ff2dec0448079966a1e8a02bc7a7026e1bc403c805717361f9a02bc1370de2008c09e807f0eda04dc3788079027a1fec25184b117362d844db855b0fce0bb41048057053104de09b813d0ff60cac04041378fce04dc251813d0ff602040d58814826f04dc239876c827b05143f3813d0eda11cc5cd87a6828b04f43b6847302a104f640a81450de21e9c408811302aa1f9c24b8981102604f423883f9089e2c9440741558f4e04dc0d48b9f0f9905160a287e700f205463d384a3035229b43e641458f4e01e45cd413d87f211c40e7880e826f1a5c2388089101d04d614c82830561049e22a8127159904c60448014825320ac2268a82824f0f7416f412588e21162083c185169a041a06dca7501b5048e0c589b1031d048621e8a4f083d0476092826082030334015406380c61e0207ec1ed051a23540f782b081f703ec3fe8471170e201a07dc0fb100e1e6c34780890cf21f8207dc767100e12bc2f385ed0a8a135c398807580ea100a07cc2e5055d03de2398b9a80c301845e040f5895e17c42bc871904e229a424c879081e311cc54140118022140a076c011072503ae0088a2081d3004450b40e7802215ba067c01109f101860d4846100c209ec06780e708be118401c837510dd018603081a904f608ec5e0846101cf00e41d340cf81d201863b684730352020413d80cf0ff6018423b832308e62694112854705da14e4073406180c225fc176845f056903a60d48081019e06a425785e70bda17c42a2853b0af2039c1768a55140e1d9403ac47700ea11aa073c2b503e6081206cc7470cf21d6a069c92b12520d9442340bd817a09f205dc26d1829028e25585e70aa6293c370809f948e1fc203ac20903f901be415875680db1ccc5d5876880d711cc0e0812680d300ac3df80d880cf130438e4057850601d202ac4a10961004600885e701d5004600880ea802b028c06940118aca019c00a801100aa1a6407680890d01015600a806f00d616d457b80110aca0154331869b0c56039a02ac08f00ce022400780ba8023004402b805480231514008806900da192c111826b0c750156324864100de01ac2da8af70c9e159428f80690c562c2c32280550c35015e03480f7002100562f8857901ea0054037806b0b6a2bdc2b285530a8a147c008806901e2193c3208a3b0c562c2c14e86430c8a0bdc30d4015871215942a9851f00ae005451d862b01d2008c33840158b6a1594008806700da195404f89a7002a196202bc38900ae1594008806700d601b404c82cb0cb1015e032805681eb0e242b285530a8a019c078864b0cca28ec315867701321a02078c06900da30ba008c057002212ac252805681db18ac33240bb8b6a1594035806f013e03b431580ba81db16d42b286810c56027a074c06b00d21874585867681772bdc342409f80d601bc05d4011802203a42f385e5135a15ec03380ed08ee03c432a80a50cb20224331809f0cc103c607485e701e2154c0338089002a2c3406940f18aca18ac2a98a3b0ce103b607485e70aca03d42f385650c5615ec28f806b00d203b40788b0b160e1a0207ac06b00da195458382cf0cb103b658380ec81e32c1c31040e981d2190c2f3855314761902074c4730882015a05dc66515ee199a008c0110bce1514034806d017618d407880e90c8103c62f385b50af601ac037806900562c5c59086630192199a05dc5e70352159431585450c6e03c43228473017503c62b2862b0af6147c035806901da1884585868081db023c33f8afb006d02ee034806d044d0046008864708e601a403680eb0bce151411540118176015c00880f481d712bc02b40bb8cba19cc034806d0176191c239850f0a8e08aa05dc67300ae019c287856701e206c405d868c81d311cc11340e7814619fa04fc06f00d206d202bc0e70d22015c318806900da03a4328809f0a96148c07640e981d6039c34880e50d1203a42b281ad0c7d03ae02b863101ce1a4435180eb01db05fc35440eb80d601bc28e85b315ee1a8202bc6a90cda015c35180ed0b7615a4075862b0d1103ae07580230ca1015e07380eb0ca203e402b868881f319b4035806d120103ae33680e70d22128c07540f58cfa01ac03680f481ef01b42a2809e81eb240432e40f18cfa18ac32e40ed80d601bc59040eb80d201b404f8473136903a6315866c81cf039c354866d0d4601ac0378b210b6e) (ReplayFast.packedGroup 6 0xcc2004c04905ce07bc0f6802303ae024453b822f00e202fc60e80c100a60024259812280e30124048821114ee075c17380710092024453b81d7004607bc0f683cf052e055c083407183de07b45bd843700a601c40c584c707b60d62048c08f00462dec235846d03f2245423f82bd02b60e1a024c031095e179c2da809100060f14008804903ae0ba421c8a7503e20464235846d03ca085c22e836d093a0fd421084270876053460680c307da04ac0dc830503ed01260188091078a00442528a5b095e179c2a98048812f119418e813a81232e1c094843c80cb115c0804019803228140c1403b80ca0244072809100ca00ec008843f03ea2c1a048cb87074a00c4042803a80cb0244032867901221abc523872a80cb019404784af170e179c2a9809108e6293c3804065812212bc2f38553149e0194394409180762e1c2388717006202161f283f3045a10ec040c19d0021013e06480108077013c04284af0bce154c01586b700760342027c085095e17a424f804f01021864265847301121aaa040c0850d5a0194359404f8102013c5bd80990851013e0488b7b0112013c25785e70aa603c414e81130e0d02460d48080809f1c4c02786fe810b00ac042809116be19e401b409181221c2c015873d08ea2a0a048c4af0bce154c0118100810b020401584af0bce154c0d480cc81030204042870f01461c42042c2c912dd0206040849f005618f4392850f166a022439e4081893e00ac38580d90e49004e109801280eb11dc03a407d885a004203ac845002101be1a5803080db0914127820480a30a3400a400580da054c036813900da28b4062803d095e17b42c885ef0b8e01642f38553007200144e3803100a201bc03e8363075e2504486897901e6065403a407d92f6250c48788bd048203cc0ca80e907b20ca202cc05900620dac1aa8139027e01f455281dc80fb00e400289c7154a25144be891101aa0904079819501d200f41dd88bf08aa0ca203ac24101d101b6018806d095e179c2a98007149e20ac54187bb08e211cc22b87cf0eaa1214008406d895e179c2a9806d00df2c3461f406d806207dc03e806f00da076c19a897080db12bc2f380510216154c018807500d901f603e89eb187d01f601883e903ed01be25785e700a212bc2f785c70bce154c523803100de26ec03ac10b0376052c586840c80df042c25785e70aa6293c1898031006e0b84037814b00da104c206809703ee14a41f4851309da0e2451f884f01a6136416b82d300860fb417f406f83ae20ac36b406d8296104c20a40518302253a025c435002101260248a3b008e1b5a010c26b09460a02008c0510022008439184a709b61c62010c051002201bc01087c51352179c2a9806f14761e72010c27100a2004404884af0bce17b42f8854509ae15e453480210f7a008c0258756804309c41078050802302440088051095e179c2a98023004201bc3ce8a4f0fc5008602884af0bce154c0368271004101b638c8a4f0e59008602884af0be215e418b82ed0122023c07a8051095e179c2a98299149e125404287ea8023014425785f10af2179c2a9806f00da02ec3b4870915b20c5c1768011012206ec3a58299149e0a0c3af82e505b2086c01081f08023014425785f10af201bc3b4831715b2065c32685ed09ae14ec04881730ede0204063848f0912081c1eb8251002101be03a807d00a2029405d875f035201ba05dc25300a10296018805100921c64156874a80eb014403e80a5095e17b426b85e70a8a1c6403a874a814b19e4028407d80a20244047821f094a05cc01184af0bce17b42f285ef0af6135c4d685c7014a02ec33c86830fd600dc238825707c6069c1cb847908ee11ec139846906da00c41cc8ac1069a01f422284ed019d02ee048808f00561ea41cb803106961eba052c0510e3219e439640a3826a12ba028c0a50122008c3db87f70146014440c40a58ef20a44051881900620f8405d8744814702943fb80a3098a024405287f70062023c3bc8473035220843ee87b707ca1d14136819b147502960188091011e1de441083e50f6e11cc3a2826d0336293a051c9bf0121027e1f080308123027c048879d0dd6202c52380fa813f029404f86c70382028c3c882f106321eda04fc0a50146027c370832b0d69027e0e08137013e1fda09bc28705e21552052c02b0122028c01b88090df2075425788208147029405181370f061f7452387d6826f04dc052813d0122054440484ff005505464d485f10af2024441581870f3904f609b8091014a202c3db882104e224bc40e4137814a028c04881370f3a202c41587c4826f1c8c3a289b90e85029604886eb01461b5436384ff0d69028e05186fb01460294146877911aa04c2052c7b70122128c405806b1041028e07e8091093e028c363802b0e9601ac3ce40a384a61aec52387728123024405280a3095e179c2a9802b0df2001c5f581a9006d028e04881a9026e029425280a2826f029404884af0bd20a44334820b0e9607bc0188ae1094a158421d81ed025a0ff2052c8210f6e04dc3fb8287014a1bec048829f103a044c5f589e90aa211c44d6881915c207bc20d816f057e04b446788d1144a14242c985b108f204f41b9847711da051610680dc827b0afc25f847905da0dcc50180dd11d904de0d48090814b1de423982910996)))) (q (q (ReplayFast.packedGroup 6 0x128401a4063819e01bc015405d829a12844ba836d08d211dc4f3403f813e123a010c005004211cc02180a915760302010c00508e6010c02084a1000a0b94258855b00ba00fc05d8b0d0041017601180e50082128455a4043804606a4072800500ba0304005804280bb010403b800581120f5401180110146021c0d480650136025c02e8439000a018c00c40898046026c008843f010e028c04480d1087200640a689af16c5022601180110146026c037c43f00de27c2043c4c5004626fc04480410942021c23b80c8810f26fc04380898046039a043c01100820fdc250802317e2026c21f89bc80ef0b9414684a104de2d8417682d9041213ea020c03b0046028c136800b0159004607e80108033008c17289db16f601dc05781d700822e8400c810880ef0b940118b7b0242047c0c5804100ee0fb40448011010e0acc1a083430156045c1d9818881130b944ed809501120a54045407785ca008c0088077022e0c0458280bc80ef04841728b7b023e062402089db00ee03fc23682d1093901de1728b7b0242047c0c58189008201dc06f89db05b60cc414a812f07f901de5bd8121016e08e40e9401181b6028403b80a7016202cc05a83250021028617280db09720484050810702da0042090c2e50432309c16e40a181b603e417289db02420104050802e8243131408fc1d108dd03e607c81010221032602e89e6802303f406d801080fb01d426e406780ce0322014c10f0096105c088807d0052160a08dc0f3091d04660158049000601ac02c403187ca00c208bc41d08a100462188010822310cc008410f87020042083c383002104160b2801082030e1400840fd82c2004207cc3ff002103d6200801081b710dc00840d787f20042044c2e101ad01ce5bd8130802f2dec00b401396f60222001c013019e02b4079802b0006012412680308007000c00980cf01e602b443e802b01b610ec03940db961e0db412e803080070044001802a802707bc04780db011200ac0018011086a0e040098307096a04141e740ef809203bc238808f019d03ce23880cf005603bc06d8089011e07bc0018011086a0e0400982a7096a04cc597400d88760032071c26d008d00261f180ce80070024079887d000602b2004c08f019e0024056400387ee000c04780cf001317540184003817e10fc20e804901c609540a182a908e202ec06082bf019e07bc5708117125a000c295845d14060022079c0f3018210fc06d8215035227b405d84a9097a183426b808904ae033a079c049038210fc06d887d024a0224067402d8ae205f2000c0010059019e000806681c7000407140f180021402077c00109a903ae00084b681d300041e140e780020f4a072c00104750176000805c81c3000461d40db800219ba06cc0010fc90356000881681a700043ea40d180021dc2067c0010f59033600088008197000440d40c980021ae2063c0010de9031600086fc8187000435e40c180021e8205fc0010f2902ee0008786815b00043d940a980021f1a052c0010fb5028e0008776813700043bd409980021daa04bc0010ca5024600087de810b00043f7407180021d8a036c0010fe901a6000868680cb00043ac406180021b9202dc0010e5d0166000874e80a70004386404980021b2a023c0010e39010e0008734807f0004393403d80021b6201dc0010e8100e600086f680330d7c1bb83fa801f057c008400d887e0202002cad5078e03e2000c0050002003c0f7800d165e0a3425785e70aa6048459b400d8002003c01f81ef000a004421183e9006207dc25785e70b5600ec15f827b0572139c300800d04e21ffa007c001000a003c502801901b5003e5bd8031095e17bc2e385e70aa62b8407e81ed098e0404246836113ee2cca000c00515c200040f7800308ba07b4004cae116f600bc06e83fa800705142344001800a000c0008061099e101c5008ac3025a126c2828c0917ca11742354001800a00c425785e70aa6000424d828d03be019400840018012001415f8b2f002212741fa827b025a00040018b7b006212bc2f6853b053e00ec5af81e3001e2dfc0ff81f308c200e4158820507a20d9c13a80430196051c12180f301de10640738abe801f12bc2f6853b0bce16ac2a9803b05da0c0c062893113f6281c003802b008e18a4224844700da044411b834f06920a64087828901d500265978011093a0fd425785e70aa6121c0804001800a2b8400183f1001202b4000845d08d62d941468c3e80030014570800307e2038400483c513860044007897118a62a941ea8031095e17b429d803b1666126c15f8141007a07cc203820516be05ac116800104e21bb201ec00508ca11dc1338b7e801f0014570800307e200240568061080e133c4e18b6508d62804096845d17c900265bd811b098d001601d8191006212bc2f685ef0b22171c00482c1000a00ac1f2845b03760164007808507d1003e0fb88a908ba02a404d846a801300c425785e70aa62dec0248009007a003c044801108ae01a201ec009009207bc0f6821f062600ec01884af0bde171c2f685910bce154c0c883e9007a0d5422e8423079e106c2358b07061e29dc1178069020a0f941b5845508b6016c0dd8199023e13344588203117100f61f48191009207bc0f68031079e126c01e809703ed00f601e8153138e28b41008a090292) (ReplayFast.packedGroup 5 0x745bd8471005a04040174031803e0a3c17c804501a500be0f784c7005603cc5708021149e034c0e48550805b035c21d84710026035400e8025003611a4236802108ee082424e80e9050611542e585c90aca26b416684bd01e605342d8811101b6007a009c01d009e0074079808f002600b42ac8028805b00b401285c7021900b600e80f3011e004c1ea80290ab216bc017802d06da0df4236402f80da01045b9402d803a004c0798025011e00a42a885b3087e00d2014ca4f00820a7200ec03d08e6028c0738025006200a4087841708da07ac00e402987ee17641b68264804b11cc012809b011e00b2012c0f3004a2dec0168013005e001a012c47301ce028c07980c3007a01c401280d7005100be0628037005e0094025402f83de2fac0128551021e181c236820904262bf40a680f9022203d4017402b80e600ac00d402d88e2032a00ec0d70939005e10a82ef05260a54583801b079a0b8c16e8b7b005a005c082801d011a037200ec093003a0aca016c21505de0a5417182dd003602ac0418c0b005704040c640158006004c028802b002a029402b80fa802b000c25184cb13ca004c00a402b8056000c2518215002611ac0168477002a18bc4f28b3501a500ae0118003054200aa01ec0110003000401e847300120394005806704c100f601e80018352000201ec00901d60004146829d0132155c2a9853b0ae2014c072807f040900ae55d803c800300040048519014601945c28b9f095215442ac80e7135a16bc5b98081021e2cc2000c00901d602e4000401f81aa044c063400980120124079805910fa17fc2e3802b003e010c22a401f81e621f42fe84d708a610fc00f80f301c6122a00fc0f310fa01d400f80ce80130174031802b00de03cc43e85ff0b8e116c006800880df03cc43e8125019e01f40d484a90175018e01580f310fa17fc2e38b3880bb21f408c80c0806300c404d4043806200aa00fc5fd0b360d6c125801e80830184089806c802b2c3400a4035959a10940a78038805b11c4066402188e2021200cc01908e210e400c8021002205cc04280ef050e033417880e70922082455e89b30aca00b200cc011003203045cd80d88033036c43e8021006a0104008801905e2040c01b404190fa008400880db00da03ec1788018801300240154035802210e40678b9b010900662fb89ad147a124c00c402181b610fc21c80cb002200dc2388b9b005500664de82bb09850046008800502e600640778047005609b421f8031073500660028473000a008401a84390032010c008804100ba00c403740358086004402080050046039c0748063006a01be05c8090806b)) (q (ReplayFast.packedGroup 4 0xdc0b9806909460004189800f0b32172c2eb80ec801300f4004801d00be01c2004c00f1736016a002c4a3001e29ca000c0010016002400280e1001e2604009400b8012001400080e1001e26040084001800a0024251800f00020054258855b00510006002800f00122e6c00582a100020182005c0190016002400280390946003c00a80a309620274035807b0af2153417a811d0635002e005806c803309c401d4009815a0304002800300b2003c4538571067a002405f4011802a0362005c0fb000a00e4007887d006602b2002c00b000a003c008807117360162008c0190d4d002e10f803d0016030407b80d88017004400d800f001609bc04e82f1010a128c007826f0b32175c01f401b802202fc056833d0af2003c02a400b801621f400d8021018201641788b608043002c00ec00f1735006e43e800b001e2744001400b811e004406c807104de02fc005805a802700f406c4009802a0022007c01d004a11c400980d5001e11c421f80f300420214011801b018e0db40fd402188e2009c52781150aa215642d985af0b8e049c11b400f88e2004c06a801d004a11cc5bd802d03de00ac0798021050e293c2a885590aba171c074845508b6110c222802f098e003c57080c70062007c06981bf009a16c403c402f82020d62016c43b0026) (q (ReplayFast.packedGroup 2 0x46a001c00300030074000800900820012000c00103520024251800f0962156c0058007018a2fb4048400b8012128c00785990bae000401e81a9042a002c07889ed09521374302800d05da007c00b83e316f20802005c4a3001e12c42ad803d05360a0c0394009803a00240118001000a042c0eb8b43010a) (ReplayFast.packedGroup 0 0x300020164023826d10fa003c2cc85d70086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18857 : (runProg 6 (evenMask 217) (s18857,get4 s18857 0) p18857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h76 h84 h90 h98 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u115 := (R (R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120) u124 124)
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u18 := (R u82 Z864 82)
  have u51 := (R u115 Z2613 115)
  have good : Claims4 f s18857 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5606 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z964 u84 84),(R u121 Z2128 121),Z3878⟩,⟨⟨Z270,Z6885,Z270,Z270⟩,(R (R Z1234 u84 84) u120 120),(R u56 Z2882 56),(R Z4383 u106 106)⟩,⟨⟨(R u65 Z424 65),Z7195,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1582,Z3390,(R Z5059 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7698,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u117 Z1905 117),Z3635,(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5821 u112 112) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1079,(R (R Z2316 u46 46) u61 61),Z4067⟩,⟨⟨(R u7 Z315 7),Z6925,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1358,(R u62 (R u57 Z2971 57) 62),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z7299 u98 98),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1638,Z3454,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z7803 u98 98),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1959,Z3690,(R (R Z5350 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6757,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1135 7),Z2405,(R Z4191 u90 90)⟩,⟨⟨(R u71 Z332 71),(R Z7009 u98 98),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4938 u90 90)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z7445 u28 28) u98 98),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R u65 Z1698 65),Z3521,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩,⟨Z774,(R u71 Z2007 71),Z3753,(R Z5429 u124 124)⟩⟩,⟨⟨⟨Z164,(R Z6829 u28 28),Z164,Z164⟩,(R u71 Z1172 71),(R u116 (R u115 Z2649 115) 116),(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u71 Z364 71),(R Z7097 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1530 126),Z3352,Z4971⟩,⟨⟨Z635,(R (R Z7589 u28 28) u98 98),Z635,Z635⟩,(R u115 (R u107 Z1805 107) 115),Z3579,(R Z5228 u112 112)⟩,⟨(R u82 (R u65 Z840 65) 82),(R u56 Z2042 56),Z3835,(R Z5511 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5625 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1023,(R u108 (R u107 Z2216 107) 108),Z3882⟩,⟨⟨Z289,Z6890,Z289,Z289⟩,(R u57 Z1244 57),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z4415 u124 124)⟩,⟨⟨Z436,Z7241,Z436,Z436⟩,(R Z1601 u127 127),Z3424,(R Z5065 u84 84)⟩,⟨⟨Z701,Z7713,Z701,Z701⟩,Z1924,Z3645,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6715,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1100 u30 30),Z2332,(R Z4093 u112 112)⟩,⟨⟨(R u71 Z319 71),Z6939,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1368,(R u63 (R u57 Z3031 57) 63),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z7354 u28 28) u98 98),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,Z1646,Z3470,(R Z5104 u84 84)⟩,⟨(R u71 Z736 71),(R (R Z1976 u98 98) u118 118),Z3707,(R Z5365 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6772,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1143 7),(R u63 Z2417 63),Z4211⟩,⟨⟨(R u7 Z336 7),Z7021,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1470 u30 30) u61 61),Z3319,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z7454,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,Z1714,Z3531,(R Z5197 u90 90)⟩,⟨(R Z781 u12 12),(R u71 Z2016 71),Z3758,(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6840 u28 28) u98 98),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1183,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4284 u90 90)⟩,⟨⟨(R u71 Z368 71),(R (R Z7129 u28 28) u98 98),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u126 Z1542 126),Z3359,(R Z4981 u106 106)⟩,⟨⟨Z646,(R Z7594 u28 28),Z646,Z646⟩,Z1831,Z3596,Z5239⟩,⟨(R u65 Z851 65),(R (R (R Z2077 u100 100) u112 112) u120 120),Z3860,(R Z5532 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1053 117),(R u108 (R u107 Z2222 107) 108),Z3886⟩,⟨⟨Z294,Z6894,Z294,Z294⟩,(R u121 Z1277 121),(R u57 Z2936 57),(R Z4463 u124 124)⟩,⟨⟨Z458,(R Z7252 u28 28),Z458,Z458⟩,(R Z1605 u127 127),Z3430,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨Z705,(R Z7749 u28 28),Z705,Z705⟩,Z1931,Z3656,(R Z5332 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6724,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1105,(R Z2345 u125 125),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z324 71),Z6966,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1375,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z7372 u98 98),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1653,Z3498,(R (R Z5117 u84 84) u106 106)⟩,⟨(R u71 Z745 71),(R u7 Z1986 7),Z3715,(R (R (R Z5375 u90 90) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1149 7),(R (R Z2451 u112 112) u127 127),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z7058 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1484,Z3328,(R Z4954 u100 100)⟩,⟨⟨Z620,(R Z7465 u98 98),Z620,Z620⟩,(R Z1735 u50 50),Z3563,(R Z5210 u100 100)⟩,⟨Z787,(R u71 Z2022 71),Z3763,Z5456⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6848 u98 98),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u56 Z1200 56),(R u62 (R u56 Z2786 56) 62),Z4315⟩,⟨⟨Z387,(R Z7145 u98 98),Z387,Z387⟩,(R u63 Z1557 63),Z3376,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z651,Z7613,Z651,Z651⟩,(R Z1894 u53 53),Z3615,(R Z5266 u124 124)⟩,⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3864,(R Z5543 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5730 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u117 Z1064 117),(R u107 Z2233 107),(R Z4052 u84 84)⟩,⟨⟨(R u7 Z305 7),Z6900,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R u57 Z2948 57) u61 61),(R Z4515 u106 106)⟩,⟨⟨(R u76 Z467 76),(R Z7271 u98 98),(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3447,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u7 Z714 7),Z7776,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1948 u46 46),Z3672,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6740 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u82 Z1119 82),(R u126 Z2394 126),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u71 Z328 71),Z6987,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1391 u123 123),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z7427,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R u1 Z1663 1),Z3510,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩,⟨Z754,(R u7 Z1993 7),Z3739,(R (R (R Z5401 u90 90) u112 112) u124 124)⟩⟩,⟨⟨⟨Z141,Z6811,Z141,Z141⟩,(R u71 Z1165 71),(R (R Z2478 u46 46) u64 64),(R Z4259 u90 90)⟩,⟨⟨(R u7 Z344 7),(R Z7074 u98 98),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1495 u125 125),Z3337,(R Z4964 u124 124)⟩,⟨⟨Z628,Z7482,Z628,Z628⟩,(R Z1788 u51 51),Z3569,(R Z5220 u124 124)⟩,⟨Z798,Z2035,Z3828,(R (R Z5466 u106 106) u112 112)⟩⟩,⟨⟨⟨Z247,Z6864,Z247,Z247⟩,(R Z1229 u84 84),(R u63 (R u56 Z2833 56) 63),(R Z4362 u124 124)⟩,⟨⟨(R u1 Z402 1),Z7157,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u63 Z1566 63),Z3384,(R Z5029 u112 112)⟩,⟨⟨Z657,(R (R Z7689 u28 28) u98 98),Z657,Z657⟩,Z1899,Z3619,(R Z5290 u124 124)⟩,⟨Z938,(R u121 (R u107 Z2121 107) 121),Z3874,(R (R Z5570 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5609 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z976,(R (R Z2157 u44 44) u46 46),Z3879⟩,⟨⟨Z285,Z6886,Z285,Z285⟩,Z1235,(R u56 Z2888 56),Z4389⟩,⟨⟨(R u65 Z428 65),(R Z7217 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1590,Z3412,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨Z687,(R Z7705 u98 98),Z687,Z687⟩,(R u117 Z1911 117),Z3641,(R Z5319 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1097 u18 18) u30 30),(R (R Z2318 u46 46) u61 61),Z4068⟩,⟨⟨(R u7 Z316 7),Z6927,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1363 u28 28),(R u62 (R u57 Z2972 57) 62),(R Z4643 u124 124)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z7300,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,Z1639,Z3456,(R Z5094 u84 84)⟩,⟨(R u7 Z723 7),(R (R Z1971 u98 98) u118 118),Z3691,(R (R Z5352 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6759,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u7 Z1137 7),(R u63 Z2409 63),Z4195⟩,⟨⟨(R u71 Z333 71),(R Z7011 u98 98),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1447,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4939 u90 90)⟩,⟨⟨(R u76 Z589 76),(R Z7446 u28 28),(R u76 Z589 76),(R u76 Z589 76)⟩,(R u65 Z1703 65),Z3524,(R (R Z5165 u84 84) u112 112)⟩,⟨Z778,(R u71 Z2010 71),Z3754,(R Z5433 u106 106)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z6831 u98 98),(R Z166 u12 12),(R Z166 u12 12)⟩,(R u71 Z1174 71),(R u115 Z2658 115),(R Z4271 u90 90)⟩,⟨⟨(R u71 Z365 71),Z7119,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u126 Z1535 126),Z3353,(R Z4972 u112 112)⟩,⟨⟨Z638,(R Z7590 u28 28),Z638,Z638⟩,Z1819,Z3589,(R Z5233 u124 124)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u56 Z2044 56),Z3854,Z5513⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5630 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1044,(R u108 (R u107 Z2217 107) 108),Z3883⟩,⟨⟨Z291,(R Z6891 u28 28),Z291,Z291⟩,(R u57 Z1248 57),(R (R u56 Z2902 56) u64 64),(R Z4422 u100 100)⟩,⟨⟨Z440,Z7243,Z440,Z440⟩,(R Z1602 u127 127),Z3425,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z702,(R (R Z7741 u28 28) u98 98),Z702,Z702⟩,Z1925,Z3647,(R (R Z5328 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6716,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1101 u18 18) u30 30),Z2336,(R Z4094 u112 112)⟩,⟨⟨(R u71 Z320 71),Z6941,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1369,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4904 u84 84)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z7355 u28 28),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,Z1649,Z3471,(R (R Z5105 u84 84) u106 106)⟩,⟨(R u71 Z739 71),Z1977,Z3708,(R (R Z5366 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6774,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1145 7),(R Z2423 u43 43),(R Z4215 u106 106)⟩,⟨⟨(R u7 Z337 7),Z7030,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1471 u30 30) u61 61),Z3321,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u76 Z593 76),Z7456,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1723,Z3533,(R Z5200 u90 90)⟩,⟨(R Z783 u12 12),(R u71 Z2018 71),Z3759,(R (R Z5444 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6841 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1193,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u71 Z369 71),(R Z7130 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u126 Z1546 126),Z3372,Z4983⟩,⟨⟨Z647,(R Z7596 u28 28),Z647,Z647⟩,(R (R Z1843 u44 44) u52 52),Z3611,(R Z5245 u124 124)⟩,⟨(R u65 Z854 65),(R (R Z2078 u100 100) u112 112),Z3861,Z5534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5685 u100 100) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u117 Z1056 117),(R u108 (R u107 Z2224 107) 108),(R Z3903 u84 84)⟩,⟨⟨Z295,Z6895,Z295,Z295⟩,(R u121 Z1279 121),(R u57 Z2940 57),(R (R Z4485 u100 100) u112 112)⟩,⟨⟨Z459,(R Z7256 u28 28),Z459,Z459⟩,Z1606,Z3443,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z7753 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1934,Z3663,(R (R Z5333 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6726,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u82 Z1107 82),(R Z2346 u125 125),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z325 71),Z6983,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1378,(R u126 Z3202 126),(R Z4910 u84 84)⟩,⟨⟨(R u76 Z578 76),Z7378,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1656,Z3501,(R Z5119 u84 84)⟩,⟨(R u71 Z746 71),(R u7 Z1987 7),Z3733,(R (R (R Z5380 u90 90) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6788,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1158 71),Z2463,(R Z4248 u124 124)⟩,⟨⟨(R u7 Z341 7),(R Z7060 u98 98),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1485,Z3331,(R Z4956 u106 106)⟩,⟨⟨Z621,(R Z7467 u98 98),Z621,Z621⟩,(R Z1736 u50 50),Z3564,Z5211⟩,⟨(R u76 Z790 76),(R u71 Z2023 71),Z3823,(R Z5457 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6849,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u56 Z1201 56),(R u62 (R u56 Z2787 56) 62),Z4319⟩,⟨⟨(R u1 Z389 1),(R Z7147 u98 98),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u63 Z1560 63),Z3378,(R Z5002 u106 106)⟩,⟨⟨Z652,Z7636,Z652,Z652⟩,(R Z1895 u53 53),Z3616,(R Z5269 u106 106)⟩,⟨Z917,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3866,(R (R Z5544 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5736 u112 112) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u117 Z1067 117),(R (R u107 Z2241 107) u123 123),Z4055⟩,⟨⟨(R u7 Z306 7),Z6906,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1311 u28 28) u30 30),(R u121 Z2963 121),Z4523⟩,⟨⟨(R u76 Z477 76),Z7273,(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3449,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨(R u7 Z716 7),Z7777,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1950 u46 46),Z3675,(R (R Z5342 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6741,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1126 u118 118),Z2401,(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R u71 Z329 71),(R (R Z6993 u28 28) u98 98),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1392 u123 123),(R u63 Z3231 63),Z4929⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z7435,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R u1 Z1666 1),Z3512,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨Z758,(R u7 Z1995 7),Z3741,(R Z5421 u106 106)⟩⟩,⟨⟨⟨Z157,Z6813,Z157,Z157⟩,(R u71 Z1167 71),(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4260 u90 90)⟩,⟨⟨(R u71 Z361 71),Z7075,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1496 u125 125),Z3339,Z4966⟩,⟨⟨Z629,(R Z7568 u28 28),Z629,Z629⟩,(R (R Z1790 u43 43) u51 51),Z3570,(R Z5223 u100 100)⟩,⟨(R Z808 u112 112),(R u56 Z2036 56),Z3829,(R (R Z5471 u106 106) u124 124)⟩⟩,⟨⟨⟨Z267,Z6875,Z267,Z267⟩,(R (R Z1230 u84 84) u120 120),(R u63 (R u56 Z2834 56) 63),(R Z4363 u124 124)⟩,⟨⟨(R u65 Z418 65),Z7158,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1574,Z3385,(R Z5034 u124 124)⟩,⟨⟨Z663,(R Z7690 u28 28),Z663,Z663⟩,(R u117 Z1900 117),Z3620,(R (R Z5296 u112 112) u124 124)⟩,⟨(R Z940 u51 51),(R u121 (R u107 Z2123 107) 121),Z3875,(R (R Z5596 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5610 u106 106) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z2159 u44 44) u46 46),Z3880⟩,⟨⟨Z287,Z6888,Z287,Z287⟩,(R u57 Z1239 57),(R u56 Z2894 56),Z4391⟩,⟨⟨(R u65 Z430 65),Z7239,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1591,Z3413,(R Z5062 u84 84)⟩,⟨⟨Z699,(R Z7707 u98 98),Z699,Z699⟩,(R u117 Z1914 117),Z3642,(R (R Z5320 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6313,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1098 u18 18) u30 30),(R (R Z2319 u46 46) u61 61),(R Z4074 u100 100)⟩,⟨⟨(R u7 Z317 7),Z6935,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1364 u28 28),(R u63 (R u57 Z3019 57) 63),(R Z4644 u124 124)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z7302,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,Z1640,Z3458,(R (R Z5095 u84 84) u112 112)⟩,⟨(R u7 Z725 7),(R (R Z1973 u98 98) u118 118),Z3692,(R (R (R Z5356 u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6764,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u7 Z1139 7),(R u63 Z2411 63),Z4199⟩,⟨⟨Z334,(R Z7015 u98 98),Z334,Z334⟩,Z1461,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z4941 u90 90)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z7448 u28 28),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,(R (R Z1706 u98 98) u113 113),Z3528,(R (R Z5170 u84 84) u124 124)⟩,⟨(R Z779 u12 12),(R u71 Z2012 71),Z3756,Z5435⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6832,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u71 Z1175 71),(R (R u115 (R Z2665 u113 113) 115) u123 123),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u71 Z366 71),(R Z7120 u98 98),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 Z1536 126),Z3355,(R Z4977 u124 124)⟩,⟨⟨Z641,(R Z7591 u28 28),Z641,Z641⟩,Z1822,Z3591,(R Z5235 u100 100)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u56 Z2047 56),Z3858,(R Z5519 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5636 u112 112) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1046 u53 53),(R u108 (R u107 Z2219 107) 108),Z3884⟩,⟨⟨Z292,Z6892,Z292,Z292⟩,(R u121 Z1274 121),(R (R u56 (R Z2903 u52 52) 56) u64 64),Z4427⟩,⟨⟨Z447,(R (R Z7249 u28 28) u98 98),Z447,Z447⟩,(R Z1603 u127 127),Z3427,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z703,(R (R Z7743 u28 28) u98 98),Z703,Z703⟩,Z1928,Z3649,(R Z5329 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6721 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1102 u18 18) u30 30),(R Z2342 u125 125),(R Z4113 u124 124)⟩,⟨⟨(R u71 Z321 71),Z6945,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1372,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z7359 u28 28),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,Z1650,Z3472,(R Z5107 u84 84)⟩,⟨(R u71 Z740 71),(R u7 Z1981 7),Z3710,(R (R Z5371 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6783 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),(R u107 Z2438 107),Z4221⟩,⟨⟨(R u7 Z338 7),Z7042,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1472 u30 30) u61 61),Z3322,Z4952⟩,⟨⟨Z599,(R Z7461 u98 98),Z599,Z599⟩,Z1725,Z3534,(R (R Z5201 u90 90) u112 112)⟩,⟨(R Z784 u12 12),(R u71 Z2019 71),Z3760,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6843 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u56 Z1195 56),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z7131 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1553,Z3373,(R Z4984 u112 112)⟩,⟨⟨Z649,(R Z7605 u98 98),Z649,Z649⟩,Z1871,Z3613,(R (R Z5256 u100 100) u124 124)⟩,⟨(R u114 (R u82 Z897 82) 114),(R (R Z2079 u100 100) u120 120),Z3862,(R Z5535 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u117 Z1058 117),(R u107 Z2226 107),Z3923⟩,⟨⟨Z296,Z6896,Z296,Z296⟩,(R u121 Z1280 121),(R u57 Z2941 57),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z460,(R Z7265 u98 98),Z460,Z460⟩,Z1614,Z3445,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z7769 u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1937,Z3665,(R (R Z5338 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6732,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u82 Z1108 82),(R u126 Z2382 126),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u71 Z326 71),(R Z6984 u98 98),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1389 u123 123),(R u126 Z3203 126),(R Z4913 u84 84)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z7413 u28 28),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,Z1657,Z3503,(R (R Z5125 u84 84) u124 124)⟩,⟨(R u71 Z748 71),(R u7 Z1990 7),Z3735,(R (R Z5390 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6808 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1161 71),(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4255 u90 90)⟩,⟨⟨(R u7 Z342 7),Z7061,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1487,Z3333,Z4958⟩,⟨⟨Z625,Z7469,Z625,Z625⟩,Z1765,Z3566,(R Z5212 u106 106)⟩,⟨(R u76 Z795 76),Z2030,Z3826,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6851,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1203,(R u62 Z2792 62),(R Z4322 u100 100)⟩,⟨⟨(R u1 Z392 1),(R Z7151 u98 98),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u63 Z1563 63),Z3380,(R Z5010 u124 124)⟩,⟨⟨Z653,Z7667,Z653,Z653⟩,(R Z1897 u53 53),Z3617,(R (R Z5270 u106 106) u112 112)⟩,⟨Z919,Z2083,Z3868,(R (R Z5549 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5766 u106 106) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1070,Z2295,Z4063⟩,⟨⟨(R u7 Z308 7),Z6916,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R (R u121 (R Z2964 u113 113) 121) u122 122) u123 123) u125 125),(R Z4546 u124 124)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z7277,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1633,Z3451,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z7800 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1952,Z3677,(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6743,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2403,(R (R Z4164 u84 84) u112 112)⟩,⟨⟨(R u71 Z330 71),(R Z6994 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1393 u123 123),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4935 u124 124)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z7436 u98 98),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,(R u1 Z1669 1),Z3517,(R (R Z5141 u84 84) u112 112)⟩,⟨Z768,(R u7 Z1996 7),Z3750,Z5423⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6822,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u71 Z1169 71),(R u116 (R u115 Z2645 115) 116),(R Z4263 u90 90)⟩,⟨⟨(R u71 Z362 71),Z7077,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1497 u125 125),Z3341,Z4968⟩,⟨⟨Z631,(R Z7578 u28 28),Z631,Z631⟩,(R (R Z1791 u43 43) u51 51),Z3572,Z5224⟩,⟨(R u1 Z823 1),(R u56 Z2038 56),Z3830,(R Z5486 u124 124)⟩⟩,⟨⟨⟨Z268,Z6877,Z268,Z268⟩,(R (R Z1231 u84 84) u120 120),(R u117 (R u115 Z2863 115) 117),Z4371⟩,⟨⟨(R u65 Z421 65),Z7166,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1580,Z3386,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7692 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1902,Z3632,(R Z5313 u90 90)⟩,⟨(R Z943 u51 51),(R u121 (R u107 Z2125 107) 121),Z3876,(R Z5598 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5615 u106 106) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z2162 u44 44) u46 46),Z3881⟩,⟨⟨Z288,Z6889,Z288,Z288⟩,(R u57 Z1242 57),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4413 u124 124)⟩,⟨⟨(R u65 Z431 65),(R Z7240 u98 98),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1600,Z3422,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z700,Z7712,Z700,Z700⟩,Z1919,Z3644,(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6713,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1099 u18 18),(R (R Z2320 u46 46) u61 61),(R Z4082 u106 106)⟩,⟨⟨(R u71 Z318 71),(R Z6938 u98 98),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1365 u28 28),(R u57 Z3022 57),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R Z519 u43 43),(R Z7322 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1643,Z3469,(R (R Z5100 u84 84) u124 124)⟩,⟨(R u71 Z733 71),(R (R Z1975 u98 98) u118 118),Z3696,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z6769 u28 28),Z88,Z88⟩,(R u7 Z1141 7),(R u63 Z2415 63),Z4203⟩,⟨⟨(R u7 Z335 7),Z7017,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1469 u30 30) u61 61),Z3318,(R Z4944 u90 90)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z7453 u98 98),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,Z1713,Z3530,(R (R Z5196 u90 90) u100 100)⟩,⟨(R Z780 u12 12),(R u71 Z2013 71),Z3757,(R Z5441 u124 124)⟩⟩,⟨⟨⟨Z194,Z6834,Z194,Z194⟩,Z1182,(R u117 Z2761 117),(R Z4283 u90 90)⟩,⟨⟨(R u71 Z367 71),Z7121,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u126 Z1541 126),Z3357,Z4980⟩,⟨⟨Z644,(R Z7592 u28 28),Z644,Z644⟩,Z1825,Z3593,(R Z5237 u106 106)⟩,⟨(R u65 Z849 65),Z2052,Z3859,(R (R Z5530 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5661 u100 100) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1049 u53 53),(R u108 (R u107 Z2220 107) 108),Z3885⟩,⟨⟨Z293,(R Z6893 u98 98),Z293,Z293⟩,(R u121 Z1276 121),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z4432 u106 106)⟩,⟨⟨Z450,(R Z7250 u28 28),Z450,Z450⟩,(R Z1604 u127 127),Z3428,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z704,(R (R Z7747 u28 28) u98 98),Z704,Z704⟩,Z1930,Z3651,(R (R Z5330 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6723 u98 98),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u82 Z1103 82),(R Z2344 u125 125),(R Z4114 u124 124)⟩,⟨⟨(R u71 Z322 71),(R Z6961 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1373,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4907 u84 84)⟩,⟨⟨(R u76 Z575 76),(R Z7370 u98 98),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1652,Z3475,(R (R Z5113 u84 84) u124 124)⟩,⟨(R u71 Z742 71),(R u7 Z1984 7),Z3713,(R (R Z5374 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6785 u98 98),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1148 7),(R u107 Z2440 107),Z4223⟩,⟨⟨(R u7 Z339 7),(R Z7043 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1473 u61 61),Z3326,Z4953⟩,⟨⟨Z609,(R Z7463 u98 98),Z609,Z609⟩,Z1727,Z3550,(R (R Z5206 u90 90) u124 124)⟩,⟨(R u76 Z785 76),(R u71 Z2021 71),Z3762,(R Z5454 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6847 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u56 Z1197 56),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨Z386,(R Z7132 u28 28),Z386,Z386⟩,Z1554,Z3375,(R Z4989 u124 124)⟩,⟨⟨Z650,(R Z7607 u98 98),Z650,Z650⟩,Z1893,Z3614,Z5260⟩,⟨(R u114 (R u82 Z909 82) 114),(R (R Z2080 u112 112) u120 120),Z3863,(R Z5540 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5715 u106 106) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u117 Z1062 117),(R u107 Z2228 107),(R Z3947 u112 112)⟩,⟨⟨(R u7 Z304 7),Z6898,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1282 u90 90),(R u57 Z2947 57),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R Z462 u12 12),(R Z7267 u98 98),(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3446,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z7771 u98 98),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1945 u46 46),Z3670,(R (R Z5340 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6733,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u82 Z1114 82),(R u126 Z2384 126),(R Z4135 u84 84)⟩,⟨⟨(R u71 Z327 71),Z6985,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1390 u123 123),(R u126 Z3209 126),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R u76 Z580 76),Z7416,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1659,Z3505,(R (R Z5127 u84 84) u100 100)⟩,⟨(R u71 Z751 71),(R u7 Z1992 7),Z3737,(R (R Z5395 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6810 u98 98),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1163 71),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4258 u90 90)⟩,⟨⟨(R u7 Z343 7),Z7063,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1490,Z3335,(R Z4959 u112 112)⟩,⟨⟨Z626,Z7473,Z626,Z626⟩,(R Z1787 u43 43),Z3568,Z5214⟩,⟨(R u76 Z796 76),(R u56 Z2033 56),Z3827,(R Z5465 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6858 u98 98),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1222,Z2825,(R Z4331 u106 106)⟩,⟨⟨(R u1 Z398 1),Z7153,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1564,Z3382,(R (R Z5019 u106 106) u124 124)⟩,⟨⟨Z654,Z7668,Z654,Z654⟩,Z1898,Z3618,(R (R Z5275 u106 106) u124 124)⟩,⟨Z928,(R u57 Z2089 57),Z3873,(R Z5564 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2310,Z4066⟩,⟨⟨(R u7 Z314 7),(R Z6924 u98 98),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1341,(R u62 (R u57 Z2966 57) 62),(R Z4547 u124 124)⟩,⟨⟨(R Z514 u12 12),Z7286,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1637,Z3452,(R Z5088 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z7802 u98 98),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1954,Z3689,(R (R Z5345 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z6756 u98 98),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u7 Z1132 7),(R u63 Z2404 63),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R u71 Z331 71),(R Z6996 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u76 Z1426 76),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4937 u90 90)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z7437,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R u1 Z1672 1),Z3519,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨Z773,(R u7 Z1997 7),Z3752,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6824,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1171 71),(R u116 (R u115 Z2646 115) 116),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u71 Z363 71),Z7081,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1498 u125 125),Z3351,(R Z4969 u106 106)⟩,⟨⟨Z632,(R Z7588 u28 28),Z632,Z632⟩,(R u107 Z1802 107),Z3575,Z5227⟩,⟨(R u1 Z830 1),Z2041,Z3831,(R (R Z5492 u112 112) u124 124)⟩⟩,⟨⟨⟨Z269,Z6884,Z269,Z269⟩,(R (R Z1233 u84 84) u120 120),(R u117 (R u115 Z2864 115) 117),Z4379⟩,⟨⟨(R u65 Z422 65),Z7191,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1581,Z3388,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7696 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u117 Z1903 117),Z3633,(R Z5314 u90 90)⟩,⟨(R u115 Z958 115),(R u121 Z2126 121),Z3877,(R Z5601 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18857 ok18857)
