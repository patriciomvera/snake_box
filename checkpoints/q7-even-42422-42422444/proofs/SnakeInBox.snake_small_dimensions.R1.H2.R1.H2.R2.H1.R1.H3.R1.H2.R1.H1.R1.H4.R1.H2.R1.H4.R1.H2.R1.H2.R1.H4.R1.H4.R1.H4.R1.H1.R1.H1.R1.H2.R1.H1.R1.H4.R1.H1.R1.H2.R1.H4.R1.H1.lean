import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s37861 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408169) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 864776897476165660) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 16107044970) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023779) (lf 138003608961118) (lf 15504023779) (lf 15504023779))) (node (node (lf 3020136461) (lf 3375461) (lf 3020136461) (lf 3020136461)) (node (lf 10994466657705893576714) (lf 105560230330408) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 8486529204579442917448) (lf 16040845519) (lf 16040845519)) (node (lf 13355938164705535475754) (lf 828759097855049740) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14161207443) (lf 900814488306286603) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 900814490588217388) (lf 62126769446953) (lf 62126769446953)) (node (lf 16577716439) (lf 1080989262411546724) (lf 16577716439) (lf 16577716439)) (node (lf 974947) (lf 7969930273233320935450) (lf 974947) (lf 974947))) (node (node (lf 50029725442067) (lf 1080980466318344203) (lf 50029725442067) (lf 50029725442067)) (node (lf 450607) (lf 8486484158687564480566) (lf 450607) (lf 450607)) (node (lf 761941) (lf 1130517865746268182) (lf 761941) (lf 761941)) (node (lf 17249018081) (lf 972885284000301124) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3260721) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 8412679153700431380508) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 8486457142587358347328) (lf 15638012041) (lf 15638012041)) (node (lf 128108474179749) (lf 1130534362850115672) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 59926672416805) (lf 1008923970718318632) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 8486484175180238897236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175177901) (lf 8191327223218675843084) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295474325) (lf 13422362635) (lf 14295474325) (lf 14295474325)) (node (lf 8855301943827497320592) (lf 1026915280154820652) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622509781) (lf 1130493675550572552) (lf 123709622509781) (lf 123709622509781)) (node (lf 958565) (lf 1044926384021225508) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 131948912394251) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 119859653066816) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 1130534358689366042) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 1044949475913236548) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 819749693805658152) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 9150566950839874437184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 936849886690279432) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 7379517379178834346028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 981902373625217110) (lf 14430134419) (lf 14430134419)) (node (lf 131957436235982) (lf 5903651740395191353366) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12282224791) (lf 868359) (lf 12282224791) (lf 12282224791)) (node (lf 12349374612) (lf 131953610063926) (lf 12349374612) (lf 12349374612)) (node (lf 136904298930377) (lf 1130491476795719692) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 7453277330577507614758) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 8412490002516081475612) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 117661971955796) (lf 6778691653) (lf 6778691653)) (node (lf 1843297) (lf 1130517866685792292) (lf 1843297) (lf 1843297)) (lf 3260687))) (node (node (node (lf 9740205152083120300038) (lf 3277145) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 127005875298467) (lf 12885426216) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 954873079279550536) (lf 1695823) (lf 1695823)) (node (lf 136904835915977) (lf 7453160222693544607756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027071633) (lf 864776894657298439) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 11543593004) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217428) (lf 9150593986731289870426) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507191877809) (lf 828755800259641370) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458901) (lf 1008911876090232843) (lf 12416458901) (lf 12416458901)) (node (lf 1107986125593821334) (lf 7896161326730020814902) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 1130493676355878932) (lf 122610245066907) (lf 122610245066907)) (node (lf 958525) (lf 127555698245674) (lf 958525) (lf 958525))) (node (node (lf 778271) (lf 116558702215196) (lf 778271) (lf 778271)) (node (lf 14430052547) (lf 125358956118106) (lf 14430052547) (lf 14430052547)) (node (lf 123709890961569) (lf 1130514568553513002) (lf 123709890961569) (lf 123709890961569)) (lf 3293467)))) (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 7896107269240841109532) (lf 10805813393) (lf 10805813393)) (node (lf 1477229061188648968) (lf 7896107289032050409536) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15504007331) (lf 1130514570298343492) (lf 15504007331) (lf 15504007331))) (node (node (lf 702640716170477700) (lf 3506533) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 783720904639398026) (lf 1008916274136809512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223433) (lf 9150620998433449492552) (lf 6510223433) (lf 6510223433)) (node (lf 1941613) (lf 909828289194442764) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 94567328989228) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 8486457131592242069548) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 137998105485324) (lf 1777753) (lf 1777753)) (node (lf 2056439) (lf 7674593220167616217120) (lf 2056439) (lf 2056439))) (node (node (lf 10404368998033136959498) (lf 1117010364661170262) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362575921) (lf 8412724203990356328502) (lf 4362575921) (lf 4362575921)) (node (lf 14832853205) (lf 1130534358420930582) (lf 14832853205) (lf 14832853205)) (node (lf 17248821441) (lf 972888582535184458) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 873787397950750852) (lf 3309887) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 128107668971721) (lf 8043744292016778559552) (lf 128107668971721) (lf 128107668971721)) (node (lf 1044961022799544484) (lf 7231754255613330292744) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651596) (lf 1026940568519524392) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080987069898621072) (lf 8486511196778003169364) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584211051) (lf 7453178241490100633620) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537312389) (lf 14362001419) (lf 10537312389) (lf 10537312389)) (node (lf 1499315) (lf 1080958476085968940) (lf 1499315) (lf 1499315)) (node (lf 123709622509769) (lf 138001058430984) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 828759099465662500) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 864776894657396764) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 12885770304) (lf 1728707) (lf 1728707)) (node (lf 123710025195735) (lf 792721503199559712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 1044957172897398858) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 954857684640038952) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 8855446067257749012544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911075) (lf 7453367386077380771848) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 8412535047308448284716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 1080995317645164718) (lf 1044931880639922198) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782210711) (lf 16107266160) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 8043645207327418089526) (lf 30239992635415) (lf 30239992635415)) (node (lf 9150593986187843240136) (lf 792710508083281932) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1693419988264583256) (lf 909828290939273254) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990878240020267148) (lf 9150359765465805717532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 126458065109076) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 1130496976098770982) (lf 53332689952801) (lf 53332689952801)) (lf 3195157))) (node (node (node (lf 109960827576452) (lf 3440987) (lf 109960827576452) (lf 109960827576452)) (node (lf 126456052375714) (lf 14630469672) (lf 126456052375714) (lf 126456052375714)) (node (lf 6375989323) (lf 8265105225299742343240) (lf 6375989323) (lf 6375989323)) (node (lf 136905372803273) (lf 7969687071156861091852) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1543675923) (lf 100059182333963) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 7822284272944942678060) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 8855473103149164445786) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 7969759136447480545306) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14564139157) (lf 105560230330379) (lf 14564139157) (lf 14564139157)) (node (lf 12953526455) (lf 8486457137089800208438) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 1130514567077117972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711431637323710524) (lf 936849889374634032) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10671579287) (lf 125354795368476) (lf 10671579287) (lf 10671579287)) (node (lf 15503909065) (lf 136354072559706) (lf 15503909065) (lf 15503909065)) (node (lf 9445746397716005191888) (lf 1130534359763107882) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522845)))) (node (node (node (node (lf 548899) (lf 3391789) (lf 548899) (lf 548899)) (node (lf 123708011454621) (lf 8043735265026314502172) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564270277) (lf 8486403099391829803072) (lf 14564270277) (lf 14564270277)) (node (lf 13134604257418382426148) (lf 1130525565817438282) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 139275) (lf 3424615) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 1080973869248479272) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 8265105231896812109908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315742765) (lf 127555697999884) (lf 7315742765) (lf 7315742765))) (node (node (lf 1243039678052057092) (lf 12214951990) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 132504104607919) (lf 8043744281021662281772) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348809) (lf 138002266234954) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056419) (lf 936849888300892192) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 1080983764853276683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 9150593966940080570422) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832803997) (lf 1130496975293464602) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 127557308973136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 8412724189696705167388) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 963875880487796800) (lf 1663051) (lf 1663051)) (node (lf 61029808365607) (lf 7453178234893030866952) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 1026943867054456872) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1026937270387376212) (lf 6107619411) (lf 6107619411)) (node (lf 7584211023) (lf 7674566191972782178324) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256632915856606773254) (lf 15033171975) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 14564384969) (lf 1130522262853320712) (lf 14564384969) (lf 14564384969)) (node (lf 974935) (lf 127555698196516) (lf 974935) (lf 974935))) (node (node (lf 85837127663781805736280076) (lf 1008892084880736284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 117661166649416) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 1130522264463933472) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178765) (lf 1044957173836922968) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3375445) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 1026915279751708712) (lf 30239321546787) (lf 30239321546787)) (node (lf 7315529797) (lf 1035933474525855808) (lf 7315529797) (lf 7315529797)) (node (lf 16040911015) (lf 7969903241739952013320) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 401455) (lf 105564659515436) (lf 401455) (lf 401455)) (node (lf 102762974726248130400632852) (lf 1035945569153761366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171728) (lf 1071957876451164182) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12416376981) (lf 900825483422728203) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 8855301946572114755638) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 936825696159399948) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303956185305) (lf 127555698212902) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214846487) (lf 7822239228152575868956) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 119861129461846) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944727638820388896) (lf 1130517866820010022) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211543))) (node (node (node (lf 352267) (lf 3244383) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 868392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712335) (lf 9150548940839411433544) (lf 1712335) (lf 1712335)) (node (lf 1117024664621465800) (lf 828752500785184780) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3422773267) (lf 125351036780555) (lf 3422773267) (lf 3422773267)) (node (lf 26941189365801) (lf 8412580083304722071596) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419557713788950) (lf 1026943867457142880) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445818464107210014928) (lf 7969786158045244817434) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14564139145) (lf 1008916274136809479) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 8265105215404137693238) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1130488178931875862) (lf 1810525) (lf 1810525)) (node (lf 2105581) (lf 1071957878195994672) (lf 2105581) (lf 2105581))) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 15503909071) (lf 131956428636256) (lf 15503909071) (lf 15503909071)) (node (lf 9445746397715736690848) (lf 1130517867491098672) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 954848890023739420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638077641) (lf 7896161332227578953792) (lf 15638077641) (lf 15638077641)) (node (lf 13134604257418382180388) (lf 1130525566220091472) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 385035) (lf 3441003) (lf 385035) (lf 385035)) (node (lf 59926672416811) (lf 1008922871206674472) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 8855401042256591503444) (lf 123709085524113) (lf 123709085524113)) (node (lf 893029) (lf 8191264172823892541452) (lf 893029) (lf 893029))) (node (node (lf 10537312403) (lf 1080963973643681803) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607889) (lf 8855419034664868462636) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 1130484879457419272) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 7674728328156437577760) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 125351439925259) (lf 1286173) (lf 1286173)) (node (lf 140750441808032) (lf 1080963973644107830) (lf 140750441808032) (lf 140750441808032)) (node (lf 6510338139) (lf 1130514567479771162) (lf 6510338139) (lf 6510338139)) (node (lf 3260675) (lf 1071975470918910040) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 7181262915) (lf 8412697187890150195264) (lf 7181262915) (lf 7181262915)) (node (lf 1612353544697692198) (lf 1044926382142177288) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 927837191354318986) (lf 3473785) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 130303739125901) (lf 136347495776296) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 1080980466318524500) (lf 14295916739) (lf 14295916739)) (node (lf 7449960527) (lf 936849887495585812) (lf 7449960527) (lf 7449960527))) (node (node (lf 10256777044239291965446) (lf 15301640203) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12349489316) (lf 123157516910646) (lf 12349489316) (lf 12349489316)) (node (lf 15101272277) (lf 1130484879725854732) (lf 15101272277) (lf 15101272277)) (node (lf 7986667575) (lf 6494019617145101828134) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 7379472334386467536924) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704851525) (lf 126457259802696) (lf 5704851525) (lf 5704851525)) (node (lf 1008928926708973726) (lf 1130494776941264932) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293453))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 12214255656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285802479684) (lf 9150666030031676768320) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 136904835916005) (lf 1071984263790706696) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715081) (lf 3473791) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 119858310889516) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 9150666042126304673878) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363561) (lf 6272613645666841002010) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14563942551) (lf 954868683447631936) (lf 14563942551) (lf 14563942551)) (node (lf 1107986675685277862) (lf 8265042165009354391606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287955625000986) (lf 1130534357749841932) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1153058410315055288) (lf 828759099868315690) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 253979) (lf 8412535038512355262492) (lf 253979) (lf 253979)) (node (lf 1026930679425286276) (lf 14362165334) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490649) (lf 1130534359494672422) (lf 141302345490649) (lf 141302345490649)) (lf 3162395))) (node (node (node (lf 1400971) (lf 3408225) (lf 1400971) (lf 1400971)) (node (lf 1333088032240467976) (lf 963875879145439272) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 8486511190180933402696) (lf 14966972619) (lf 14966972619)) (node (lf 61030076801067) (lf 7453232280287582666764) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 9150449846254446313516) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577667287) (lf 1080987063388291168) (lf 16577667287) (lf 16577667287)) (node (lf 9445818464106941382832) (lf 127555698114586) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972878684649324680) (lf 1008922871206674443) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362575901) (lf 8855401025763917086774) (lf 4362575901) (lf 4362575901)) (node (lf 6241869853) (lf 1130496975025029142) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 1044953872617635888) (lf 974959) (lf 974959))) (node (node (lf 10625612834976808796176) (lf 8043645193033766928412) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126458200178888) (lf 136354743648356) (lf 126458200178888) (lf 126458200178888)) (node (lf 7181475939) (lf 1130534360165761072) (lf 7181475939) (lf 7181475939)) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 155653) (lf 155653)) (node (lf 12953329823) (lf 8855301932278463594524) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 16643981418) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789635) (lf 16846225592) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1116998268757737512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 9150611991234194735176) (lf 1712209) (lf 1712209)) (node (lf 13355938164705535279146) (lf 7453277316283856453644) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 12013756563) (lf 954857684640038923) (lf 12013756563) (lf 12013756563)) (node (lf 62125695639569) (lf 7896161321232462676012) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967038103) (lf 1117019159479009382) (lf 14967038103) (lf 14967038103)) (node (lf 974931) (lf 1044949473094664218) (lf 974931) (lf 974931))) (node (node (lf 10404098780955983101962) (lf 1117009265149542484) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 450591) (lf 981884781439172662) (lf 450591) (lf 450591)) (node (lf 6241820701) (lf 1130522263792844822) (lf 6241820701) (lf 6241820701)) (node (lf 17249018049) (lf 127556503666756) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 963856089278496796) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035269) (lf 954868681233039424) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497435301) (lf 138004280361054) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350157) (lf 1026938369496236072) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080978823360086160) (lf 8855419056655101018196) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 15906676909) (lf 1044953870201716748) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220741) (lf 13422911560) (lf 1220741) (lf 1220741)) (node (lf 1080969475564880016) (lf 9150611975841031946284) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441764553) (lf 1130494775062216712) (lf 119311441764553) (lf 119311441764553)) (node (lf 958549) (lf 828755800930730020) (lf 958549) (lf 958549))) (node (node (lf 33537051025429) (lf 136348770959466) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161584323) (lf 123158187999296) (lf 14161584323) (lf 14161584323)) (node (lf 6376087583) (lf 1130493677161185312) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 1044953873959813188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 11543085096) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 8412724209487914467392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407277777063) (lf 972878683709308936) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 7822239236948668891180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 9150566962934502342742) (lf 14698569923) (lf 14698569923)) (node (lf 131957436235950) (lf 1044923084546768918) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14429708439) (lf 868363) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1130493675819008012) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 1044931881713664038) (lf 16577781943) (lf 16577781943))) (node (node (lf 720662262378037388) (lf 8486276978811053899804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704818693) (lf 119860995244116) (lf 5704818693) (lf 5704818693)) (node (lf 53332690051161) (lf 1130525563267301412) (lf 53332690051161) (lf 53332690051161)) (lf 3293455))) (node (node (node (lf 9731907717) (lf 3342681) (lf 9731907717) (lf 9731907717)) (node (lf 127005875364007) (lf 13422362664) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 8855392028460266979400) (lf 5436465227) (lf 5436465227)) (node (lf 136905372803301) (lf 6272586616372495335436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14027202705) (lf 864776894657298443) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 131952938975276) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 8486529214475047567450) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507057856721) (lf 7231889373497756303386) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563942549) (lf 1026926274868150279) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 8043735279319965663286) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1130494775867523092) (lf 122610245001371) (lf 122610245001371)) (node (lf 893021) (lf 1071957877793341482) (lf 893021) (lf 893021))) (node (node (lf 10805829787) (lf 117658213859356) (lf 10805829787) (lf 10805829787)) (node (lf 15503794371) (lf 126458467762266) (lf 15503794371) (lf 15503794371)) (node (lf 123709890896033) (lf 1130517867088445482) (lf 123709890896033) (lf 123709890896033)) (lf 3375389)))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 8043681221830785957916) (lf 12953329821) (lf 12953329821)) (node (lf 1477229061658451976) (lf 8043681241621995257920) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1035953273856082082) (lf 1130534361507938372) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 774698310208405636) (lf 3539301) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95669055742090) (lf 1026930672914726952) (lf 95669055742090) (lf 95669055742090)) (node (lf 7583965257) (lf 1080973869248757832) (lf 7583965257) (lf 7583965257)) (node (lf 7584194667) (lf 936849886958714892) (lf 7584194667) (lf 7584194667))) (node (node (lf 46731190509587) (lf 1116987274916986924) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494649641645491159056) (lf 954857686116761644) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348821) (lf 137999716098084) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023651) (lf 7969759139746015428640) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 1008926172627337306) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575905) (lf 8486511180285328752694) (lf 4362575905) (lf 4362575905)) (node (lf 14832853149) (lf 1130491477735243802) (lf 14832853149) (lf 14832853149)) (node (lf 1157561459784024256) (lf 999910180299456586) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 981870487788011548) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 8265105220901695832128) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062975421309026468) (lf 7453115184498247565320) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 90673421238057828838834188) (lf 1035947767908483112) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 62129856929871) (lf 7674539170375017906196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295474325) (lf 14362435670) (lf 14295474325) (lf 14295474325)) (node (lf 1466531) (lf 1116987273641803820) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 1130511267736879112) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 7674638258362913259556) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477261) (lf 900805692213231644) (lf 33537319477261) (lf 33537319477261)) (node (lf 1859779) (lf 131954281152576) (lf 1859779) (lf 1859779)) (node (lf 123710025195679) (lf 1130500274231050272) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260681) (lf 1044953874765119568) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 963864884028997672) (lf 15369281669) (lf 15369281669)) (node (lf 5436432453) (lf 9150593972437638709312) (lf 5436432453) (lf 5436432453)) (node (lf 15504007335) (lf 7674728314962298044424) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 819749697295401004) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 8486529212276024311894) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407076245678) (lf 936849887629803542) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 963870386419851410) (lf 16643981323) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3691307031) (lf 8265006136212335362102) (lf 3691307031) (lf 3691307031)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 206716307161204) (lf 936849888703545382) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990879889489035404) (lf 100066027552796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 14227947604) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 1130500274633703462) (lf 53332287299617) (lf 53332287299617)) (lf 3227925))) (node (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 126456052433063) (lf 15033172008) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449731147) (lf 8412679177889687191624) (lf 7449731147) (lf 7449731147)) (node (lf 1117024664621465828) (lf 828750301761896460) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812111379) (lf 327691) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 7896071249239915102252) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1080983764853407834) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419314353) (lf 8191120065332397817882) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416458889) (lf 954873077803057159) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184567) (lf 8855392018564662329398) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1130517865612050452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 972878686393663536) (lf 2105595) (lf 2105595))) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 14430101699) (lf 125359358771296) (lf 14430101699) (lf 14430101699)) (node (lf 8302034753247350751392) (lf 138001058758704) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 8265096193911231774748) (lf 12953329809) (lf 12953329809)) (node (lf 15638012101) (lf 900825485704495168) (lf 15638012101) (lf 15638012101)) (node (lf 13134568224772871192612) (lf 138004280197194) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 1117002666804314152) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 8412679184486756958292) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584194661) (lf 1071957875780075532) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243039678521843716) (lf 864791188308672523) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 106114751766673) (lf 8412679162496524402732) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 138003608412254) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056403) (lf 972878685319921696) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615114) (lf 1117012563684425818) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115221553312) (lf 1026920777712959542) (lf 106115221553312) (lf 106115221553312)) (node (lf 1008927827197329564) (lf 1130500273828397082) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3219847) (lf 1071971072872398928) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 8486511165991677591580) (lf 15235080355) (lf 15235080355)) (node (lf 6107553867) (lf 8855401031261475225664) (lf 6107553867) (lf 6107553867)) (node (lf 65428391780391) (lf 828752500516749320) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (node (lf 130304007577771) (lf 1035951066443415592) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839151123) (lf 8855464092651374805076) (lf 5839151123) (lf 5839151123)) (node (lf 7584210991) (lf 7969714097152671875092) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777031044682629126) (lf 15033171979) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416606373) (lf 116560447045686) (lf 12416606373) (lf 12416606373)) (node (lf 16711885015) (lf 1130525561388253192) (lf 16711885015) (lf 16711885015)) (node (lf 974903) (lf 7969903257133114802212) (lf 974903) (lf 974903))) (node (node (lf 85837127663780156267462668) (lf 6715389547731715719196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4899512387) (lf 119860189937736) (lf 4899512387) (lf 4899512387)) (node (lf 122610245099679) (lf 1130525562998865952) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 1071984269159415896) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 1035922479140667432) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436383245) (lf 8855473088855513284672) (lf 5436383245) (lf 5436383245)) (node (lf 16577781927) (lf 1044949471886704648) (lf 16577781927) (lf 16577781927))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 109962706092076) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 8855473100950141190230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662171696) (lf 7969930271034297679894) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14563860629) (lf 900825487919087680) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669479) (lf 9150449851752004452406) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1130517865075179532) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956185273) (lf 1071957877524906022) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270367) (lf 7896026204447548293148) (lf 270367) (lf 270367)) (node (lf 125908377182341) (lf 123159664394326) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212113) (lf 1130522264866586662) (lf 123710025212113) (lf 123710025212113)) (lf 3227927))) (node (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 16107044904) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 8265123239698251857992) (lf 14966989007) (lf 14966989007)) (node (lf 1117024664621449416) (lf 7453223273088327909388) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5570256915) (lf 7113867275) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622121) (lf 8486367059599694495788) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564384979) (lf 8855464099248444571744) (lf 14564384979) (lf 14564384979)) (node (lf 9445818464107210014896) (lf 909828290133966874) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 828750302433935496) (lf 1026930672914726923) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 2039993) (lf 8412679167994082541622) (lf 2039993) (lf 2039993)) (node (lf 6510321755) (lf 1130491477466808342) (lf 6510321755) (lf 6510321755)) (node (lf 2105565) (lf 7674728336952530599984) (lf 2105565) (lf 2105565))) (node (node (lf 35736342749213) (lf 7379562406379015110684) (lf 35736342749213) (lf 35736342749213)) (node (lf 117661570236610) (lf 136354475212896) (lf 117661570236610) (lf 117661570236610)) (node (lf 9445746396616225063072) (lf 1130522265537675312) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3326241)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 8855392004271011168284) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 8043735284817523802176) (lf 14027399305) (lf 14027399305)) (node (lf 128108474425541) (lf 138004280246352) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 647179) (lf 3457387) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 1026937269984591912) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178546321) (lf 9150548947436481200212) (lf 132505178546321) (lf 132505178546321)) (node (lf 7315693613) (lf 1044946173620207628) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525670547) (lf 12885426183) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 9150566939844758159404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 1130485978969063432) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 7969930276531855818784) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 1080989262411497483) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 109964048269376) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510338135) (lf 1130517866014703642) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 127558248497246) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 1026906484061798428) (lf 55528357437477) (lf 55528357437477)) (node (lf 7181393995) (lf 8486484164185122619456) (lf 7181393995) (lf 7181393995)) (node (lf 1612353545167495206) (lf 7969759126551875895304) (lf 1612353545167495206) (lf 1612353545167495206))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 1117024657037197352) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1117009263874359380) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 972878684514615316) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546408279781031942) (lf 15301959780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12349489300) (lf 125356540198966) (lf 12349489300) (lf 12349489300)) (node (lf 136903762026697) (lf 1130485979237498892) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130791) (lf 828755801064947750) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230797) (lf 7822194192156302082076) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778593349) (lf 13422641224) (lf 6778593349) (lf 6778593349)) (node (lf 1008928926708908190) (lf 1130496975964553252) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162383))) (node (node (node (lf 9740061023700435124228) (lf 3359063) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 864791188308672552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285802479628) (lf 7896161336625625464904) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 128108608659657) (lf 828743704692031500) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879456905) (lf 3506559) (lf 11879456905) (lf 11879456905)) (node (lf 385063) (lf 123156845821996) (lf 385063) (lf 385063)) (node (lf 119311307415701) (lf 8412724223781565628506) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 828750302701420570) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416376969) (lf 963875879145439243) (lf 12416376969) (lf 12416376969)) (node (lf 1107986675685277846) (lf 8412616117599299239990) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765570287955624935450) (lf 1130485979774369812) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1121531562716496056) (lf 1044931881982099498) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375596059) (lf 819740901202378780) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 131955757547606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490641) (lf 1130500274902138922) (lf 141302345490641) (lf 141302345490641)) (lf 3195163))) (node (node (node (lf 1663115) (lf 3440993) (lf 1663115) (lf 1663115)) (node (lf 1333091880732491784) (lf 981890277923356712) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714443) (lf 1008916274808094792) (lf 16040714443) (lf 16040714443)) (node (lf 61030076604459) (lf 828755799320117260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 11543863340) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 7822320301741961707564) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564384919) (lf 1117015860944126048) (lf 14564384919) (lf 14564384919)) (node (lf 9445818463007429755056) (lf 7453367395972985421850) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320429704) (lf 1008922874092453972) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4094009373) (lf 9150548930943806783542) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1130500273559961622) (lf 6510321749) (lf 6510321749)) (node (lf 909407) (lf 1071984266475061296) (lf 909407) (lf 909407))) (node (node (lf 10625756950164884652048) (lf 8265006121918684200988) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200178882) (lf 15435907174) (lf 126458200178882) (lf 126458200178882)) (node (lf 7181492323) (lf 138002266783818) (lf 7181492323) (lf 7181492323)) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 9150449837458353291292) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852041) (lf 136355548954736) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789603) (lf 130854232694894) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 3424613) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783114616842) (lf 954873077803057192) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 62127843434569) (lf 1035937872572366920) (lf 62127843434569) (lf 62127843434569)) (node (lf 13355929156955920744490) (lf 1044931879968833548) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 14161240211) (lf 1026915279751708683) (lf 14161240211) (lf 14161240211)) (node (lf 91880723694654925561987088) (lf 8265096202707324796972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16577650839) (lf 9150666050922397696102) (lf 16577650839) (lf 16577650839)) (node (lf 811091) (lf 8191327230915257237530) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 1008923973604081750) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179869500162078) (lf 8855419040162426601526) (lf 1432179869500162078) (lf 1432179869500162078)) (node (lf 761885) (lf 1130525562327777302) (lf 761885) (lf 761885)) (node (lf 17248952545) (lf 1071964475802632260) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3244351) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 8265123215508996046876) (lf 6644129827) (lf 6644129827)) (node (lf 114912455598217) (lf 8855392024062220468288) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062977070778040516) (lf 1130534363252768862) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1187979) (lf 3441009) (lf 1187979) (lf 1187979)) (node (lf 90671650296583557193433100) (lf 1117010363385823272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1080987069898670224) (lf 9150566961834990714964) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1957999) (lf 6272586620770541846548) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 14227767307) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564863632) (lf 1035922479409578028) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762043093) (lf 1130496974085505032) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023543) (lf 7969759141945038684196) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 774704900767809564) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235326147) (lf 125357211287616) (lf 15235326147) (lf 15235326147)) (node (lf 6376054863) (lf 1130494776672829472) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 1044953874362466378) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 864785690750451752) (lf 11611185285) (lf 11611185285)) (node (lf 113263322349706) (lf 8486511185782886891584) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577798375) (lf 127555697967112) (lf 16577798375) (lf 16577798375))) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 7896026213243641315372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 1008923971389489238) (lf 14698569875) (lf 14698569875)) (node (lf 1080995317645164718) (lf 828752501456273430) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14429905047) (lf 1138794) (lf 14429905047) (lf 14429905047)) (node (lf 3691405351) (lf 7822284278442500816950) (lf 3691405351) (lf 3691405351)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 16577650871) (lf 8781442903887011250214) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084564) (lf 774704904928591900) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 123159530176596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018385) (lf 138004279885860) (lf 53332690018385) (lf 53332690018385)) (lf 3326223))) (node (node (node (lf 13490004101) (lf 3359067) (lf 13490004101) (lf 13490004101)) (node (lf 100067236438178) (lf 14227767336) (lf 100067236438178) (lf 100067236438178)) (node (lf 6376005711) (lf 9150539933640156676168) (lf 6376005711) (lf 6376005711)) (node (lf 132506789388489) (lf 828747003226963980) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638256168252833928) (lf 1080949679992307723) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 136350985551916) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 1026940568922259546) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856689) (lf 7453250302382673575962) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416360585) (lf 1026926274868150283) (lf 12416360585) (lf 12416360585)) (node (lf 1515703) (lf 8265096208204882935862) (lf 1515703) (lf 1515703)) (node (lf 120410684874907) (lf 1130496974890811412) (lf 120410684874907) (lf 120410684874907)) (node (lf 892989) (lf 1044957170749915178) (lf 892989) (lf 892989))) (node (node (lf 10805829783) (lf 119857237147676) (lf 10805829783) (lf 10805829783)) (node (lf 14430101705) (lf 14630600794) (lf 14430101705) (lf 14430101705)) (node (lf 141302345441489) (lf 1130525563669954602) (lf 141302345441489) (lf 141302345441489)) (lf 3473693)))) (node (node (node (node (lf 286739) (lf 3260715) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 8265042150715703230492) (lf 15100813469) (lf 15100813469)) (node (lf 12101460473106039078920) (lf 8265042170506912530496) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876069) (lf 1130517869235929162) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523466) (lf 3359079) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 94569476931722) (lf 1035937872303685672) (lf 94569476931722) (lf 94569476931722)) (node (lf 7584096337) (lf 1117002666804592712) (lf 7584096337) (lf 7584096337)) (node (lf 7315742821) (lf 972878683977744396) (lf 7315742821) (lf 7315742821))) (node (node (lf 1243008891726479364) (lf 12214255623) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106114751783085) (lf 8855392013067104190508) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 138000521404464) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023635) (lf 828759099197227040) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 1026940568519524363) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362477601) (lf 1008906379203444790) (lf 4362477601) (lf 4362477601)) (node (lf 15101305045) (lf 1130493676758532122) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 127556906319946) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 8855419025868775440412) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906121) (lf 8412679173491640680512) (lf 128107668906121) (lf 128107668906121)) (node (lf 1062977070777794724) (lf 7674476113383164837896) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1302667) (lf 3391859) (lf 1302667) (lf 1302667)) (node (lf 90673421238059478307602444) (lf 1080983764853276712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 7969687075554907602964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408773) (lf 14630469643) (lf 14295408773) (lf 14295408773)) (node (lf 1466515) (lf 9150666019036560490540) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 1130514566271811592) (lf 15101272279) (lf 15101272279)) (node (lf 8121147447) (lf 1044931881579446308) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521677) (lf 954848888546983964) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161633475) (lf 136352327729216) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 1130514567882424352) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 8781623070961850581072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 981879282806915112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432397) (lf 1026926275271098432) (lf 5436432397) (lf 5436432397)) (node (lf 16577847527) (lf 1044942874816839688) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 8855256905078282829868) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1026938369899003990) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 972878684648833046) (lf 1974385) (lf 1974385))) (node (node (lf 10805764245) (lf 16644137080) (lf 10805764245) (lf 10805764245)) (node (lf 7986405415) (lf 8412580088802280210486) (lf 7986405415) (lf 7986405415)) (node (lf 52233044189211) (lf 101164465954828) (lf 52233044189211) (lf 52233044189211)) (node (lf 1693419988264583256) (lf 972878685722574886) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 7084369465202851627036) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 131955623329876) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 138001058676774) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277077))) (node (node (node (lf 106507) (lf 3490139) (lf 106507) (lf 106507)) (node (lf 1035927981531652258) (lf 15301640232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449862223) (lf 963880278534307912) (lf 7449862223) (lf 7449862223)) (node (lf 1080992019110461640) (lf 7453205258689818394636) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1812127763) (lf 1138728) (lf 1812127763) (lf 1812127763)) (node (lf 1071953480082866342) (lf 8043645201829859950636) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12618104422856315822162) (lf 9150666044325327929434) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132506789224625) (lf 8781415875692177211418) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563942537) (lf 954873077803057163) (lf 14563942537) (lf 14563942537)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 1130525562193559572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056429) (lf 999900284157935664) (lf 2056429) (lf 2056429))) (node (node (lf 14966579351) (lf 10469851164) (lf 14966579351) (lf 14966579351)) (node (lf 15503843523) (lf 126458870415456) (lf 15503843523) (lf 15503843523)) (node (lf 9445746397716005191840) (lf 1130514568956166192) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211553)))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 8412670146501176623132) (lf 15100813457) (lf 15100813457)) (node (lf 13490495625) (lf 8855337980866691924032) (lf 13490495625) (lf 13490495625)) (node (lf 13134604253569890156580) (lf 1130534361910591562) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 385041) (lf 3359083) (lf 385041) (lf 385041)) (node (lf 33538393350187) (lf 963886874261880872) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353743) (lf 8486466160781729382484) (lf 132506252353743) (lf 132506252353743)) (node (lf 925805) (lf 7674755338759085572108) (lf 925805) (lf 925805))) (node (node (lf 1220755) (lf 1008906378532012043) (lf 1220755) (lf 1220755)) (node (lf 132504104607917) (lf 8486466138791496826924) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 138004682154094) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056371) (lf 127555698163744) (lf 2056371) (lf 2056371))) (node (node (lf 981870491076804746) (lf 1080987063388209163) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140750441873584) (lf 8855464076158700388406) (lf 140750441873584) (lf 140750441873584)) (node (lf 1826911) (lf 138001058578458) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 999917876880851032) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 1008892085552283676) (lf 12013887651) (lf 12013887651)) (node (lf 7181295691) (lf 9150548936441364922432) (lf 7181295691) (lf 7181295691)) (node (lf 1612353545167495266) (lf 1044925282630533128) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 1080987063388209192) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 7449960551) (lf 828753600833699860) (lf 7449960551) (lf 7449960551))) (node (node (lf 10256777044239291965458) (lf 15033524320) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12013838485) (lf 117659958689846) (lf 12013838485) (lf 12013838485)) (node (lf 123709622493385) (lf 138004279656456) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986798679) (lf 8781623046772594769956) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 94568469331996) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 123158724870216) (lf 46734143692867) (lf 46734143692867)) (node (lf 1008928926708973774) (lf 138004279853088) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244301) (lf 1071984269562069086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 1080958476085461032) (lf 56628540153895) (lf 56628540153895)) (node (lf 6241787917) (lf 1080969471202246720) (lf 6241787917) (lf 6241787917)) (node (lf 9076870068535266394278) (lf 1044953869933281288) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 1080981565830152278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792527724592) (lf 8191327228716233981974) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10805764233) (lf 954868679756480519) (lf 10805764233) (lf 10805764233)) (node (lf 135801968320663) (lf 7822320307239519846454) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 1130525561656688652) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315186392) (lf 1044953871946547238) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6375612447) (lf 8043600157037493141532) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404162) (lf 125358687682646) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123710025212065) (lf 1130525563401519142) (lf 123710025212065) (lf 123710025212065)) (lf 3277079))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 16643981352) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 981894677043822664) (lf 16040730831) (lf 16040730831)) (node (lf 61030211084331) (lf 1044925282898968588) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10134659219) (lf 136348770959400) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 864785693569187884) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967054551) (lf 1035951066711900256) (lf 14967054551) (lf 14967054551)) (node (lf 8892402629997261095088) (lf 936849887898239002) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972865490509791368) (lf 963886877818667092) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16711688377) (lf 8486466144289054965814) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 1130493676490096662) (lf 6241869909) (lf 6241869909)) (node (lf 1941725) (lf 7969930285327948841008) (lf 1941725) (lf 1941725))) (node (node (lf 35736342732817) (lf 7822284264148849655836) (lf 35736342732817) (lf 35736342732817)) (node (lf 126457663258818) (lf 15301689444) (lf 126457663258818) (lf 126457663258818)) (node (lf 1859683) (lf 1130525564072607792) (lf 1859683) (lf 1859683)) (lf 3178789)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 8265096213702441074752) (lf 15638143177) (lf 15638143177)) (node (lf 128108474425509) (lf 1130534362313244752) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385055) (lf 3506539) (lf 385055) (lf 385055)) (node (lf 33538124898317) (lf 1117009263874179112) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353681) (lf 8265123246295321624660) (lf 132506252353681) (lf 132506252353681)) (node (lf 892973) (lf 8781559983183671934988) (lf 892973) (lf 892973))) (node (node (lf 14295408787) (lf 12885426187) (lf 14295408787) (lf 14295408787)) (node (lf 1080969475564880044) (lf 1008900881645305900) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769417) (lf 1130488177992351752) (lf 66526963769417) (lf 66526963769417)) (node (lf 1126035161941164210) (lf 8191327234213792120864) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 1130525562596212762) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293443) (lf 1071978769453793374) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 10773096719422698307588) (lf 8855464061865049227292) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979639883) (lf 981890278997311552) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257891) (lf 828759097586614280) (lf 15638257891) (lf 15638257891))) (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577765) (lf 100067101294636) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 9150666041026793046100) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058063) (lf 7674728321559367811092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159251) (lf 15435874315) (lf 12282159251) (lf 12282159251)) (node (lf 101167016476820) (lf 126456051843126) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564368585) (lf 1130488178260787212) (lf 14564368585) (lf 14564368585)) (node (lf 16712130775) (lf 1044928583178731558) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 7895981168451274506268) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 131954818023496) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926440472734) (lf 1130500274499485732) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211535))) (node (node (node (lf 9740205138888510980100) (lf 3490135) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952419553286) (lf 981884780365135912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285399777292) (lf 8265096218100487585864) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 136905372803303) (lf 7969660049559096819724) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940553) (lf 10469212171) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1008926170412744794) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 7969714100451206758426) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563860617) (lf 981890277923356683) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 900819988146356278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 1130488178797658132) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058409375531192) (lf 936849888971980842) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 253975) (lf 105563585773596) (lf 253975) (lf 253975)) (node (lf 1026937276495052932) (lf 136353804124246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025113761) (lf 138001058709546) (lf 123710025113761) (lf 123710025113761)) (lf 3244315))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1008911876090232872) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 8855446071655795523656) (lf 1827023) (lf 1827023)) (node (lf 58830516477995) (lf 7453250294686092181516) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 864785690750451719) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 7896107278036934131756) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038163) (lf 9150666047623862812768) (lf 14967038163) (lf 14967038163)) (node (lf 958563) (lf 7674728324857902694426) (lf 958563) (lf 958563))) (node (node (lf 972878685320413320) (lf 1026937269984591883) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362526767) (lf 8265123229802647207990) (lf 4362526767) (lf 4362526767)) (node (lf 794717) (lf 138001058545686) (lf 794717) (lf 794717)) (node (lf 210014640652382) (lf 909834889216999492) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87046201075363972919820304) (lf 8412580074508629049372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 131956831289446) (lf 1646665) (lf 1646665)) (node (lf 6913024035) (lf 138002669437008) (lf 6913024035) (lf 6913024035)) (lf 3260711))))) (node (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 7822320292945868685340) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477229061658452036) (lf 7822320312737077985344) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15504007363) (lf 138004682702958) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3457381) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994736874783047434250) (lf 963880277192015912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192783) (lf 8855473093253559795784) (lf 62128917192783) (lf 62128917192783)) (node (lf 13355938164155175485482) (lf 882806691430170636) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7748434236364146507923) (lf 94565113888779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 8412670155297269645356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571222) (lf 1117024657037197418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13651122103079349665842) (lf 828753601639006240) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10404368998033204142090) (lf 117654858416139) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1581121) (lf 9150566945342316298294) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 138004279771158) (lf 15101305051) (lf 15101305051)) (node (lf 17248952513) (lf 936859785516154954) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 8412697168098940895260) (lf 11208532131) (lf 11208532131)) (node (lf 128106595131529) (lf 9150539929242110165056) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062977070778040484) (lf 138004683096174) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (node (lf 90673421184014633310388236) (lf 1008926169741606952) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8855446076609906933904) (lf 8412724220483030745172) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856929895) (lf 828747003763834900) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1745045) (lf 14228217940) (lf 1745045) (lf 1745045)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 1130500272620437512) (lf 14564384981) (lf 14564384981)) (node (lf 991351) (lf 1044928583044513828) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 10469310492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 126456722931776) (lf 1663171) (lf 1663171)) (node (lf 105784551419033653416149022) (lf 1130496975696117792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211529) (lf 8781623067663315697738) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 900814488306286632) (lf 15369347237) (lf 15369347237)) (node (lf 119860593516682) (lf 1008911876761583680) (lf 119860593516682) (lf 119860593516682)) (node (lf 15638257831) (lf 1071957875511640072) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 8043600165833586163756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 8855446079352376918102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131957436039342) (lf 828753600967917590) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118209782145171) (lf 16107044875) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405335) (lf 7896071254737473241142) (lf 3691405335) (lf 3691405335)) (node (lf 16711885001) (lf 1130496974353940492) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 882806693175001126) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 8855211860285916020764) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111478853827) (lf 125358553464916) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018337) (lf 1130534359360454692) (lf 53332690018337) (lf 53332690018337)) (lf 3178773))) (node (node (node (lf 13490069641) (lf 3391835) (lf 13490069641) (lf 13490069641)) (node (lf 126455515504802) (lf 14362001448) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449747535) (lf 8043744296414825070664) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899593) (lf 7453178237092054122508) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 7379562415175108132908) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 8855464095949909688410) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507057660081) (lf 7674611231267590848538) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563844233) (lf 105560230330375) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 8412670160794827784246) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1130500273425743892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 761917) (lf 882806693846089776) (lf 761917) (lf 761917))) (node (node (lf 14966595743) (lf 123155772080156) (lf 14966595743) (lf 14966595743)) (node (lf 15503843529) (lf 131956025983066) (lf 15503843529) (lf 15503843529)) (node (lf 123709622460577) (lf 138004279935018) (lf 123709622460577) (lf 123709622460577)) (lf 3490077)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 123705863938193) (lf 900805694495195164) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027399365) (lf 8412616123096857378880) (lf 14027399365) (lf 14027399365)) (node (lf 13134604257418382426180) (lf 1130522267282505802) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 774704907278172292) (lf 3408231) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95668988559498) (lf 109958276907048) (lf 95668988559498) (lf 95668988559498)) (node (lf 62128917192777) (lf 9150666034429723279432) (lf 62128917192777) (lf 62128917192777)) (node (lf 893035) (lf 999900281742016524) (lf 893035) (lf 893035))) (node (node (lf 10182981046450943836164) (lf 12214255627) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030849709) (lf 9150539918246993887276) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 138001863581764) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 7969786161343779700768) (lf 2023603) (lf 2023603))) (node (node (lf 711654513434574986) (lf 119853881704459) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1441187618913386528) (lf 8855446061760190873654) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304989) (lf 1130494776270176282) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 972891881070067792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 9150566931048665137180) (lf 11476983971) (lf 11476983971)) (node (lf 8560262142083443753096) (lf 8486466149786613104704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 6272586614173472079880) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 1117012562409111592) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 7584211047) (lf 828750302298767380) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 14630871130) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 105565330604086) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043081) (lf 1130517864806744072) (lf 136903762043081) (lf 136903762043081)) (node (lf 974951) (lf 936849888569327652) (lf 974951) (lf 974951))) (node (node (lf 33537050976269) (lf 981870486713860124) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235375299) (lf 116561655005256) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 1130517866417356832) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326217) (lf 1044957173300052048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1008900880973791272) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 8855464081656258527296) (lf 5033730061) (lf 5033730061)) (node (lf 135805726941351) (lf 7674755336560062316552) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 9150404810258172526636) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632900) (lf 8855464093750886432854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 127555698081814) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659209) (lf 900825483422728199) (lf 10134659209) (lf 10134659209)) (node (lf 7986405399) (lf 864791191127326774) (lf 7986405399) (lf 7986405399)) (node (lf 51133398212635) (lf 1130514566540247052) (lf 51133398212635) (lf 51133398212635)) (node (lf 206716307144792) (lf 999900283486847014) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214846491) (lf 7379517370382741323804) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 136353669906516) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517664) (lf 1130514568285077542) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162391))) (node (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8855401035659521736776) (lf 14027448523) (lf 14027448523)) (node (lf 1117020816129425608) (lf 7969714092754625363980) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570224147) (lf 105562444922920) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8486529217773582450784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419117745) (lf 828759098794573850) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14564139169) (lf 963880277192015879) (lf 14564139169) (lf 14564139169)) (node (lf 1581241) (lf 8043744286519220420662) (lf 1581241) (lf 1581241)) (node (lf 9224371956382669815962) (lf 1130534358286712852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056413) (lf 127555698294832) (lf 2056413) (lf 2056413))) (node (node (lf 999887088878043286) (lf 131951865233436) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15503909059) (lf 15033253984) (lf 15503909059) (lf 15503909059)) (node (lf 9445746397716005126304) (lf 936845487368699952) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 8486457122796149047324) (lf 15101075617) (lf 15101075617)) (node (lf 14564335817) (lf 9150485886046581620800) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 1130522267685158992) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 253963) (lf 3391851) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 981901273039798312) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353737) (lf 963886875604074580) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194605) (lf 7969903243938975268876) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408787) (lf 1026920777309929483) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833297) (lf 981879283881033772) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332425) (lf 1130480481410842632) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859795) (lf 1071957877122252832) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 1117015862219309152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140750441873568) (lf 1035927976967716918) (lf 140750441873568) (lf 140750441873568)) (node (lf 53332690034775) (lf 1130511268944838682) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 127557845844056) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 8855446047466539712540) (lf 15235113123) (lf 15235113123)) (node (lf 6107521091) (lf 8265123235300205346880) (lf 6107521091) (lf 6107521091)) (node (lf 13208400242012121219110) (lf 828753600028393480) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 130303739125925) (lf 1117015860944044072) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698586323) (lf 9150621005030519259220) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833871) (lf 7674638249566820237332) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10256777044238822162438) (lf 15301640199) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416491669) (lf 119858981978166) (lf 12416491669) (lf 12416491669)) (node (lf 136904298930389) (lf 1130534357481406472) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986798647) (lf 1071984265669754916) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 7084324429206577840156) (lf 88521223397517) (lf 88521223397517)) (node (lf 5704818755) (lf 125357748158536) (lf 5704818755) (lf 5704818755)) (node (lf 8265145767599913156766) (lf 1130534359092019232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315431437) (lf 1116998268758081600) (lf 7315431437) (lf 7315431437)) (node (lf 132506789404901) (lf 8781623031379431981064) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 385067) (lf 117659287601196) (lf 385067) (lf 385067)) (node (lf 119311307530437) (lf 1117010363385987158) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107185) (lf 8781623039076013375510) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416458903) (lf 954868679756480523) (lf 12416458903) (lf 12416458903)) (node (lf 828762948696850582) (lf 7896107283534492270646) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765570287955625001034) (lf 138004279689228) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1153058410315186360) (lf 1071984265803972646) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080595991) (lf 8264961085922410414108) (lf 2080595991) (lf 2080595991)) (node (lf 954873085387358340) (lf 126458199326806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123710025179345) (lf 138004279902246) (lf 123710025179345) (lf 123710025179345)) (lf 3293463))) (node (node (node (lf 1269899) (lf 3342687) (lf 1269899) (lf 1269899)) (node (lf 1333091880732508196) (lf 954868679756480552) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695947) (lf 8412724213885960978504) (lf 1695947) (lf 1695947)) (node (lf 59930564976683) (lf 828753600296828940) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10403094675) (lf 11543085063) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 8855301941074556616748) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 8855473106447699329120) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107209818288) (lf 972878684917268506) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972878685320429716) (lf 1008922871206674439) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362575917) (lf 963870382929657910) (lf 4362575917) (lf 4362575917)) (node (lf 761947) (lf 1130494776001740822) (lf 761947) (lf 761947)) (node (lf 140754267504860) (lf 8191327243009885143088) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 53330676293661) (lf 7896071240443822080028) (lf 53330676293661) (lf 53330676293661)) (node (lf 126458200129730) (lf 131956697071716) (lf 126458200129730) (lf 126458200129730)) (node (lf 6913040483) (lf 138004279984176) (lf 6913040483) (lf 6913040483)) (lf 3195173)))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 2885984291) (lf 8043744272225569259548) (lf 2885984291) (lf 2885984291)) (node (lf 14564270217) (lf 8412670166292385923136) (lf 14564270217) (lf 14564270217)) (node (lf 130307766132933) (lf 1130525566756962392) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 647199) (lf 3539307) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 981902372551442472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670280) (lf 8412697198885266473044) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175177957) (lf 7969930265536739541004) (lf 16175177957) (lf 16175177957))) (node (node (lf 1286293) (lf 12886040640) (lf 1286293) (lf 1286293)) (node (lf 1080961229026328720) (lf 9150593961442522431532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900407449987498056) (lf 1130491476527284232) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 991349) (lf 828753601907441700) (lf 991349) (lf 991349))) (node (node (lf 33537319477275) (lf 1117019160754192486) (lf 33537319477275) (lf 33537319477275)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 138004279803930) (lf 6376087639) (lf 6376087639)) (node (lf 3318163) (lf 130857454469230) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 1116978477548781596) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 8855419045659984740416) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108608643239) (lf 1044931879700398088) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 7084369473998944649260) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 8412697199984778100822) (lf 14430134467) (lf 14430134467)) (node (lf 132507192058031) (lf 7969930269934786052116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642899) (lf 15436177510) (lf 14429642899) (lf 14429642899)) (node (lf 11946721428) (lf 12214681654) (lf 11946721428) (lf 11946721428)) (node (lf 16711885013) (lf 720652914045222924) (lf 16711885013) (lf 16711885013)) (node (lf 16712130743) (lf 828759099599880230) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682645) (lf 8043555121041219354652) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734143692805) (lf 136352864600136) (lf 46734143692805) (lf 46734143692805)) (node (lf 1004422578034032798) (lf 1130514568150859812) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244303))) (node (node (node (lf 79791760605864921497911300) (lf 3178841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 1116992771199516712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285802430476) (lf 8412670170690432434248) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 132506789404873) (lf 828744804203675660) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879587985) (lf 10470121500) (lf 11879587985) (lf 11879587985)) (node (lf 909359) (lf 126455380754476) (lf 909359) (lf 909359)) (node (lf 990910679573217476) (lf 8855446081551400173658) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419363505) (lf 828753601236353050) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805747849) (lf 1008911876090232839) (lf 10805747849) (lf 10805747849)) (node (lf 1107986675685179542) (lf 9150485880549023481910) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765570287405265141786) (lf 1130491477332590612) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056411) (lf 999900283755282474) (lf 2056411) (lf 2056411))) (node (node (lf 6375596055) (lf 109961632350236) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404100) (lf 123159932829786) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 123709890961617) (lf 1130511270018580522) (lf 123709890961617) (lf 123709890961617)) (lf 3277083))) (node (node (node (lf 24740152582149) (lf 3514795) (lf 24740152582149) (lf 24740152582149)) (node (lf 58827026571307) (lf 1026926274868150312) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958095) (lf 9150593976835685220424) (lf 1958095) (lf 1958095)) (node (lf 13355938164705535475786) (lf 1044928581433901068) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 12013723795) (lf 864785690750451723) (lf 12013723795) (lf 12013723795)) (node (lf 35737416572945) (lf 8265042159511796252716) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134423) (lf 8855473108646722584676) (lf 14430134423) (lf 14430134423)) (node (lf 958547) (lf 7969903251635556663322) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 116555346771979) (lf 1269787) (lf 1269787)) (node (lf 532535) (lf 8412697182392592056374) (lf 532535) (lf 532535)) (node (lf 6510321693) (lf 1130514567211335702) (lf 6510321693) (lf 6510321693)) (node (lf 17249018097) (lf 936856486981271620) (lf 17249018097) (lf 17249018097))) (node (node (lf 10625756967207516225552) (lf 8486367050803601473564) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852101) (lf 136354877866086) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181459491) (lf 118759604789336) (lf 7181459491) (lf 7181459491)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p37861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x652872c0d321c91f263e488c10f4d45ae6c8867b1b313fe67fc8d1ca2d31d7c3b5876d1fe2120437d86c6a2cf11d405c5165859a0b3c6e4516388d245028b0c2751b71457e0689116a123029c05690909a73457c8b08d39033634f28b0c1a7033a35728afcd5f1b1606846a0515d819635028adcdad03a235fa35dc0550f821ff405186bb04bd452e05190cb1011201e45f8806a25f452c8978d46a2b311ac2338461226e353c706841b22af00ec84251558ebe40d46f05153915e1fea8a8c1311af1453e06380c11a2d453613782731a41452e14f82971b7545263f79147915e1ea2895c05504e644aa8a2c67b1b9d450e3af846b228340d46e7513f841a16ea89ec053014643c409d513b82d6348a89cc0cf014544de3af913580f6111a899c0cb018e347a898cc510d5e314a897c2931a8544b65cc86af172d44ae017805aa25323043d9509ba1360c1a893c75f21f53f8e38387691fc622aa892d1031c31448e8818d54a15f184438390af1101448606b911f808a021a88ed113222d446e4608808a1df43bc3fd510388fa440a88cc0c1053e0c1a88bc0750076021a88ac6a917f5444e3b78155029e0712888c76f007600f40e4510988de4422887c7bf0145443610d828ea217088412c510980ea1d7c22351038ebe440a883c023051d441686b8daaa207140c2df51018ebe11ac87fd0351bd9427e03b909ea1fb1f4c09850fba06a366287cc05b000604c287bc03f201d208e067846710450c2618480a2a1db43b42338d2ea1eb01ec23780b88f371e6c05150f3915e1f4a629cc550d6a314a878c7d321df22bc3df479b8f361f02876c2d321ce34bc411c0a30d9e0c263e183090f3f1e7c41150eb8cf635fa874c06f00e23642873c0cf018e34ba872c075037a4242871c8bf0f9d358603a81990336021c0218d608f1f014c3c750e180b6425e05190970f491f7e45087dea1bf103c1ec50dd870e07e286dc7fd0f371e6c3ea8130a16f42dc3fc50d983ae04c286bc1b7217d435645f87f8a1a723043ed50d18592433e114828ea19b1f6c865c8c10f7943263f581faa18f032c862c1f92187028c860d0970fd542fe3af909380ee064a3cbd093033a01d46ac4793814e0c6a3c7c0ed01461eec3de87bf0f1e1e4c3cb87eb0fb61f4c0fd81850b2e04ca85ec7d511421ff285dc13100b642e63e790b7917e1e9285ac1f9021a42ce3f690b191821f22857c8d3115542b60668e1ca15705ac69b50a9918e225a853c7ff01461e7c3e1509f8ebe427a852c7b50f2e1f2c08650a380ee427a850c22104ad427e07e8196a13b0c1484dc0a32133206c84bc8bf0f7542563af80cf060a206c3c787bb0146118c84650938332066c0ce8d6f1ab242460218086a11f1d7c234908da06a3852845cdc72113089c13248a78da61e863d088a6a10f01047f9508581a201a2841c75f210301dc0cb507f8e261c241fa83f708fa141a83ec51d091e40f283dc5250eb108c611882330e3941e633087548f471e8c45d5077828a0d7283ac7290e9141ce10481caa0e31cd4276506f86520cea836c73f06ce1d62835c73f0f060dac3ac505da0ba173a824c77f209141a61168028a0cf173c39184ad10f621542685065845201141265063896a4162830c3730675417e2e6905d90a6231c43c505b896a149c82cc5910242138282bc36f20ab049c19d50538e7a14cc828c783209f0dc43ac4855916e2152826c33b00920932432c8d310c9412e43288d31161412632e8754a08f037c18d5045893a17ca821c6690ea9216e469885a86230c6418880b8a0830b9c144503f8a6e1e043aa503d8e921734254c8b5116e21ea24fc49f015612a281dc6250eea137a81cc7230a1a12b42675037802e00941eb503580f611dc1d38448a0671e043ae50318f021e14339502f8ff222fc40d45b788fa07b428185b6a05b0fd43a083f2a05722843ea502988ee409e1fa863d8c7a191438e5025816200a2811c7210c3240863b48885116e2322116c22b045a1c7280fc74108ee0fd280ec47707e5406e39e85b4a0331bc437d82e5090202e280bc70b0e2e141a80ac47303ce16da809c7830eb9404639d875a90df22fc437500f885601a2806c5410eb9402e23984a6a013036c0345007884e01a2802c0df07220c8a801c8bf1095400608a8fff847e00a27fec2e50d91110e03d847708852f66384850717b13fee3b5876f0be5176e2ed85d30eed3fe669685531a653fde28387411fe93fb603d83a11fd93fd6238840f0b730e7c1fa45b58b7202d42da4ff381ba10940344ff183ce177423985ba9fdf11c420d83f49fdb11bc2214feb88e2106c1f94fe9897e130438d83391fcf092c12180289fcb15dc21d868f0aae1da44328fe391a6230a7f0c2e905153f7e347843b0d053f7638f874b0c223f6e4598883918e220a7ecc769102a22a44654fd78e361c340f4835a9fab15dc21d855c9fa7124c24c80b89fa322c4468c8d311a13f3e3c0836d1f9b15143ac4fcb820a06427e4cfc9195a143c6634fc98a26146464c474d8e3e1cb43a64fc797560de44f74fc586f20dec57b49c794060ddc4e34fc3897212ec0144fc18d561ab40514fbf8d2e0bf436a4fbd845e0b9c1364fbb8ae6165c25885569f733ee4289851518193ee6604851d18553ede7db8b570a3a2dc27dbc5130a2a2d623a4c71f0e91) (ReplayFast.packedGroup 6 0x22fc3f5837f03f148368ed834302fe46f4059920d0cf6488613586471bcd48760599088a41b0d0c906508b868602cc845520d816609ac32886471c4d47f613a8dc4a34b17242484439a13e07ac6c282511aee361c8d2825d816a02cc32186ca84a3078c0f5909f039a02d4059805104a209746b98d85018a0b6c9048439241a028c3df88af0ff644341388d7523ae35e4110825f0c5e1b2c8d2510d816602b48508257221a35e221cd09f04ba0b6c0f18d73018a094438a8709049e0d84028876b073235ec139838d122610e212ec1e300ae09748fe9205818a44cc6d551fd84ba094484f87150e12093c1b0817f237a078c0f581cd016a02cc028920504e609c46fa8dab1b7a47f44509217243d481612881cd05b642ea86dc0b3015a428412b910d1b4d42ee02890f910ea1ffc12b800d000a42ea12ec25103d6073405980ad00a2481416d90db04ba43e443a87ff2142095c8d3d10d1bc943e602887ad0fae43e286dd20505b609440f181cd0166014406280bd1a8245b48f58d5f1b4e03a486d90a084bb481416d8251039a02d40598051234e22843e087fd04ae0974004862f01461b2c90ac46d211d469e1289215242e469a877d0ef04b9469e0f180b50166469a90ad20504a2427c38a8709049e0d843af8a5ca40b02cc05392050646078c138921104a2427c38a8709049e0d840bf91bd03d6073405a8051242a47f4450921f243a078c0f58db5242e389436e8e229b6b36d436e8db6a43f1d7c59b521d84e205fc8de80b3016a07ac053920506464854056875f0cf61dec2238e10a43740d46d652178fe21f540e680ad00a21d7c098813901ce165c0ca819903f5485690b91d71bca48546f352179b8637143bd86dd1b8d48160f18271242207ac05a80b3070e481490b8dbb1b8645c418a86c724331dec6e3521783d6475c6f28de7242e485636e9214a42f475c05a80b30d8e48563bd8de8a427369c8eb8da2a423029c05980c5017a03246d18db51a8236bc15d86ed063d4816128817f237a078c0f581cd016a02cc02891fd11421f543f890dd1b66469e6da877b23d236da86ec1cd015a01443af813103f2039c902425186960942860c0a3218207fa128c1e3213e01443b58d73018a0b6c1288399231609cc1c6891d0873427c0f18d73071a07ac6c29209039a02cc05187bb117e206c18586cd234d094684f90dd1a7600b40f58d8524120b6c0f18d73018a073402880b3241a028c3de88c10f221eec45f87eb0f4a1ec40bf91bd014e02b43af805b04a210e40ca819903f2020c1c3920f85220c6a21cd09f016a02b43af802501ce112400984391afd437684f81eb1b0a482416d81e31ae603140e680510166483405187bb117e1fac3d2916d1ab600bc02d82711aea43748d7520d80e201b46bc920ba3d634ea904c75f08d2481e81a8d7ea40b06640ca520388d2028a8c5c34b1af543760cc81e3213e07346ba8d7321ba462a900c1cd014e02cc3b682c71b46437418d51fd85aa088403887c10ffa028c12f862f0d6e1b2c8fe51ff8176031405e80c91b1634f46cd839105761bb419251fda11e38928fdc0ed03ae01c41a590f38306473c87987dca3f345d45d450cb8026028c8658790a3ef1f0c14091f590ea203a8f9c6dd0d8536f66de8ddb219f01e4867482984420e144128829115e21d43fd87c304be028c317846d211e47c617286caa3af08a48eb51ef889236fa8f6c2cb23d60b5c6e451eb80ea0ac414551e98dba1b1a8f3c8c123cb1ef405150cd814643340c150038146124480187baa3c70b9437851e1805e0144062819b00ba1f2408651df818a02f46d2916f1a89477607580e91b1e427c6bb51db80f246a28ecc0d50635475e03c82af051947568a481f8a3a3014405e91d0a3a7031405e8dab1b4646bc6a051d1810601748a387b4a39f03b409851cd8ae612c42cb8558a397037c0f190830046427c03b87150e120d84171826701721af419151c980e20a028e3d18d238b09dc8e0c805117146668cc80a2a31b1c7c8c646bd8d7a1dac3b691c0832701dc3b7875f05c60c6c05380d50326420c07b81caa3870ddc17b838ea38311c437851bf8eda0b2416382e1051d46f68c191b106ca427c38a870906b546ee02880c503a207e409891b9a1e61fba249c76f0ebe1dac2da85bf092617ca8dbc80f10ea1ee28dacd8d2367035415d831aa363460c1b28d94a35f01d406a82bb223d46b610b85f2a35708e419f51a9845e0b9c147479d901e004c43a879ca34f427c05a81eb0d8e36148d2c77b1b11468e1718264a3431d2c8cfc7691166231c4624805915220128cec47d0b75466e00b803b03960652861d0c303f9466645087c0a32f0e540b08398a32b1dac0af8165072d05460a89193829a0e5a8c8c6e10d8d460e4a2917517520dbc3af876b1b2a460c1cb47a38f4621628c7c2e3211112a625485cea3171dbc05980a703c6462c18d518d8e4e1d2a8c5c2bb039546261b78338a30f2354433c8c710cd461620c84a2a307078c1058192916b22dc45a51818f86028a8bfc1090675214e4638852a2fb047c19d517b8a5a17b28bcc36f072d45de3678c00a2eb0dfc59f481d850e202c40488af11821fec40e90a122160dfc317917386161b34360517180ee0a3414580230166420a8b7c1e321ad427e0f4909ea2db01dc3af80f70372)) (q (ReplayFast.packedGroup 6 0x447e1288d8f00de073405380ad00a2031c1848291052e0a4c6a2911f1b71374e13f8da503ce358e3bd8dd488730144138803100b509fe0e68dd31ac643cc13f805105b610e48ef8251016602b414580a7237a364c6cf8d91063e1b746d0867b224d10e66b181cd1ba6031416d90bb04e243cc13f8251016a02cc3af9201237a364c6c691d708720c543638da1206a45aa900c1cd05b601448efd1cf0fa646ee45788250709358e6e981f1025e09440f7827f018a073405980511b1e03b48e791df23761f4c6a28199033622bc6b18825212248146e482d70709374e0f8812f04a207bc13f80c5039a02cc028834b1b1e01bc0768dcd23be351490081990336358c8488291240a372416b920d235e36e40b48031043e374c140880b101222bc46087a90fa61fb402e81330a2207fa906cd631b9a1db419b82c2a40b0a4402891eb056a372c6dc82d104ea00c4182805b228e207a900c2511b1e03140e691ed80a236f28efc2511b1e03140e6805122cb06746dec0ed00de060c3af87dd0fb622bc46087d30fda04cc0fd84e90b8216d213fc37f070e03140978251039a029c059805104fe10e46c7806f239e1f3c3ea88bf11421ec43d287c11b7a028c8b28db90062016c13a8dcb063647b414891df1a89459606280a7015a0144900805b005600b46a291af010e372c15a9164a40309446c7806f070e031405380b305e6372c8d7831b1a8a0a446e2c02d23bd36f63af87150e120d8490f9175087a450221cc251039a02d405380b3015a1d7c87984391b2646f46de8d8d23ae0c8c6cf86dd1b42111c8b54dbd818a09440e680b501660144138821d217643e416e88751b421ffc9004439839a43cc21c80c500a201bc8e787cf0faa22fc45087a50f821ff46e28d4b1b7a00b4138805aa1e7031413982cf2175371602881cd239e1f5445087fd0f9e22fc3d287b10872031405a80b321e6371485d805b05ba001401891b52403096c8eec62f0d95371606280a701660144138831b06460a4490091dd05ba46d436e8de723ae3712900c06f016602b410d8005051e351c8efc19d0105477603781cd0ffa02d4059825f0c5e1b2c35d91b59bd2475c6e350f380a207348e787d51142203403780a70166088416a831b1b770a441404439818a073405380b300a210e403791cf0f9e1f5445f88a10f4a1f043fe880d21e609cc1388dbd23d60c6c19191b3052236ec6e2822105aa1b7414180a304be1adc6e34dbd839a02d40598dbd04420b54051825f220218bc3658df884ff0e1c0f882510ede071c13f843900de1dbc0f88251038e01440e68439239e1f4c45787dd01da43f60cc8182a1e703140e680b50166014485d805b059e0b5416e8005006236f412d91eb0c5e1b2c6f44439818a09440e680b3087242ec16782d51b2647ac6c8443984a202cc1398271236a364a13fc251033207340288d8f00de03b48794251839a02d405980ad0ebe1c54384909f03d6078c1288439241a09fc1b091df1baa369491892351b9245c414782910046009c0ca84490332373c03990fd071a487c6e5921723d622846a287b7010543f691891df03f246ec3f891dd1142358c3db916d0106351213fc0b50166476c91f90dd245a09fa86ec07100e6455213fd1db241a10e40f181cd00a209fc6d380c52402028c3df90dd115e000c87e5201a3b602d405982df245637a286ec43903c6476c6d380c5247e48340e680a7016602b4028875f0f761efc45f88af0f621fac3e9813121ba039c1c3838d032a376c0cc831b244e0a44041427fa402483421c81cd00a209fc001920484ff48049068439039a02b4028875f04fe0654073920582621f5445087c1248148060f18057018a44cc05e92011b5509fe0f1805704fe481413f82d7033248fc906843903c6073402880a30f761efc91388bf115e490c3f587d3052e04e49238daa84ff066491f81cd00a209fc9009241244f483421c81e3039a01443dd87bf117e22bc3f587d3026204e40749227248f166c0fd524586ca0d6a913cd4122da357a900c17f237a078c05a80b3018a03246d78d412212489c6d6427f8332476c0bf91bd03c60734028876f0ed601f405e81cb24860a4413f829b01461eec45f87eb0326480419b8396a48702f40e6805101061ecc46087bd24830b5c051523fa3b6483421c81e303d6073405380b3015a01443af8db31bca031403882d7247e028c3dd87bf117e22bc3d887eb0fa643740988387071a039c00180e91bea06546b6831b033245b414880831aa948fe0f5875f247b48e491dd0351c2148e605a80b308d648ac712520da41a07ac1a182511baa476c6f2817f237a02d405980ad0ebe0994711802704ba112471292378cf63842906c25103c6073405a80b3015a01443af920d23be36948b19231246a37248b8828f0522008c0138229032a11246dc81991b9e01cc91b88c10f66020c6a291eb1b960e341688275213948de3de87ed01460df40fc523584a205fc8de80b5016648bc6e7867b1bb21b2c919c6411bad48c6016802f1a8a45b46b1522f8ebe40d28b1c75f22c5483605a80b3241a48b6236908f24571944365522985be37a2913c67b232236da912c38d0615488e8ed921d1b75483690691db0686078c0e680b5016602b4028875f04ca008c0138195089206646d68de1018a01c416b80a30f76) (q (ReplayFast.packedGroup 6 0x2d405987f50d9618bc13f81e50d6e09440568051221a36746d9806f018a482c8d392111bea0e34817821b04424772908c0b501661b1c3af86e11c32483681a84631c21482e88687f50d6e09cc6fa92099226388a8d3c1cd01461efc45787fb016602b46e2910b234d47761478de4a21b436c05a80b30fea1b2c317827f03ca09440e680ad00a21d7c8ee910d1b1603148dd9207051e009c10d84491b8a01cc6cc5207a1d236441108dc4a3771d7c23490faa21b477486d80b501661fd4365862f0d8e09fc0f281cd00a21d7c037910d237647fc6e28469243547fe06380c91b561b846d751bb816602b410d822124814436062806f23ba436c05a80b30fea1b1c366827f03ca1adc0e68051221a47fc8dd909981460e3484c830aa3ff02d405986cb015a11a48a0838d205e086c110828f22a9477613991bb84a21fd48ff827f03ca1a9405a80b30d8e46ec8ee51ff9b2647a64898d9ea3bb36d46d551bb816a02cc3fa86cb04fe079435b910d228319046fb510d816a02cc363876f0ebe1dac48986e10bde386c81a85c91c26154c5ef50db85b61fd41688dcb1ba7244c6eb47f58fea1fe616f82db1bb11fd63fc827f03ca1adc12881cd016602b40288dd31bb236846db8e25211e01bc05187bb117e1fd486d8de9051e0a2c10d82290522371c13880310479436e1288da100de0734028908f01461ef446088090fb602d405380ad0ebe088414082910f2e061c2a984471c29374e3fc86b70ebe1dec6ea8dd3214f11ac91d4dd39ba6379411082511b3a01bc0e680510ebe028c3de88c110120a1c7e0c67b2475374e1288d9d00de073405a80b3015a01443af828f004e086c11484491b863844138803108d63714051862f0f7622fc3d2923e869b0d341a28fe285bb1d7c16e48298cf62f923fcc27f03ca1adc12880b30ebe031406380bd0192362c6d98db71b5635046d791eb2212369c16ecdad0cf6154c5f2427f8d6e09fc12881cd016602b40288d711aee361403787f9241220a46bc828f004e08a46ba82711ba6362416e8fc11b8a031c05e920b1af53f0605a87090e2618bc6c383fb07ea10742834dd384fe09446b886b71b0a02b405a80b3105235e41478d77045235d413892090ff201bc0e680510d961b1c3178dd305b637168538258905309fc35b8d85241235dc3fc82511ae201bc0e680b50166014416a88291b121b2c363862f1b8a09643ff88750f86028c6e9c0c7019235ec3708d809b8b09cc6bd89131b0d20a613f86b70ef6361235bc27f03da35dc35b82731af6361c48982511ae209c46ba91d71af21fe403782db03ce35cc06281cd00a220a46c4875f050e202446090350f7a35fc23580a2905307b413f8d770d6e09cc6bd8d87122636241388d7523ae35e43af8828922702d405991e8905319ec90346b784fe07b46bb81e71ae61c5438483610d6e45d488f87f904a235c403782db018a073405a805110521ffc43a87c3014610f489b8d7e90530b6c3dcc37f04ad1ade13f81ed1aee1fe41288d7100de0b6c0f38d73018a073405a80b300a21d7c3dc82590c5e1adc3658d7b1b1240d46bf846b01461eec3de88bf11821ec440489131af219ec14346b78ff209446b8806f1ae603140e680510ed60bbc1cc8ba9205e362435b92428ff302cc056821b04420a3c6bc47b980a209fc0f682511ae235dc0f38d73018a20a403782db039a02d4059876b0ffe1fe443a88bf0f86206c3dc918b07320c2c5d486cd1f821b1c6c447b983da09fc0f38d73018a09446b8806f1aee0b6c0e680510ffe21d43e180a30ff622bc40587b9016a02cc3af89131af2088414386b91b121b1c3708d81206a118c6bf491384a207b46b8806f03ce35cc06280b3015a0a2c8f582911b8a34ea414c2db039a44348dd87fa840f07343af87ff10ea1f5c09d859b0b3e477c1038b7c8d771d7c235921a84ff09fc6e990db069604bc38a870906c229641a582db04a2073405a805104e609c435d8d8b241a36546c98d8d1b3e0e448eb91ff122620a46c846bb84e209cc1a582db039a02d4059805100de45046d59211242608841c28825104e22bc45087fb0d76097c8ee8db6a28309cc1a581e72282489c70083911be9490e16e8051018e028c3dd87bf117e22bc40d87fb0616096436686a70c5e44c2817c2cf016a02cc36586c70c5e1b3412c902f061549061478da6a47f0fd41fe805ea46b231c902c8ad0e0d436e1c38dd304fe04bc12887150e120d2c1b09205241a436c52c922780de0b6c0e680a70166014413982711bea370c711831b0646475c8d986dd05221bb46f28d551c4a386411080bd08ce452c14050db80de0d2c16d81cd014e02cc02881e7239e1f5445087fd101a436c13982711b56484c18d82211b75487e3768322a42f22bc3e991cea41b36740f38d8aa40b0d2c09782510b2a07bc8a0d21f0b32081459c4dd384fe04bc128875f0e2a1c246c78da503ce0d846ea8dd32282447a900c37f1669447e1bf921e9ba709fc6d281e71baa458c05982511b1e01bc0e680b5015a01443af8dd31bb21b1c366911f1b920a3c1458027052211246e7855323be0c546e580c705a20c228efc75f1741447e13f8da503ce37541288d8f0ebe447c5d091418aa6450288fc0b304fe369416b80b51ba6376436386cd03ce37548b18201223e372c893c3911b99) (ReplayFast.packedGroup 6 0x43ac6c447978142094413f91db21d2073405a80b300a21d7c6dd81ed0cee41343cb9035030e1f6c46087bd014619e45f291ed0d7236da3cbd04d01421d7c3cb8be50d7210d484647979b7a413405980b504fe36ec33b81ed014209448ed90e9039a029c028875f01461ef446087db101221043cb9035221b3f04875c0ed03113f066bf8011802211026ded04d016602d413f8dbb0cee07b48ed8675242136ee13f8dbb016602d433b4dbba09a09fc90c80a104a2476c87481cd00a2028c3de88c110121f6c87481cd030e073405391ef0f2e1d7c5f290351a2b1dec91b47979b6e1e5c1488189001a0a023e2c7c501450286128827f23b643a40e680b5016601443af80a103ca079c33b920b2432028c3de88c10fb62024826903504ba0d3c68a80ed030534563d4881f8ef638423d4c5790cf6154c2aa8285050e344c3bc837b22190d3e6c285531afd097671285532119028613f81cd016a02cc3af8fc103da028433b834f206a48ac33c91ed04b919e66c4846b1afd19de8ed922b20050d3e0508fc103da094413f91db21d2073405a80b300a21d7c05187bd11821f6c404903524560d3c0c1800d01da0a1c8758d88869f09fc8ed8dbd1b4d02867e081ed069e4134050825d903e36da050c27f23b619d405081810332097412890e9039a02d4028819b033a19dc23591371afe35a46a791af212236fc1488031043e0a0440588af0f2a1ea43e9801300ba469c1ce83fd09d20fca33bc433211919d68aa846b1bd10d3e13f91db209a400c7e081ed209a0664128827f23b643a40e680a7015a01443af80a30f761ef43df88bf118222bc3f588090fa6484481a834f1b6e36b433d828501020a440468d40869f06042bc819903da0974128827f23b643a40e680510ebe067c0cd819d1b76469c8e784e909620d0c2da85c103fe19dc8ba86750cf219ec688834e8cef0d0c68a908d22ea19f433b834e9b77356c69d91af1b754846128827f23b643a40e6805101461efc45787d3016635e48e7834324413f0613f921923b6482c12890e9039a01443af82d70146484c3de88c10fb620248268183001a0a1c9088fc11c49486605a80b30ebe48ac90a923ca427066413f91db24160b5c12890e9039a01443af80a30f7a2304404904d242238946d99035033606747088d6d1aaa19ec8488291050948462a9877b211b1d7c846520ba2aa154c6f251fd814e02b404651ef8fea37a28eed18f066e0d6a6ddcd791a7635d4848821f1b75469e0288132a2cb09ac18d8343070e0e12886c22504461a747f1508f84fe476c128908ba37a45ac6d044418cf611026dec25104fe476c6c881cd00a207b46de8d78a0070b5c9144d6189d2209607681328d631724801425d84fe1ac405a80b304ba44049158df880230b5c0078011031210fc143425d84a209fc8ed90e90d62376c16b81cd00a2028c6fb87bf115e1f4c12886b11b2609fc8ed81cd00a21db412e8df9104a36ac3bd8df503da35ec07681311b7a0d0c0cc819b033a359c6a5921d05864242412c1e70d6f1dec6fa46b184fe02d4059922b0d6e09fc8ed82d10d621dac845881f104a369c1cc8d611751207e235881e904b079c358827f23b60b4435b908b04a243a40e6805101461eec3e088bf1142206c413877b1bca0e141a1921d104a370a845c25104fe476c87481cd00a236dc6f481e71c4a423c05187bb0f8222fc450881b104e0e14845882584ea0a4c18246b784fe476c16886b104a243a40e680510ebe1adc6d08db703ca079c6c48e2501da423c05187bd11821f6c0c4855321191ade028825104fe1ac48ed82d10d6e20946b0c67b0ebe1dec6a181e72435350e3af923a903f1d7c35d846d103d0d3e1a783471fc51ade87491b10d6e20966d381e70feb1dec6f246b78712073405380ad0ebe1de43bd86b70fea202446087bd01461aec40fc1e724751fd614282f714e11ade3af8be508d6153c2aa80a30f7a23043ed8809050e0a14006822504460a4414b829903063f8c0cc808d1a111ac61c686b704fe02d405986c70ed607c41cc87f5103e476c168876d0d62374c161822704fe09446d081cd016601441328e0706860d441c28d89242e2092358c25104fe476c87481cd016a02cc05680510ebe1ac484e82751a8609949118ba9004e089c33d91ee9a87094413f91db21d2073402886b101461f04450882706860e1240fc2f905fa29823fac6b70ed607c41cc838d17551ade0f8827f23b602cc3b5876d0d6e4134379839905a21fd416182270c8e099a3fac6cd03e2094413f881f0fea350c6b090db852e374a6b0c25103da09fc8ed81cd00a236448b28d78903f0144018827500b61ea4457881f2449350e0f8827f04a2073405380510fea07b486d8d751b1a350c6b08dbca1b709fc05987150e12089c92282648feb02cc0f787f51b8542663dd80a2a09b09fc05a80b32455374e1c68ad08d6f09fc05a80b3245a165436681f104a209fc8ed90e9039a02cc028876b0eda1adc37981ef05a2426413a838d06120a4490c87f58e2a089c13382650cae0d4482646b78b2a07c4128827f23b643a40e6805104ba1adc16890988d6f09fc12891fd1c0648741a881ee84ff02d4059876f0ed61adc13f81e50fea1b1c86d8da51baa374c1cc8dcb071a375c36d85ef1ba217245d14dd3a1b6374c3fa50dba1b6)))) (q (q (ReplayFast.packedGroup 6 0xa1a70dd1251b0136f6028862f1b8a09cc8a04d09a20636220c0c1d900de06023bcc34b1221153e36386e10dba386a111c2d703b201bc2aa854f0cf60a1c4a282850d3a003410f822504460a443bc818303320dec0408fe31a12342c022808e9a271b2c32186fa912f225c463867591aa1df2319c4730902387213fc0950ebe09fc223c07b08f2111a13fc1d9012a02843af86331a2609fc233846b0cea440c7068079235219e47f89143069636b487990eb1bd909fe68982df03b2025403780a100a21d7c05187bf115e1f4c13f91db220611f46b08d7884ff344c04a87a9221a02540ec82df00de014405187bf115e1f4c13f8d75814201443af910308fa35dc6b0cd610b7d09fe03c82df00a2028c3df88af0fa61eec45f881b01421d7c38a870904fe02dc2df84e9220613d41b0915504e635d41468291060a0c1c35491749aeb1efc45787fb0f7622fc3d28051004e086c114825904ae18bc1a5907f1aea0ff46de515580a2462c09c8d7a84ff01e4050876f0ebe1dac3b6828b051e08a4164847d0b7e16ec05c827f09ea034c2f9510d80f2025405090eb85c240163b7875f0ed611f42df85bb017213d407180df0be51ea616f806f03b202843af8dc9220611f43d48d789c4711cc2df4d13812a18cc05087150e1237a470a807923523764689843d22060d846c4834b167d344e6f48079235237643fc81d900de02843af910308fa36243d4c5bf01da0d2c274913c8f231eec45f87a51bd201e48d48dd9087246d2319c4810c66476c17586778d96190c6f34633814212040ec8251086e440c1a28dc91bb635e4318c2730aa30d2c85d443785a20b6c6e543898ebe12042df84e903b201bc88183451b9206046bc43458ed61db417486c70d96190413f86fa84a31d7c24085bf09d216ec0ec806f0ede1dac17782e50d8e1b8488184f50be6037c05c80791bc2372433b8d7905b6118c0c0c0ed069644f204ac75f206a09442a88e2500de38440c080c5018e02f40648db31bea355470c82a11bca19ec04a8e2305c61bb48028e00812b031c6fa80bd1aaa0a846f280c91c3202547128dd504420a1c40588af0ff60d143578c010dda388a1a2c09500a21c44384910b17f6016432a841917750a8617091ea8303154470882510aa23894235806f00a2076416f80a30f7a23043ed88090302476c6f2867b0f520a1c0068182830309442a88e2508d601bc0ec805105be028c3de88c1101237540c08de50cf6088414341818aa237541288e2508d601bc0ec805105be028c2a78555030237d413982a10d9a1b3c70c8e23068a02a405b9184868b0284238827e854301e416f80a30f7e22bc3fd87bb117e206c689830b21360e24148828d043608a46e282571b8618cc318834505423f8a0c0c0790f7a23043c887bb117e1ec42a8806f00a20b848f5828b051e3554148821b005a020c21b81810025154691785509b7b00c402f481d86c2055c1ac479d872237ea2a8c2510aa60d363bd8e1484a31d7c128834c8a9b11ec89b434d8a9a01bc0288e11069a11d43ce82cb05ca0bac1748df51baa3794063822104e607642a8843d1039154623a80511b8a18bc2a886c08f3b0d3423a854d0d8e154636d8e22869b1534708854f0aaa344c03780511c3203242318551016e0b2c17282eb05d237d46ea8de504e608840ec8dc5014618bc3de87bf0d82230445786cd10121fec84d828721420a6414a867d0699154623f854d0d961904711454d8a9a1e7405b80af0aa6076c037875f088e1542688c0c7017a352a2a8c2e905d60b9416580b700a237846f68dcf018e09cc6de82210d8218bc2d08dc48a9b1e7417582e5059602dc057854d0aa2154c0ed806f0ebe43ac22380511a2238346f68dcf019211941108273014637143dd87bd0f7e18bc45f88c1115e1b0440d88090ff61b34183828704ae1a4414a85fb069943ae3ce82e90aa64552847c5c91269413623a86c71b7b1b6c7094bd99a9e0b1486d427f8eda01e4145828f017208a413f479d8ebe09442a9847f0d96190470942dd8006017213fc0d70591094603d847b088d028605980b504a2028406380bd019209fc6c98d3d1b3644248c8908e84ff09fc05a80b30ebe0b740f391370f3a48ac5ec8dbd1c2220a47124dbd8ef61e743af80b3016a09fc05080c924560b740f28d891c3a36f45e884eb0b3638842f38bde9b7b0734128827f23b643a43ce82dd03ca02cc05a922b1b761f7445787d31b1203b402884e902652f6605980b504fe48ac16e81e723b647ba3cec0b5226e0b740f3827f016648ac12e881f05ba079c05980b504fe48ac12e91db2416079438a87090e26154c33d879d1c3e2f64101820517522fbc8ba851306b60db4601479d814203240f38e19016a029c20b85e709411e5e40f8e148cef376c3708de285bb028406280bd1a8203246d791091b5a09fc8ed8da70cee36dc33d875f05ba10dc5f242dd8142031405e8d41019236bc8848dad04fe476c6d386771b6e19ec0638dab012a0944874876f0e2a1c2416e8db303da35cc076879723a6368c8ee81c48f2f0144018821f0f3a0a1a33bc0a1018a02d405991ff0d8d028613f80b501661d7c05090352456423a050c25104fe476c87481cd016a02cc02880a10f2e07940f386772432028c3de88c10fb62024420922b0ebe40d48f7910d1b77) (ReplayFast.packedGroup 6 0x664148808e8d6f48ac6f442dd83b203c43fc82dc8c2701bc02880a30f7e22bc3fd809504e6427412b8343223d0b76037805101461ef446087db0f7622fc3d2848308821dac3b680f10dee02543af923f05b90a6624184410ed61db407886f7012a48a2079c6b701421d7c2df850309d24552078c483088203c423f8d1281e30764241867d0d4a110404a806f00a21d7c3b5876d05a2028c3dd87bd117e23043d287db1012481437d8ddf17ca0b740c48401001a03cc078828105320a4c3208be30bf61cbc31a888d111e234c4638881115a184c3838be11a1618846874ddf88821dac241876d240a1bec33e82d108fe4904916864107fa10041fa839f1bbd49060508344a40b01bc028867d05a2028c3de88c110121f6c3dd88bf0f4a02543af9205245748ac91fc48b17cd481623f86c10d8e0ba43208de68cfb1a94220809500de0284028875f1a1a076481a847f068a37b48798ddb1b9610dc1108be51b7a028c33e8be30f7a1cbc46086350fb6223c0c488c701e603c4902523d8d9e33aa917c6b71bf1344e3b5876d1a2548b6037805101461ef446087db0f7622fc3d280951b9209cc02f8003031148ae04a806f00a21d7c0c48be70006003402f82f9050148a63af8df917ca41fe3548be69a2b06640444ceb8ebe33ac35a8ce8888311048ed82e31a2a1184915921520fd429e89b8e0c9a2b345422082e323b6025405092272456429c875c75f21d5489e23e847f232248363bd8828a32311fc2388e1ca1df11c46f150eb925e1dec05c80e31c3936ee2e4898a9a2b34542208dbb21e6429e17191db20ff0254050875f241a20a2412c4e900a2140c4128d7890531d7c6f28e25206a20a47084dbb9b76345483f84409b77345422082e3012a02843af8dbb01be24bc05c4dbb8b2a1dec9134bd18ebe2f7c2cd8bd09a2b076422091db08fe400c03780510146120c04a875f0ed61db49148be50d521ad45f38be30c8e1bc25c1c5c903fd1e4687780a28a9f0b948c8444188820254050875f0e2a1c240ec854f08c21e442dd922f0b8240d488183610cf2447c68a914306961ae45c14d158ebe38748758ff10f9e36dc45f92128f231d7c3c89215214e38923c8c4610ebe0b9436390350dc238642348e0c8a9f076404a806f014201442a7922f0ff2028c3df88af0fa635d42a7844108fa076403780510142025491787f901461eec45f87eb0ebe16ec2e085bf09d2165438a87090302386c7f8910306c235cc88f81fe8a9f11046dd854f245a11046dd854f0ff202543af90350f2248f468a8be4a47b0284846c77b1c323794071923a8f230764037805101461ef446088090fb602543af8e1d0f22038c110892f030e0a040408199052202346ac454f85ca153a6ddc44108fe11c470c877b1c3911062208095014236ec2338463245e42326ddc1d90882120c04a806f014201443b7875f0ed636ec2df85bb09d248bc3fc80a30f7a1efc46088af0fb6202442087d321d635d481a910309ea06047e085f30f52037c91dc07905c202e2917c75f05ca483649790049b7711f4220c441103f1d7c232920c8883207c91e87f90ebe40d403781d900a2028c3de88c11082025491f8405245e48ec22081d900de02543de88c10fb6489c6dd81591c4148be03781d900a2028c3de88c10fb60254917523f8f7a23043ed87bb117e1e940ec82dd812a01bc02882dd031148ee91d8790a47b1d7c17286c7206a1b7404a80a10ebe384c2268d57125e035405c523780f20a2c18bc3170171207e230809500de01443af81d908fe1fe405187bd1182210481a9229246e48ec220c441103d48ee3bd8e111bca0a842268d54a46f014404a847f08c201bc0ec87f901461ef446087db245f003c0c4522d9baa1dec6ec52298f7a23043ed81d9015602c404a806f211a112c22681871c1635640cc80470111489e241876b0ede17bc04a875f1c4a488e6db92218b922f7a909c7eb03fd47fe05190f1026546d63af844980f6112213fc6cd0d5e09fa88ac27f0d5e300213fd11517f9025604a80a10ebe1c54384827f0176031406380bd019247b48f591ff00ea11f4908913724263fc46d68da5220646d41b0921b9ae636dc90cc34b0cf62cfa909c5950e2a1c2470691251c3637441b0834b236a2cfc33d8e1ca4230b8c05c51ff8ebe354c7f88d40a3db1d7c6d58ff11be147ae3af91dd1fe2369c1508d40a3bb354c1508de2a17737a41508d5884471f6c404822284ff02543af844704fd35863b5876d0906119c8468d1385d6344c363427f84fe076404a806f014201443af8d6108c216fc2dd84e90b8247748818d7f01da04cc3e787d50fa622fc45088af0fd620343ee8183217643cc70a84671c1a3fc46d681ff033a0e346a78ded00ea0b8c80250bb9afe0b5c05087150e12373c1b0822106960a1c48890bb0d7209cc70a91b51bd947762198d60a3a70e345d451b585ca4012886c0611fc745240ff4d6184fe0b5c0ec809500de0284028875f01461ef43df88c1115e1f6c40487d31fc6088c881847d1ac235fa7f1c27f05ae01bc0ec805101461efc45787d3012a02843af847d0b7e13a487590f31aea3f8c0c091031afd43ce175922aa1d71d7c050847d0b7e13a402888251a1141fe171922a9fc7025413f82d700de076402880a30f7e22bc3e987bd118220246ba82210876)) (q (ReplayFast.packedGroup 6 0x28a685c011014236847e0807905c24014685504d8cf6378a6abc0c5017a355a40fc76f0ebe207a7e0c0112115377e00891bd0ebe377c7e091db232243bc33d903508e238327e0c0111bbe3f0404a80b7016233ac050875f0ff2413484f81970046039c14790350c2611c4412504d88e2366a7e0c0b7016200448de80a10ebe11cc31984791b3638340cb867b00460a3c6f14ddf816e02c467580a10ebe11f47e08ddf032e008c13391db002246f432391ef1c4e19ec6a1c77b1a853f06008847d012a33ac3fc80c9016e02c4050875f1bbe427c0cb802301ce0a3c81a861388c200448de80510c2601c405187bf115e1f4c6fb867b1b9e358c6bf4df780a236246b18dd88c27118405b80b100a2184c6e48d7900e60d2c05190f122a1377e00891bd0ebe368481a916b1b320a842268d3c9b7307746c48d7f1aeb19ec6bc4d63869604c26abcdb721ae3562685c77b1b3933ae2a782e5002202843b7875f08fe342c23f80111a2643cc172847f0d8e1b74675801101421c543848311103a0d8484f8d9e9a2701dc03a807b1a7a11346cc4d0f85ae0b6c6e44d0b9b36207e03b90bf032e03dc40f80b899d71d7c23f903505ca1b1c36e8e13002210ec8de48258022028406280bd019236bc6a990d71b35207e06a80df0395153e23a854e8c270044050875f1b3237848838196812b07740f08d85213e3672008c82504fa025400880c7017a0324309881f018a1d7c5f2903519d61dec33d88291fe236b2675c75f012a29a404a8011018e02f40648613103e1d7c02c8bb30832389a456c15706c1209600880c70192184c062882523da48ba412c011017a031406491eb0c2642ec050908d012a004406380bd0192184c238881f8ebe37c470e91dd0ef62f9470c867b1c1a11e48534613812a1d7c30984750a9e29a400880c7012a1d7c02c8bb3083237da309c011019202f406380bb014237c46a982e500ea110623f80b881e337b42348df48023004422080950ebe1dac07892150312184c5f286b91c4a3fc41cc8db70a9b0e345d040f1802203c440f82eb0a9a02543af904d086a2f9240fc0f108820254050875f0e2a1c243b5881f1049223e8818360904b223c3af8095104a37541398a68911f0044412916304e602543af8a6890830a5c56c40f1802211840788441012a02843af87150e12344c6e890351c1a11a470d912506960d8459b482580221184879844101e237c4008809501421d7c38a87090ed60a642348df5103f3fc4881839906c2207688f91de8f530e348ef46778ebe1dac6f48e2500f246a47f88dd9073236dc139838d14f5184e00880f10ebe387423590351c1906268808df881e711841a24011802203c4220809500de028402881d901e6476c16880a30f7a23043ed88091082184c33b922705a20764037875f125e06240c387a9001a03ac076819905020a4414b8293226e20747e0877b220620a240ecd6f1ab2371c024881c8f531d7c5f2876b0eda1bdc83f8e1c8cef184c07881d900de014400880f323b60b4405187bf115e1f4c04a80a10ebe37a491386770b7e483233bcde9012a2094906461381e207640378051002203cc16880a30f7a230440487db0c260bac0788441012a01bc050875f125e06240c3800d01d606641408291052e0a4c33b84750d9602e432180d71aad19de6b58d531b82344c02480ab010d184e17591db1bc611d433b40f383b2004403780510c261fe405187bb0f7a22fc46087a50fb603cc04a80f104fa489c3af8be5226e1ea48a28dd88f53076403780950312000c028827300b503ce0ec806f00a2184c3fc80a30f7e22bc3e980f31bb235d46b140f381e2076403780510c261fe40088441012a09cc67587a900f203cc40f80b70c5e223c3af86b517c9223e008827300de014405187bb117e1e944478ff500be382c1fe840307f222b471047a98c2602546f487a9241933ae3b5876d1bc61bdc70e881f0c5e1abc675481f80f2028c3dd88bf10361e446e283430436447c1468291060903ce03c80f30021207606b80868cfb0a34148909a81e70a3c079828a8c27076430982d70cfa01bc02880a30f7a230440487db08fe004422080950ebe24bc0c48187001a06641408291052e0a4c40f86b780a2028c3df88af0ff61eec45f881b04e642846de837f22e519f607881d900de0144220861305ae028c3df88af0ff61eec45f881b08fe004404a8dd104e608848508dbd06861ada309c61303b211fc0088441012a01bc02887150e120b4405187bb117e206c9208dc9245a09cc1fe867d0d9a0c2c912911f103a369a33ec47f0cf9207e6a291211b711ade36086cd223e0c2a33ec6c70152128a309c01101e237446f182db00f20ba4147828b03b203ce10d82910c25004607884411be20254037805103b219f46fc82df01461ef43df88c1115e1f6c40488410fa60a6407991db0022376a079c4711bf207640798dca81e3110404a80a10ebe1c5438480f108c2118c40f8d61206a440c6e783611afe0b761a58b3685331d7c87f40f1890611043b5876d01e21bdc04a875f0532342c07882dd23b6400c0378051012a120c220876b0eda1bdc14c81d901461ef446088090fb61eec45f87a50ebe1ada685c6cf17cd22b627484fb03023622447c06f00a2028c3de88c10fb602540158003000a00b40c286131ab2) (q (ReplayFast.packedGroup 6 0xd3c21d834b1b9d0b7638a870906c200443af8d231a363fe416e40f181e20d143c8815501e20d143c88d0f2206422c8748d571a86440c097875f08d619ec4a08be50aa6088c6d988c10f7a028c05f80cd1aaa386c128c41b04a1355e881875f1b6e09743e6841b222609444f28d13833a35623e6ce250ede1dac2f787cd1c39344633d91149a17056c6fd4ceb88e21e5c3b5876f0bde118468788251baa38946d98e191052015406691e7044520962a992270f9b1d7c3bd92228f2300443af8d2d1a6e19ec5f291031ff10d16172834501be11fc05c910302aa00443af8ff9125d0d162a782e500220d1433ecd1d1b36036c23f8d1301710d1623f9103068a19de0088d330c63056c70043458a9e1dac3b791030bde0b9400883451ff2154c06d8e0d1b5a423c05c43458a9e1dac3b791030bde153c17280110ebe24bc5ef8bd1017213ec06d8d310b8a34ba12bce0d019a36b209bc0111a3e033469740f181e204da128c03b201104de88191ee81e3004469281550a9e378c17280111a4a036c6c88de10ede1d7c3b58da7019a11fc12880b90bde37942a98dba814337ec2a98e00812b22843e640118ebe40d400891bd01e202548ed8fc1213e36e4078809523b63f043af80770142065c07b80e7004a008c09b8825213e400c028805704ae35fc6b48de1005e01c41a280a308c2358490a8e0d0c6238421a2c0510f761efc45f88af0f4a1f4c02e813302620ff427483430689095e078809523b63f043af80770142065c07b80e7004a008c09b8825213e400c028805700e6095c051846108d211ac2318e251c3a18c62df8ff109ea05d212bc011237a476c30980510f761efc45f88af0f4a1f4c12b867b1aca4544017834300ba04cc1fe84e9068b099414cc0b707e5095e3df88af0fa61eec45f87a500a235bc017805d02660ff42748e270c8e0fda04ac0f1026e0044050875f0ff2095c84f90bf053207740e980951ae611f489f4299826e03c43fc8257104a427c1a2863105310d1607887f9026e095c03b909f104a1d7c05081970046039c1a287150e120d8400891bd0cfa09f43c8818908d211ac21e84630cee38723c8d171052201cc3af80770142065c07390bf0332209484f805101461eec3df88bf115e1ec43d287d30f2233ac91880831a8a016c15a916099d701cc0288291002246f4139909d0876447a3c8c0511af6358c6e5467d8ebe01dc050819701ee039c01290bf0332427c83f8df71aad095e00880a11b423f046c98d991b1e01cc23582570873077404a91031ae1095e13980c700f200448de805101461eec3df88bf115e1e943fd84391ae20d2c3c882570d4e086c33e443984e6031c008843901ea44ac6ae443980f20044028843900b636340158033045200a41cf8d968d6f0e340fc46139aea36222a8cded1bb619ec6fc4345816e0a3c30940f188fe43cc23f8137002202843af834500ee427c85f8197033203dc67582e901e2025c0ee81e103a602546bd8d5b1af235cc2df84f5005e435c7f88d831a76386c14b840523a103c609b847f068a01dc84f80a1217e20943af819701ee33ac17480e7086e014407885bf09d215446e48d771b9e01c409987cf0faa22fc45087a50f821adc051455188fe1d7c05080f10b7e13a42dd8137068a01dc84f90bf104a065c07b8ceb05d2039c0128017004610dc3b7876b0eda15443608d0b04e613d41fa84970df617cc33290d7058a09348978a429a1737b48c58d7b00e60fd489e849708c637c22a8c47f0ebe028407885bf09d204dc1a28077213e42fc412819701ee33ac17480e7086e0144317855104e6342c885807104421ffc6de88750f5a1f5c35b8d7f0ffb0d2c09d46b78e2a1c241b08137002246f43af876b08c610f43fe881d1fe20e622a8c137228103c609b847f068a01dc84f80a10ebe065c01280f124663442078c13708fe0d1403b909f014242fc412875f032e03dc67582e901ce009421b80f104e6342c68886b70aa235fa688c6c10e121dac3b6871307ea0fec283841d082e1bea35bc22100e201443178dbd221611a43ff8d8510ea0d2c87c40f1826e37b48c58d7b01e201cc89e86b709d20fea675c0a10ed61db436586c7017233ac32086fa99d71dbc6754d0b8aa235e235bcddb01e208846de4345886e0044050875f1b2636646c780c704e60d142df85031ae207742a84345802202841a28d91044201cc6c980c7012a36748dd86b699d7038406b81ca8c63373c3188d7e904b028406280c7220a344240fc2d705a2376a3fec8251ba235ac8958df0826f33ac050875f1bbe04dc8ed82e3103e44d47e041378ebe40d467587f91bbe00448de80a100a21d7c6858077213e42fc0cb881f0332009407380f705c242342df84e91bee382c33d8dcf1afe35a411084f5069600bc70781370f9e1f5445f88a10f8e1ff4087825f099a18bc70483f50826384a705d09f1bc235e40ee907e9bef1d7c05085bf00a236246b78de91bb207741a5802f044213d46fb8e210f9e1f5445f88a10f8e1ff4087825f099a18bc70583f50826389a846c2e1002202546ab8d4320ff1d7c03b80a1032e039c84f8011237a0144039846b0cf637246bc834b02621f5445087c10146031405e8da721ae351a6abc011012a1d7c03b80a1032e039c84f80511bd238946fb8071242a1f5445087c11aae) (ReplayFast.packedGroup 6 0x20720c3c02b018610dc3b7875f0ed60e6410081870cfb12041a7c5bb0b7e14b42f9418781a201540ec806f09ee08843ce87bd11821f6c40482810522445c33e8199030e060c076834e8f3b1e446f88daf1c32032c901479188c6028c06780cd1b5519f6068911c89ef1dac3b785ef0ebe376c6d38de51bc60e3421fc5530b9230da100c76b00560e643b7875f0e2a1c240e3820109020d162dd85bf0be613dc1b080f084031db4162876f0ebe1dac2f7890d0aa627945ef8ba115b202040fb8d40818710dc0ec806f0022348c6978d251a4e015406784630442028c3de87c1118222843ed8809104e0a0414882970526345c6908075008a030c87280d31a32021c07590fc81870764008876f0ebe1dac68f879d071a12042dd85bf070a17cc1a584f71a3500ae01580ad0166030c6cc91e921160a841478d3d0032004468e844f089a365c7f98d9a818700ac05980ad00221c5438482010ff2030c6968dcf068a0d846bf834b087e37841478d5d1c2510fe6e780551c2a01bc0e687110e12088459f877b0d721aa435a8e1116822cf412f81e70caa1ffc376887504ae46021a2c0c30022342c69640c3840200ac05980ad0ede1c5438887090f9a0d8421f81e7068a0a8414781c7004e030c41480110ebe348c68d8d1f1a2e0d2c0ce89db08762752061c02b016602b41a2828f054209f438a87090f9a0d84100871101850d16015843f03ce1c5438487cd06c208043fc80a70f220d1420d867d10192f4633d91f8901b1c5438483610f221dbc0e38bd1101a19ec8ba89ed1752465469c480d9bb236dc6ac880d1b112f466e48d471af2369c406c34b0f2f06744e543458f22029c38887090ed61db4078803b1ab61bc432a83451a2237646c4834b0f2d10fe38a87090f9a0d84100802b016602b438881ef087e09f4150828f004e20343cc88299aba19547f7480d8e221c24061c0c31aba1954406443fa3de10fc5e847cd840200ac05980ad03ca07b43e687990836444c414801900760a3c12e4829814e01a212ec75f23de0974414877b13ca344c6db425d8aa609746d98d550cf606744f64bd18ebe2cfc59b89138cf609723e6c02b03da079410087f9039a029c05980ad0ed61db43cc87cd051e056c6ae83970de20c8a3e6c06f17a219dc71288291b663864235867b0446033446087bd1282028a33bc5530ef61f32100c02b12260804709413b869603b416d80550ebe088459b825f0b3e04ec3ff4201805602d405986c70d96244c2a780a7015a00443b7875f0e2a1c243b5867706c20804145828f062a006440e8d0f03ce1e5c68a8d2300d2350c6e64d158696361a687c5532411080638a87090cee0d84015854f00de073405380ad0022343c10081e701e2355c6bb8d231ba2369402980ed0076118c06680a30f7a23043ed8d150305355e0f380b3016a1b2c2a780a700221dbc3af876b0f2e0d2c68d8d7d007601a46a1c17119d70fa42f985b4868b079c05380110ede1d7c3b58d251bc6369c6e48d790076118c066818109d216d403485430be503c63cb80f1069637442268d4484031c54384867706c2153c01581ef068a080440e807f0f2d080605a80b30d8e080418a91fc868b03c43cb807f06960d125cbcde3089a351a33bc02b03da153c3b5876f03ca17bc5cb81ed0ced2f463b5876f0bde1d7c6f18da7241648846f24b978aa6050c5e8490d9aaa113470c479d8ed61dbc2f780110ebe3fe46998d2f2442347a3cbc75f0f391e4600887911a490d16893881c80570d14015807905c20a3c00c82a104fa1c543849005172e33ac06d890d01720d846ab8d5d0f2e20363b5876d0de203c46a1880d0696375a406c80d0d6a44b26aec0db0032356e21080689aaf036c1f380689a87387422690ba99d700440618d2c972f038c23880b8921b00ac03c82e1051e008c00c87150e12036c0ad80b906b2052c1f28068901b1d7c5c0843b172d1e660088d3708731dec6994345805611fc17092370d8d03c66c0844d1a75030e0088d2f089a345a015c02b03b210e2015d0e901e20d1484580c30e2a1c241b08d0f0ebe00ac6e78d7f1c2a015411080ed06962cfc3bd86b51c22097c23e85bf0ffe13a409dc8750fae04ea015c7150e120d84687875f0f22036c0158799101a2f94309867b06963762406c79101b600ac3af807f0b7616fc27484f5101a37646bb822300a603b446087d10265203606d876f0ed601541a58d890c2619e46be822322ea23045d487bd0722028c2f98d73083602fc034803b1a751e6638a870906c211f4675843f80fe20a440e877b0722381a03fc553069e0d2c6ea402b8ebe24344888b37167e10f42a986130cf610fc0768dd91c4a11f411085bf09d2060409d87d50fa622844578799101a1f740098281030600ac03f82910332021c6ac47f593960dfc4ee479d966e10ec59f47918022348c68d92191a6d030e1a2908b01e2343c008875f1a4a37846e48d791bd2036c23587f508fa16fc274818101863fc420d8da7017e351c33ec03b00d1030e3af847d0b7e13d42dd80111a4a1dbc3b58de30be6030c6a3803b00ea036c1068088868b0044172854f0cfa153c17287150e1203c41b0876f0ebe1dac23f8345200a16ec2df84f50be61d7c488892f128a0dfc21d879d123d0d1617287150e120d8416e80db01721d7c488892f128a))))) (q (q (q (ReplayFast.packedGroup 6 0x71c09d8797030e1dac0158399086e1d7c0a184730b7616fc2e0838882871dac3b781870ebe1c54384847d068904ee6d38d47071a04d60ce89dc81e7004469b8d251a3e19ec8e940f18e2a1c242a88df917521dec8ba888f1be901fe03f80f08187276c696407f8eda00ac03f807905d20a2c14782290592030c069821b004e10dc38a87090ed61c4c05a81e503ce1b2c36383610c5e04d407986310df605b42838fea81e7079c0f280111a463fe4699914d1a36015488f825901da0d2c10340f18eda00ac03f807905d20a2c14782290592030c0698440818701fc1748079051e08a410d828b052200ac21b81d900de030c6e78ded1b7e36b402a826f071a032c84e902f01e5030e3b5802b0eda01fc03c82e905160a3c114821b00320a4406180a7016a1b2c36380f103da04d409d891b172d04ee0088d231a3e44cc8a68055071a40ba09ac62f0436009c00c843703b200443b5876d1a4e372c6bd918b12360154076825f0df61ffc7f5887509d21f5c09a40f1814e1dac1cc8027003210dc0ec806f0eda07bc09d80f112361bec0a18fea81e30044699846901e104ee0538027003200443b5876d1a4e37d448d85530df620740a48fea81871db403c82e905160a3c11482c9052210dc0ec806f002203cc0618481017203440788d26818710dc0ec806f018603c4068844081e300446918d1f2266453402a838d2139030e008876f0ebe1dac6938dab1bea03442a980b908ea17bc9108df080ff076401587150e12030c05980b50d9618bc03f8dcf1bc203c40f281e706c235fc09d8e1081e3004469680b501661b1c36580a70ed60e646d681f50c62384a03fc0c3016a02cc36386cb014e00ac38a87090ed61db438980f103ca079c1b082fb05ba18c437d816d083641242838203040a20742a9807f1c3e3edc5a142fb80560bec3dc82dd05fe2032078c0c3016a02cc36386cb014e00ac38a87090ed61db41cc818703da0d8407887c3007618c45cbc7cd0df51f0e0088d231a4e347c68d838d0cfb0d2c59746318076246a078c76b00560e6438a8709018602d405986cb0d8e061c0f68361103a18bc21b81d900de1dbc3b682c5038e03c436d8de70c6219f43cbcda521b6351233ec055044219f468a825e8cfb088402a87ff0ff621d445787c310160a1c140843d052e457405146318e2a1c241b08dcb1b56462c3cb8d4a830f1dac0158399030e18c46ea85530cf9246e32f8068818700ac00880c31a5a246c4edc16b1bf5246e0088d2d1bda1dbc3af876b073236b41c681f501a200ec3ce848111ef16ec2df852d0be61f3620d80688f3b1d7c5d0876f0ed638442cf8599173e45ec5d141f59bc237b43b68bd8818700ac06181f50f9a1e743af8ff10aa621060b58e008ff31dac0b583948f9b1d7c7f8802b00220b747fc815704011ee6015843703b201bc3af876d058a1ee43fc829701822b6447b8ae10aa610f46ea80a3044247da3dcc0110ebe3fe44208d1685ff1d7c7f880111a4e1f346fa42fb9bca154c100801102d634920fac0c308ea00ac21b81d900de1d7c3b5839903ea372c6d2838d0196246c5d48ba1087a154c0518dd50f7616ec45f85c1242507d63b5802b0732030c23a843700de1d7c02a86310b7616fc2e084e90712035c687822103ea34ec4ed8d431a4234445cb82fb05fe0a0440588af0ff61ee2688c22100aa076403780a303021ef46888d729a870e345cb4d3b80221d7c689cd1f071a2ea421d8ba083eb00ac06180550c6210dc3b5839908ea1d7c2df85bb0b820e2468780d709d200446938dab13b634846898b9703ea37ac8fd815b1af5348638a8709087a2ea4881836122e9344e0088d27044201540ec806f014606043de8d7b1a232304404828105224472687c75f08ea16fc3b583991bb6369c1c689db172f10ec5d449db8e2a1c2440e814506c10e26274805503b201bc3b7876d058a071c4ed8221172e0e246878d41052e03045708281087a452a687cd0f07121dbc0e3838d0196374c5d489dd052e10f469c8181029e34ea687c0111a3e436c68b4b9789d21d7c6d58d4b017e06744f689e513ba10f41bf8181139605146bd49db83b201bc3af8ddb1a8e369c0ce80c1071a20a60fe8a0113f21fc421e9198901f1f04051463180aa1dac0158399086e07640378187101e19f42a98db3071a032c5d4843d01461f044508827070a18c403f467d8ed60e6438a87090cf9203e38a87091bea1f6e2a9867d840220742a6c15b06c10e263af8ba115b20e3414b8d40830f00443af8d271a3e3fe42a640c38056030c0c3838902d637321c4c1870056372c3b7875f0ed60e646d2838d1742154c33e8dd4830f00ac061843703b201bc3af8055030e1f6c24085bb10520e241108b970522276c140816b101e21d43e18dfd1a17118c89c4b9781b2083488b49db82d637aa1c4c4371bb6378c0678388905312043af85bf09d2165421b876d058a20a44ed8df11aa60a5c570843b15b1276e231844d1a96033c486c181224634ea414c4371bb6351c6f180c10713118c1c447db80aa10dc0ec880d105208843e68e1908c603640378df5019e028c3de88c10fb620241408291222e43940cc8d6d01d6060a414c7cd1bc920363af876d058a2e5c3fc844d1be2386414b855315b11fe66aa87cd8aa61e760b582018e2a1c243b58359072a) (ReplayFast.packedGroup 6 0x52409d80db0ed61db40f786f108fa356c210864704b3006c1fa422381b607641718387062a0e148b283431236081e00c91a283df036c17191db0ede1d7c3b5876d06460c7c1cb807f058e00ec034836902e233ac135413b83b2476c80180110ebe34dc692846b0cf62f944a0822311821ef40518137027600448ed8d250cf6300413f86471a6904ee3768d34812700ac0498e1102860d32049c1d900560b8c8ed90e90292400c3cc80db040e0c6c1918291027609741438259012607bc7128de50cf62f44142834306a2202c90b8d8483df0a1c24182e30aa620741a881ef08e243aa143ce010ef6381a12ec46908d6389212cd1db2006076487482591c4a379433d894122960a1212cc48323b60b8c2a9881d06a207bc8758495104904ee8ed876b0eda04ec378803f044e246c133420783b2476c874876f0ed60e5c03f813b04a2071c12e413b840e19dc6d980cd08c604ea103c6771c3104ee3b5876f0bde400c09d86771c4a379433d821f1282452c14341498056050e23f90f282771d7c6e18da30aa6488203fc369231d00ae015807f1b2a00440b58d1c805701fc6c780551b3201cc01584371b2646c43b583991b16074c1c680cb0276050c8458da100f211ac05187bb117e206c1038149213a489414886a7051a086c6e242079b42364c3b5876d0dee366c100c6cf175506060f691028287363c8d88143087a1ea20a1c0730286032c0e9805501461f0445088270f7622fc40d838d244a0c2414881811b2201e47f041819b3e004468e8297070a2eac69e825501a218c45d3414389021b3436086411b3d04ee015807f1b1e10dc6c98d8b0196366403981d300aa36748dd80a30f7622fc40d87eb071a004468e8143029248943668181211601e409d8d9e8303015423a86c70d820ba431792068293004468e80dd04de363487b8d9e828736746c580cb1706366a09dc0dd0eda10ac87b8069003200ec164828c81e30ba436540c3807e01a203fc01101e2030c03f802b0ed61db43af80f103023fc437b87150e12050c09d8149040e0d641008259087645d212ccbab0d9e37f2103c0f1002244ec015807f01e21d7c0c08ff10ed61db437b813b029205ac3af8ff100221c543848d2f0d9e055c1b08d1b06962d020a4c1491bd504ee09d8e0682871dac3af8ff1086e07640378387072a04ec2358143029205ac03c80111a46439c697805501461b3c87687bb052222fc146881b0452453418541438ed60e5409d876d0ebe3fc437b81430ebe3fc40b5818980223494697867b22ed050e17681e70022349c2a880d9128a050a0c0c0f1030200440614181830203c401580110312210469941898e2a1c242a98201115a20720c3c011087106063b5802b072a03c403f816b0f310526008816b1a4d04ee00890aa81e301fc01587150e121dac1cc80f10276373c6f68dad071a0d3470881ed06c219f46bf413b81e202cc056876b00560e6403f87150e12061c2ca81ed06c20524145813b056a06046d28dab1ae6368c1a5826f14b1060614887150e120d8440e843703b201bc0c0838d01962ea421e818904b235dc029820684b32ea402a82078d520c220c4cdd91b8e0154137909c83031c543848361103a15546e58d0d23162cbc1c58fe522e9052638a870906c21dac1cc8437029206046d2921b1b4d060640e81d900de0e340658ba9087a184c02980a30f82228441381810cf619f46e4418183b237641a58384829315448fc41358ebe2e844898ba881e719ec71240f18ed600ac1cc807f086e076403780110ebe03c46968dcf1bda38546d68055071a032c079834d1c2204d403e81490b7606243f888a10f824564051414988c2081a09acded1b5a032c037876f0ebe353c0e3813b033a02dc50085bb0d72170486140f39bda36b41c680111a5a38543b583990eda0bb40fa807501a22ea43ce80b90d5211cc37b8baa81e31dac015839900fe10dc0ec806f00221dbc3af80f1029203cc09a81811b4a347c6db803b01a223dc02a86bb00f202dc239828b1b5e0a4415a80cf0d9e368c137909a830310dc0ec806f0ebe0e3406581811bb2450c23e85bb03121fc445087c10146014c8818d768303032c1c681d900de1d7c02a818108d6028c3dd88bf0fd6081c0c485ba840f015403c80b708e60a2c14882b5104642741378dc083030154065838d03b201bc3af81810b7616fc27481890fde22bc3e98d0901da1ff20c4c5c103fd060602a8079016e18cc1458291056a42541378dc6826b165421b876f0ebe071c09d80b70b7616fc2e084e9026a36946db86bb1a8203040c091031ae504d60ec806f071a032c0c48d45033a238409a418983b201bc02a8135033a3564235890c826b1d7c41440f3805601fc079879901a200ec3e687110e1206246ad865481e71dac1cc876f038e1e640798db70ef636ca079c38d01e604d46aa41898ed60e643b7876d0dee17bc0c48db71b6636bc2a9923c83131dac3b686f7071a06240798c530d9e38620c4c75f1c3a10fc71241498ed60e6421b80110ede1d7c6938dcb1b5606240798df5029200ec068847d11ed05263af8d4b017e04ec05b85bf09d206048818d7a827701e43b690d1051503ce38a87090fb503c63b5802b073201fc17680f1030e03cc09d807501a2050e23e80b8827700ac03f876b073203c43b7876d058a)) (q (ReplayFast.packedGroup 6 0x1d7c0a1819503324312079cdf301e637d20a1c0530046039c1328343030e04c2050c02b00fe1dac1cc91db103e062409a81dd00a6052403b876f0ebe42fc0cb81cb01ce03440348143014206040c9c187026506066d884e909d6124c6d9414388c202e4175841b0301028601590bf033201fc3b5839923b6207c0c4813503ba014c03980a101960e3486240a1805605243b790bf03960344034805300fe476c40f817f1ace050c2a89183068602840c3c7d51142106c3e08186826b01cc03f91db103e1dac1cc802b213e35cc6bd838d032604d40a186788327476c4b381430c250626039909f0022349c8998d1b1a3e014c0ee838d03123464074819303d634cc23480a30f761efc45f88af0fd61f4c0ff813102660d0c2cb881c8327004484f8d1b00a601cc3af90bf033207e43f787f1115e22843e987c10266028c274846108d216fc699418980223494693876d22da345c162829715a1024e015909f01261c5438483610ed601fc1cc80110ede1c4c0c48d2d1b9e37b48ad8dad1afe05240b2834b01960e346b480a102e21f3c2708e0f117e2d143f584cd03fe38242e58ff31c190626015807f213e1c5438483610ed60e6440e817f0876460a0c3c0730f22028c6f880cb1b5d04d684f8d731af6074c065838d01461eec45f87eb03fe07e46c185c7033236140f590be814303a4098407f80fe0b8c015909f00ee1d7c38a87090142078c0cb80232346099c1ad83910c8e472a050c07f23b600ac84f817f0e2a1c243b5876d01420e5c1ad81932306463c8d182c7026a00648b680d5030d028603f802b213e05fc384871306ca460c8d18023004e420c0f5813502e2141c7f5802b00fe0d948d18023210607ac384909f0e2605fc8c181350032029c0b88507039a01dc3af81950ede1dac2f780a11b5a35fc7078e1101e7171c2758bd2814301a41fe819905c6476c84f81432006184c02980a106460e1c079818100e60624862413580fe476c0088d2d1a4a04d433d8d3681e7369c33d8db681431b3407980a11b4e19ec6da40a1830201cc0c480a081e703cc6f2418984ba033482640a181461eec45f87eb109607ec8d285c71c2d01fe015807f213e1c54384836103c642fc0da817f23061c54050833a8277004469440a1872205ac40e8011087634b203fc02b213e1c54384836101421dac03f83970275052601e81f4827705fc09d918280ff01fc38a81650292062419f41f580ee1dbc3af919a831301fc01f841b2011052603f81650e2a0cfc3b5807f02ca036c3b6803f06de05246ad86f082931dbc191832501660aec0e590be81430b94015909f0e2a1c241b0807f02fe460c03b876f0ebe0284150828f004606540e5919502ca04ea050c2e50056427c38a870906c201fc06d876b0eda02840a4839706360b1c8b6803b030f05dc20f8068829301fc38a8165067d0286015909f0e2a1c241b0817f23061dac0508397027737ec09bc43b1039028603f803f0a9e0b9406d817f230601dc3b7875f0e2605940b8836f09c20c6c40e91b303960654123802507ba10ec7068d4f08a63822049c05300aa35da03fc17f2306427c03b80111a4634b468f8d1b05b6074c1a5807f1a6e19ec69282e1051e008c84181eb087101fe039805500220b942a78d2f026e118c05187bf115e1fec03f825f043608841478d2480ff0b94008862f0d861b7469a402b8056476c03f8143211501fe049813b00fe00ac38a87090292061c0b5815506b602840fa8e0681430bac38a870906b62074135864322d202820c3c07f029204ec3fc4149827601fc01591db028600446938d2d0ebe1dac3b68d37030e3fc437b8188827701fc01587150e120524049825102aa05ac1ad8e07027607d65e88dfa827700ac03f814923b6024c12881f50eda04ec163803b01be01d410580888277037c17187150e120c7c18d82230722006409d91a284a30b8c0088d2d1a6e061c33d81e7128a40120fac16b03e9088e1c880df05c61c54384815506b6080c8d1826b003e246c35e92108403079405c41f58e2a1c248c7813b82aa0d6a09ac0111a6a0b8c32191f2812700ac03f801123b634940b58ddc80ff1dac03f83990056476c008876d012634b46f68dad03ea0e3401d80d11752050c70a86a90d6a2eac5d3891b0de5024e3b5807f0732024c09a80dd02761f320f7c22704990606231846b1c3904d6015807f0ed60e6404991db0292060409d81350ede1d7c38a87090eda080403481ef08fa10842f985b50b7616dc1f480ad0166099c135822706b60b0c0b2808b038a34e4713867b13d908063b7875f0ed6029c055834e83df1d7c2a185310b6906063b5876d0dee376c6f48da71bc60e34100413589ee19dc6fa8db3071a04d209dc75f007a00ec8888d3913ca10ec4f6409380221d7c6898d2680ff00ac008813b1a5a024c03f86ed1c25024e049813b0302004469680db0056052470a91db1bc2076480182e321d21dac3b681ef1c1a095c378846701460944111418180a606046bf422381b60b8c3de87c11182228440488270502088c9074251a3b637840088d2d0436087c1338dbf007e246a03fc0db05c6476c3b5876d06460c7c1cb807f04a20b1a12ed0ad1b6d04ee01591db21d2024c0a4813b05c6097423980db083601a400a801b200a3fac2d784a084bb00ac8ed90e90126) (q (ReplayFast.packedGroup 6 0x183c38284ce9a6316041e0845c8abf167c2af46838d161a0a697c4b709c934b6123833e9a5719943124d2986de0d02693c74506b534961e68d23896a138a690c3cd09cd347e3c284970be534761c286130d090e8e38b86270c4a01341d183d69a3712d42704d1986520cf268bc745028a0d6a68ac8b50e951a0e35486829a271e143bb4d118f1208441cb4d0f8ad2210a686c3cd207523de2cc855a90f723dc43d4d0b8cee342645d874899d721542684c5391661d225ecc7870eed2f46246845b8d2a116a5cbc6050c0600a2489c57f12252e0e25b8284862f0c3c18b48cf8aea233a588c12b067d276e8cf8748938f15bc43549678a760bfa4a0c22905112386039807111c1246e45a8898922701bc036837903ee06c2434d1cd11ee21a2486c1f1072d23de45a874891c317e434248d38f121dda467c4af0ab92336039846b0f21232e03a80d3017123261cf841107e520e60fc88390105231e0238088918b069c04148c38b1e072a460c1e901fa063a2f8c5430bd717c43b985ea917f020c41c81fa916f040c0c748afa02640cc10c48ad81b601048034193871a074c0c9413183ba0d2c09848ab897a161c2d48284915303dc0f181b5031d2286126832b067520d61cf8503106910b601f842d00d11926324864d0e39226e2a585be912b01d40e448938b221dda448c3ab07521c72447c07105ae4332446d0bd026120260218808910f0e941eb488588e20fd2420c0d5108121fe194833890fb0c7c3c3839690ef038c90f487588260fd2439c4650f2121b6021808a90c7438c864486185ca0c6a42ec2e50dba0c7a377c03b01111b9e37786e70eed216618d884f816e1282420c045108121260218088908f07640c1484586461a8416348418576022a41fc0f5029520e689487ec906f0e941ed483588fa0fca408c811021920ae06e900e905300b402d482788e20fca412c5cb03f5208e199871c903f04cc85e825e903b11c425046e98dd21b8c3bb42bf857e1dda40dc39f07ad206601383d8902b171c27581fb237204ca408d0e30f8d20363c890c89017133408745b988fe16e2404c1bd01a60222401c47107f51ffe24b86fa8ffb0e7c20983da8ff7011404547f9a042185a3fbc0d301151fc63e3810c8fd3429404147e781ae022a1d2c3a507461c723edc045057e022a0edc1db0f211f660cc80888faf1dfc3ae47d588721aec2e647d38842030a1afc0e109410d5e1ab870f06bd1e3e0ed878e831301440c447cfa03e141a3e5c3a720511f0e09190008f8311948d247bf81d647823dec06d23a11eee0e891a680bf014402f405b80a2016a02ec05100b9018602880608c2b1c8430a46178e42185a0c1c06f03050a0e0388282830b01bc0c2408380da020a12dc05504b5097e02a825e8267014c099413980a604e2098c0530261135639184d489a71c8c26944d18e4613423a5c71f0e951d3e38f874e899f1c8c26747b99f8a271a30cc7210c31183e390860e8c231c8430847b3916e22423d4c8b710051e7645b8884886f231c21b4799918e21123cbc8c71021004e45780128f2b22bc3e54791917e42621a6c8bf06991e3641b88348ed320dc40c4707906e1fa235dc87f10f919f643f886c8cf321fc42e467790fe2162319c87f109118c643f87e68c2722a444d45b79152224a2b7c8a9108d15b6454883e8ad722a4443434f91a60d3a2b4c8d31129159e469888c8aab20ac43b45519056218a2a7c82b109d13de450887289272284430444591421fc2220c8c1107110fe46087f6887b233c3b44439919a1da221bc8c50ed10e264618768870b232c3b4435191921da21a7c8ab0e0d004e3ca8012869b1e340094193818a01440c9434581da014c86c430b8e7a41ea184c07920810bfe3bf9042811f01d4047408b80ea022a17dc07b08890a3e03c828e851301e4144428b80f20a2a146c07905190b763af856885431d7c2b542878ebe15b2142c75f0acd022603a8088810f01d4043408d80ea0232140c0771f95064603b8190831f01dc0c7419580ee065213fc75f0add097639d904884af0e9c80e4251807e402211ec0dd21ed00460088d3684470044698421b802234ba0fac0111a5507360088d18832f1fbc0fc4193a3aa016a0c4c5cb080a44320c3c8a91029060639e875482930b44065838d0609050e40588af0fa6076402a834b239d04de2ee9014826b0a7c11e40f38b7616f425e856c81471dcc1ca40938b362c4203fc8bf0fb100ae0498dfb005601fc049817f0e2a1c2484f835b23061dac1ca8136814301b4060829f006e020a049c07f00560044049816b1a5a01cc0f190bf036a066486b909f00221d7c6938d1b229e345c68c82d100a6077401a80a101061ecc46087bd1a16028c69784691fe234ca050c01105220a5c8b88d2481271dac03f83990056427c008876f0e121c4c0498d2d1bda36b46bf816501960e340b88e0f014207ac70885ed0a0e13ac2e38c2a8143383c84f8d7f1ad203a40088d2d00a605246d6915b0ede42fc0cc81cb03f203443f78069115e1f4c09984e909d6124c708409380fe024c8ed881f0ed60e640158189029205940b8813500a6077405080b3014e07ac034818101e6357c6d88db301d213ac0c940f38e12427c38985070ed61dbc2f681dd23b6062407980cb071a050a0c0c4692471050e029807300ee) (ReplayFast.packedGroup 6 0x401614f8e7aa00708ec30c500189161b427fcc52f1bb9375e1b787831bad3fce39d87569fe3166c2cf898a9fd702bc00f82649fc302c4056807b00ee1c342de827e9f97366c2e74fc58a5637727e0c72b0a1e276a7ddc8b30e953e2610b839a9e2b1e241b7866a9def1c141a0810909a53aee33b84ce9d5f1a7c3bb4ea788763eea737c1f102ed396e21b88b30e9d389e7578ea7033a396a712c68f121137de03a80790d4637da710c53509bd387e03a8079062a381a70ec07500ee164409581c8842301d403b82109c371cb43a54e198d22251270bc58d0a42346a6f6c0b1015a01ec03b8ded0b7a0a8270ac71f2341384e2fc86108423163c10881c69c2310ec2ab4e0f895e1342705c07b00ee16247054e0d8416070a705c4b7050d38261c287a10da1381e35082c4914f229c1c24e01870a15ac3074dfb858a37e605780a5064537de12382c69beb1c6419f41518ee605426f9c251073537c6110834c8ab316642ac4ded80f601dc6f4c4bd050d375e10583969bab01d403b858f041a071a3d1c7a309a103ce07988df023e007405680f311be37540a5905b124e01d403b81c302ae083449a807500ee07243b9858b125e375c19d4ddd8e7a1d626ebc07b0e1e1d644a689450a3210ec7c44dd580ea01dc0a98159038503ce6ee8dd701e637540ac83969bab37746eb8dd501e702c405780ad00f601dc3b587730f0e1e244a480f30d8e24d4150892f128a16643548f9c9bcf02bc052831e9bcb1e841c24ceb99d60d4269ecd3d099d376638f89da9bab2444056801d029637746eb8ddf129a1cb403a8077072e085c0a689351baa15fc6ec8de39bc6396c0d18e649bc706bc0d28ea69bbf1cf429987830eb13776488836f06fe247a6edc1a11cdd376638f851d0a32248c4938d23079a24ec34c91a09baf247c1bf89109bab3aec77b81a11d19374e173822f04cd37466e7822723461d0c194833b029a0d6a6e7c2e31b85372e023808a9b932a6c1dd8a849b8f08d411b871c9b8b01c416691809b87089c1334875873e21d26e0c0df07220c6a6dfc07308d21e426dec123068136ee06a82b1011536e606f81e7017136de7c084011f1d36d623f83f89b6711c42514db18d2635fa6d7c5f91fb936b630c8dab9fb61d2a30bc5f90c2d369e48d86809b4b1b4c6d1c7a1117136868c385588aa3147c2a887ae9b3f0a5c04191b7239136760eb80ed0305366e35d84389b3303242318d92901700e44054d978b1607223e4c403099a01743e4810e9b2b040c8404d9380a647fa6c8c04d0051363e3038d8d8e861c726c5c0ab01521b1a10fc2cd043e0a4c1414d89816e02ac133801900d1361e27d8d8583d203f40a54d8389ea35f623e83f89aaf11dc6ab46b985c60c7a192c5210a520f5a18ec32501520c722d0c5a10d721df20d5c70f03564182428c7671af6166c4288d7991a21df26b9c3751af11d862a29032868f166c4868760835706ac39f87250e1e0dcc6b98339068e1fd411c876506f20dec5978ad1048e29845d282550bee35fc44085670c7135be4f0837917391d863b3850b20cd0d1e38783730672049c0d581090e7a1d9c39287831ade0dec1a387611afa2b5c285859b1b0335ec429839710f207c42e74d7d8e4a1cf40d58373024e1c3c19c87831ade0dec1a3876104721cfc39d823f048e09a41ca82ef062a1e0c0848765072e058c6be8d7f16762f542858f4d04aa29b26bfc5f70c2135f63b387651112220c33b88a31af62f6c35786d29af712b428584d08ec308e43b28bc115aa091c2cd8bc70bee184444088d10efa1abc1ca831517990d1e3c18373024e0d1c3358bc4868f1c9439f81ab06e61c3c19c87831ade0dec6bd87610e761cf41a38bd31af3085c6bc47618cd62ce21a3c4ad047e09a4123823906e635e410b814d14d62fac12a8761068e3b1a6bdc7830cd62b6a6bcc783072d35de3578f529adf1e0c1b98d6f072d35d631b8567110135be093870f1ae6042439e876703e2085c4f189e113ce12b4285859b20ba13423b0c7650ec235562fb90ae91b71aec46d41ab8e7606ac0938bc883571c3c83081ab0e7a2f5c256873f167a1d9c08484d110ae214c2b788791ade0dfc5d387831aaa1d9c0f882170b9e2fb26b7c73d17ae1c343b387650b2a167c2cd8be317da161c16e82850f0222a421885ed0bde15042418bb9077211620d5c1ab17fe1c3c6b789eb1ae70dcc8be4d6f83562ffc1bc8ba70f060dc46b78bed0cd7085c1cb41ab8e1e1d1c6b98bc90a1e14645eb8bed0e8a35d44f5837906f62e9c56f836f042e1e2419c839b048e0c548d7866b1d2206ac78a4d75967a047c19d836f06fe2e9a6b9c5090e1a35cc82c89ea9ae71c3c6b94d6f8e1e35bc5ff85190a262f245eb905b13d635ce1bc9057174d35be284873d17ae142c5e481271add35c62c687769adf1c3c386833b09c20dc42c88ba706f227aa6b6c58d09bd35ae39f86630efe1d5a6b4c4bd05b9359e07b818e9acb1c3c8304d6383e235863c18d549abf137c38b86249abb12dc26f4d5988de035c2524d57874e0fd26aac371072d354e39185810709353e3ce889887bf1dfc3bb43d587aa006c1ef4d4b870a1e8436a4d45808e350e1d083d69a831c643154d3d8cee10e269dc7810eed34e639e904e9a6f12242e64d358b1212dc27048e18d1a2382699c8531106)))) (q (q (ReplayFast.packedGroup 6 0x144464b516b85d21bca8b4c2e7051d459628b85190a1631c28b1c1e30431458635a8beca2bb1a342fc8d1c93b7144c4ed400585a2001245fc0bf117d20560ea8814911f0764447418981920622896c039225944460649110a2b711ec17d50d78196435a861c72f2185367e0368d9ea2b303140fd48518e6221421c8c0df0721185e346861689e31cac2784ff18d1a3fc2462c0351189157e258855e91ef15cc47b47ff8f0a1ffa8aac2d723911f0606687c08f7b00b43de4e218b1a3882853c1eb214d45460f590e89c1b0dd470646b981b61ae26bdc57b1af534e62998d389ab7036c6ad500d8f02403287dc06f0ebe01cc87d514f8ebe06540129093016a1124015456183d615827e2c7811f89453608f8fe0a28b0ae48a2808b0032006c14480b705f5452e382855ca28b02a405582892287009c17d514189020ba405c513f88fa13d4464513b891a17324b9c5410a6e25cc1e0896ca273148c26f513384761a6c6bf512f85c609aa896c4cd02210e461c88218a257089c13451278daa368c3a751258e360d7241fc83f02f9448e06b808c8df3088437c4e699f1a3e7c33d8f608c2f0f0430b4d018d2a1a3c34c8d0089e3143c25684f09bb739a46ed8edca2431634270511f81c6037c2f5511d8e8a1d0c1fb51178d5e1aa4642511581b60c8a889c92b0da515860828560a22310142e58490a10b00ec21590848ddf0344377510d84520932885c4b705b9441e38e83a5220b18240144d798e4e35e2881c39f104d44063c386f6a1ff19048244309845e0c22853c479214d43f63bf90f986e61d5a87bc31b0d420c8a879c58f1c9f1e1472746c3805e031c02d46c18d8202dc3614d758bee36c43578d74a1e30b8c13350ef8d32183a876c6991fb9435e0d390d6a1d715d425784ce9b37366c2e850e98ac60642873c1d10196364a872c787073137168e491f51b8920e605f88389cd3069c0cd8e68a1b722d48c64f8b871e174435d88329ebf3e747c5867b1ebd17962f285df0eed43660848178a1af0a7c0414d0989da19e468450d18e8a0d82866c6010c4943260b781caa1871abc31a50bf8e561d2285ecda32319393e35087769c5b393c2278e2c9c1f15d47074d798e9235e445850bb9166214c26a50af8bf21a343084e3f8c02189a71cce3f1c7142b633986710c0218aa855c7270ef9429e2b185baa14b1a7c31250038d36400a838c4ad20e142863518776a13f12b4267509b86020e3a84cc29d0e1e1e0c1cb816320c138fe1378e3ea12b162c3bb508f848e0c6a846c27304e23ca2845c6a3048e41fe6a08338a0f71a8c31650678b16072a82ec01b0042009c7e184e2a09b40941fa504988fe0fd2821c0ab01521b2a820c3a10891367e16980c1221d15862b090808fc308c41324005852e00140c18003001a367a002c7e10fbe47d43db91c9000a020a6cfc2cd1b3d40ee1d7871ca05f158c81a46f985aa097a37ac6f50ee21be2814c1b91acd407e38e901d88f60ebc17d486b8c2621aa80dc7450e393d1634c8f449007200c217501589720f627f8c3bd1fd717e430745ef8b1e17ba7f0c36520dd3d161dd860e912f225c33f486d8eea071c43681c49e83180480a4e5f8c6622226a1c6270c4a01346a14e19870a15bc22f4de3865a047419f45578ae616642ab4ddf87920f440144dad8d360ddc11d82f7055935ce29c8d349293011c0474945872a0bbc369493f8a8e19b249dc6b50c6d24ae3ce88a4924f09547a847798e760a763c187568423007c70f8949042224441b7829d0212049c4938df712761a4c3bc894d0f0635cc6ef8935125635ec42b856b0f42251411c86191b620ef449f89230e7619843ab494580ea01e416082ef11bf123436a47799bee24ec493807b00ea008400a807900ee1de411c82c706721dd438d828707ba251449783c108763df214ec01f1c3e2524108891106de01d403b833b06820a743878239048e237c49d86931b5a38344a6872d1bc63852706c7830a7e1d626d6c01f1c3e252449d8693053a237c108891106de02c40528075004200544938779129a1e0c6b98759126a151c49183db094e123c1de8ebd1d0e06bc81147798d261cb41e08dac8d8b0ec4271429d80ea01dc706401f8d8a253400f836f12221cb43a582110e3e23ec70c88b3086e252447d80af014a01d403c88ed063e0be4740829d1eb108467a289350422237c2bc85831e81007e1b786c5129a1c7c48888fb1c321de400f89351c363d14459843700ea01e47b0829d1d21007e48880af003e09941b788fb01e601d410888df0102397c1a58e769e8b15ec2b98f41924e382c4974f398e3e14742bf89da9d8b3d8474882971edd1de61b788fb122203cc0578015003e09944768f3904aa24fc32b893b049a08ec3bc8ec49e7323ec03d8075002a01e400f8f3b1cee3d2414b829b1e7e3c7c376824d0c423d2c795c44b1e8d1b1647d891106de005400f87831fd635cc7f087571e5624fc7f88f2b127e23ec05880af014a01ec03c894911da0c7c17c82551e823ce44a286c50cf63d127f8c66312760934476823b04aa3c7a795c93511f602c405780a5002a007c330865d0cb223b44918949063e129c49d824d05f208ec2478f2a9fc302c4057873d0e763f8480d892b127e3fc44a286cb0d6a3e7280ac65b0c49403e3c38394a013189c803c7190671) (q (ReplayFast.packedGroup 6 0x1fec0e552e5890607c42f952e3a5c6146c2878c6ca5c7318428a8c96a5c3301c28a8c189f4f36140ba4f358bf23d12799c43b1f4d3c967928f330cf63cd296fc39f07ed4b762fc867ea5b71d0c32a44af895e12b461452d98d5236943a752d78a86347a96ac20d0be546c644191b0a5734ae415652d38e621ccc5bd50798e761e042a090789b431cc42cf84b11b421df2968c0ab0b7d4b3e2bb85811949326e25784b11935329e2c08ca693b71c7c4ed52cd80fa072a882c7410e3a181e3039104a47f48fc01452cb804e0932883c741220d48562fc868d2429384e2898519160521a63468e128fe3144c434434d869a1fc2961c4bf0c0e48b27edc4bf1b1d1e8e3d1874e9b8b0b346e2419384e6064a30bc7210c2d384e3a48fdb1c25271e44188531c264b0c2684459938e116227bc80f09ee169a964c3670cc24042963c37f16f90bfe2a382fea58b1e746d851ff8efe1cfc1b391fea58704248d552c1809207ba95fc3010da54af6297875a81271664049525b8b32496a95dc2ab25731da444552b78bf61cdc353863784aa18da95ac027098d185e30b835096431a3c59052b395da08ec53d52b191220fea957cd1d0c314ab68ce8506a557094431352a9815616f2953c11f067d21a63958868a54b02d425052a3897e3f9a252c0b509494a861808ae6a53f042419f529d85fa0be453d529b86de45f294cc2f90da54a5e25f871ca24f123417c9126a52b1aa492b529386ce41ba948c129251f092c19f505f8772122428b905f21d50dd62a3837520254a362cd91a89a731e0c28585171a7231ba945c48d09123052526c3011499294e1808a52a513377c312528786da1d6a942c3d10c514a0e35487330ef919d621b8674a50311e417d527f877240e283ad2551b4641d293ec8b90b6e18da695c69f1a5549ee3008628a4f31a7c8ee52778d3e18b264ec581193915be257843b0a2e0ee424484cf08b215bc42b521987724862565c69d0d1e2b2a93ac3b921d52c2e34e868f16151fde0e287f7039143460a290d0a4e712bc7ea52718d521b42937c019004e0f5a936c3b9181532762be8577193936363008d8c8aaf10ec2ab4b178d1e2c5a2acc4af0ab12c76347869d1639369e6d3874aa3332e4428b8b5e9fef05347fb5165983a14746034c9196ca146c5ac4c5b9922459462d926c999315ec8cc4c91992249bc6644c91992232bc28a8c5ca4df143c28d8c68999331fc2868cc8a4db326c2888c64a4d711e493246818bf61a9c34052698d5235e244ac077112936660398d98841308240e580d102e9499e396872b168d42ce05b80ab063d0b861708288821f043c85981faa4cb0e8417d52638d5242aa594c68f1651498624684891915497e347869d16552b36348868b159949762c881210a7a139a58bc69d162d496e2cd8c28a4b31a7c1ef52579b4a463292ac6af0da1494e32a925188fe0fca927c59b0a2635e2926c57716f9492e2a39010a49320b41c743af875e1892594c6950d3a2ca2923c3a108854916289851d18d9490e2bb857d19c149065c3837f188148fe3a186090e3948f62be8577186d48e62bb8cdaa46f15cc4d7523393f215cc4fd52319fb61d2244cc89923ed48be34f86010cae1892916c7410e3948463469210947316142be8a38a45714f427052298afa16144fd52278b0a26c2912c589096e013402484e4a3f31a7c8fc51018d424402911c6f121ef43dc37a4dab8d1a36ac7f552218d3610da75dc3bd1fe2222675d8888a43f12bc661c4ad198547568ea9134905f1e74417521b8d6a1cbc3be5219895e34f290bc3c11a65485611d8fdca4271dfc334875ca4231a44578520f88f61bc2906c4970be1482e2a3875ca413166c3be52078bee1ca47ee51e3a3c61bea8f8d1f10df5481633c873109db12b42cd84ec830314cc0c04d3d8e4634f2901c745028a141a8ffc65d0ead47f6394874aa3f70114047503b875a40ea8fcc77f0cc61bc28eac0b7015647528fbc5fb0d6a19fa8fac0e3063547ce24b86f08c2f1e7430b4b218d321a7459051d5863647528f7c62b0c4e19941eb51ed8b0216142be8a12a3d7011404451e98b0a28728f3c58513e9478617782c2a3bf035c04451dd8c02195c31351d588de11ec37b51d388de0bea7e5c59b1f9547461d391cf88ee0bea810d0210c21236e46d85cc90f721ec2e751cd8a3a145466249db8e56276a8e5c2e1051d11260118025051e02dc22451b9816602d48dc51c981ba01a20e3c17f038d46f62fd8729246a3eea8a5c4d31a3b19dc444486b9a3a1bf437f868510d6157268ec3891a3a21948a551bb875e0e843124237846e08a431351b9851e009c22451b7a352436e86d88d6a36707a407e81909a2b038425348998e4e345444c50cd8cb243328d8c8a30da146a639786af0ef9469e6d886d304de18da825c0e306453c367b48f0d0b923db2643c6a90d6a321a67bc6a90d6a33da62dc5130a3a316a2abc4af0aae1c9c82551a589821c726dbcdb71c8546863468c42a097412c3a5519b9a1613528ccc51909a920fe41f817aa32b2fc46d88bec9b5f1a346d746878bf61ad43435191877a40e28c5d1171915461e28b850b18d9460e124862aa2030c548804d9b83ee366a8c0c5f922e545ee3938e14a2ef145c28c8c8ca2eb0c046a551738e4e3f7248dc91b0d054576390915ca2db) (ReplayFast.packedGroup 6 0x2e82986d14d26254bce98e869f23ba4bcc2c8858f25fb309c988837f229a3242979c58b0b1e16449768b87a29a2e1a976d14d25d94bc65d18599178649b466452ed8b1e16442c592fb261a42345ce926d0b322e8a952c0a725494a0639290430de53386026862481fb162c98e80930f2603f48be811f065a4bca07ed31d0f264d1c2c585910b1e15c404983370386420481b922f229a1e4c840825104720bbc07e479381661e4a07ec0fd02ea142497e84d725e233842cc8be889af4bb494084d7238e09545d3534781264c749a4831b014e4d1a9a4c09301664d1e08f858b0386365419f485981c6216299bd04310c14ca6055831aa64308a4146531d84164c6a968c6570dba1bb49688f32a6371e1c8bc5301874200a2968c74f11761aec2e78fad8b323eb2951c36f261545868b08bb50a362f128b0c519268d3cce5ef91611e662fba7d6cbe517662f8c24486b51f5947be00c802723dd490e54c82551951486607481329a8b0c54164409381261e1c6a2869f0b2204ac3bb87130e2a1394948833f0c42091c04587e701aa1bea6a2c0931a8a082c12380450f0e022c06a83989a8b024c6a281c11a51351634f87870eee1c443158d4500550a0e33d82829f67009c011875f210202d40e6d1b50055024e03a869f012607342c8812b1ed7139438b84b909763f9c3154ce1963e0ddc6704c91992214747d948999132406a670cc9d18fe32bc670869d24312e1e9768c9d24820dfc5c88599170d360e1bb934891334d14951421b89120ee422f41f59c863dac1398f4c839b024c91791570d3e490c44c87851a261c4438a862b25221f9c0e683370275073610d81f5039a360c11183ff099a2eba6c1c20d1b0617ba778c0a725a13b76778838d1db94b9e23e83f491334b9c02288992486024c917808b01560fd2973c0930d3e18ac565c719254d22669218093245e180c97384c30ebe2b2c62d8c2720364c4444c931aa0370ca480d4acb89862b2c8a68bad25f616549778431263a463445990a915a22e9c5d485fb0d2219fa565c4c3229a4c041c588998b2a4bbc218837f15962cfc44c8b3ca5cf490c34f8093245e4b9a978d31b1fa31dec7e84f779e3a0e347bb52e7803600943f3808b014e034c06a904321021bdc3b9811f03894a065a4859916953f46393918d1fa24c4a921d2430e32091c953525b910a412437a4cc38b16330a921c69f01264b9a8ecc13f02e9330e262818d19864a041434cc38b164bbc16e82fb031a409264dcc9b198632927d9cb5516b214645af47258df64cdc37944d794fa166453d40938d3e4ca48ee865701261e14123933b23b1024e994869f23ba011c03a932101260a4499d93290c02195c34f91dd008e01d4284934f0b220f2c26d84d71b96029c05580d50dea1bec352876b24ca1fdc0bf8fb300524cfc0c6871d1b1a1c943a0925b24864bc292dc74911622344989925a81274ca434f91dd008e01d40499321a6420f2c121811aa67b3f9c99f934c81274ca430086570d3e477402380750a124d3c2c883cb09b6135c9a9933b1b96029c05580d50dea1bec352876b24ca1fdc7d98029267e063438e8d8d0e4a1d0499e8749116223446bc931301262bba7d9c023045642048838fb326954d4e9a99328a6ab1d0c197871ca6a71a7c12391dca6a34c045d6534fa65215243a086011a8a011c03a802b073e13cc99f871ca3b31bec8f191d8a69b046419d531f8b2a4bbc8465307873e4cfa981d33114b14bee98d931ea11b4bec9834e33a60638cc8468f1ea69712dc977534985ee0a92988cbcf26222fca9a3c51d175d0d761ae81010e394d163a291a4a687189c38c86030c0a0cfc9a0c11900514cfe195832d00514cf69808af8a66b1c7c72d432f865e4cd236cc6d900561dda99dc0470fcd4ce60f6817aa37b1c7c8de5319897a4bba981d31926053ece2da84b703153ec67d9877b1f614cde23a84a0a66b0cc4014533388e61282998c37f14c14cbe1758266831716d42c58287031616f424084730de94cb62be84890ba14cae2ca92eea6534c841e5905b07ed4bf697e8c27263e4bb297ed31b25f94c9e62386b518894c961e5812126450e2e8c68d7911761aec8b0857d0b9a0e2c2e753239bc60cfc1958028a643011c40d531f9af24c765d486b5174d4c6e8c688b106fe234459f921b167945868b08bee87171c9c1c58dd909121a3c5dd456f8d1e15ba98cc27504de38da98bce451ede4c561398f50a4b7496c3be5313a61a1df208dc5911f8600a408d84e09a27163c68953118a2e2efa976cc9d25da312a987c24705914c361bf8b390b322cda83bc74520ed4c2e08f8340a6131c6c1ac5199a3322db28b2c5191665309e8b28c17184e145c6255165a2ca146c28c8c0ca5ff08342f552eda5fe4bb2983cb9d0e9e22cc42990eb17414c1628d8bb0998f0dcc1a04c7d995a331c2868c7ca6073cfc8468e3ca6030dfc5a152ff9882166462552f1a5e22fa297ec37f170f2e1c5b68b5f20be2e4297dc74f06fe22cc4298b3321d62cda97cc58f1a754bde07c80fb0e394b4e39392d29b432e846d08b9ea5eb079c2de52f3a102070a978cda117b94bbe2c58284a4b7496c5d152ed9882309c82f8c16a5d7122c9754def9bde352a975c6951a954ba634a8dd8a5cf091c31550dba1b642aa822c7850b1e0834822811f067e))) (q (ReplayFast.packedGroup 6 0xa3a9d1c47107f14e862f480e10bd93ace3918583086d397672e8ead033a3aca735ce6b0336399276dc1a11db54d169a286d4a71f00c49c74821806201721a9c1fd088a2082135c26b04ce0d4c118539f805a020a9cec0ed02654e6e0768184a733371c144539788f2158c82053958f2a044a9c9c7470ce54e4629c85eca71f09d402d5103881e440a9c6c02d00b94e2e396872b16ad4e26080814aa4cb11bc9324e6380e201bc7315387a10e17ca9c2c6a30c494e0e3c085f2904b033441242e78c021964313422f845e0b9c132538181b60b8c19143fb88ee0e9c1fd537f83de4df6194836300920cea22ac45505594dee23684670b994de635082c2a5db1e0497652bd8e7a4af29bbd33f0052045419d520b86e61dfc90547a3895a143c3d153758652345a9b9c1270a7a138a3bec7290d6a1df29b8c75f0b160f7a9b7c71b0e1e141a9b6c12b1a6946c635491b1215d4dae3578d7f11062516451894492571b4449590eea34f469c92b53699f86137a9b3c24f06b14d961b1906ea6c70d8c43f53618d521c9c2fd918d117216dc31a509d819e119484e43998d520e641779256a1cb0c548724e5b8e3e16141bc8e5a9a2f0d9468b53298a1e4ca43a7535f83c6063a9aec23104d14d6e01780eb033603140c2823700b94d662078834a6af03ac0e78184a6a7171c0ea91588f9300bc3e4510b8b12442a9a7c2550c7520f6429883ca69b0d2c7a644b381d212cc277513b8afa44ea915c591024248aa9a5c53d1a694d2606281f9229201729a3c3cd1a5521ee2bd851910f54d166d1874aa67b0c9c1a753299166214c84f51a785de0e5246bc5f70d26235446b88d911061ecc3d091a6a64f0be434b9256a64b0f346ae531f8d3e0f347a053139b8e0a3a988c651265d35d63978d74a1af00d486b52ed8e7a4bb296ec68d25b93fae3468fea918b02fc462508d8d4642326aec5891ab93f3e39f8fce8f37014c3cd530d8f1219aa3c7c06f0f1d4c060e89218a5fb1004019805ca5f700fc83452218e424882979c721086d0c36189830d01714bc62bb8350a5db14ac3aa527f8b0249fa970c04b07ad4b460a5832d06754a5e29c9120a5030b946dc51f1a3e21bc2936c68f0d2a341a92dc2c9058e0c341475203816602d436351ef828e4b9c28351dd865e4d128eac14524061c6c69351bf8e1a1c3c08351a581a2022a8ccc60307961892648c5770b02306a002c0c10009304631686270c060f5a30dcc110d6a304a1c5c1c31b0a05ca187c7190e160d6a11bd0d30f4d03f664891988127024c07e82471bee0c3c1c5823709af0f4c992438b8b221a7c07e82470126135c187861b07163daa89bc68f220f15f44ed508d8c0a090431346eba26a00aa11bc69f058e0c3c37582371ed51bae34f82c700f20b2430d86eb071646fc3bb50458c0a0e2a802c2711e990c3e34f82c7059218ac1878605051d3eb63a292969ed70b1c164830f051d3d662cd87d49e67092c99e4d8f8772302208dc3291b1d03f607e811b0a124c7434f8f331eb2309c8a6837f23313cce08d85090d3e3ccc7accd130e2a4112799d16102353c8e970850f0a3630226bccf311d220a6c7b0418b80d205d208dc69f02361e1498e8d130ebe475434f802b1a25046e0c580fd8d3e03f409588951ed61b6404981cb07a64c94121933d02de046a565c4bb1fcd1b661e584b909c916c63a091a48ab30ca49a8418ba63a062c8a6935089af135c3018626888716042be8cae87171a7c8f741c99eb24014791418b823e1a7c2ac83a3012603f41c586d90496090c22188950392072c0c58025206e48bc92d418b83c6420489b8595031635e42d886a506be1bd2221c69f1a86180c22146d98d3e2b2c3134559a20e156498e865701fa024c36c832d066a0ca444a81c903964bec0f18595226d1b6608f809301fa423434f8559220e4c7432b86d9112a07240e5833b02d6078c11186e9229a090c12592fb0b2a44dc0128cc31f5a3cca89bd0811fce130c97751078ab2195c98e869f254e1c6c38c83290c564bec1d8931e8ab3195c6ab444388860bec2ac9024a19301ec9805073823e41ca846c11f219245f27e8c37f157936866f482a1170f11cc2de48598af617421c5c0fd263a024c34f81bf071600ac3bb86eb0e4a216491791dd206e0e7c7f348598f2621641d1802b037e0fd4012860321024bbc2ca85bd20364bea42cc11f03911c9605280af0635135e313862d0e324a441eb438b8d3e0e2c26b4559823206340e444d785f6180c6a1438b8d3e1bac89b8776837f02dc99440fd8b22163c07e931d25f903f607e931d071503f607e858f0ee61a7c0df84d70cae1c9407086fa89af4c7497641bf8b1e03f40df931d0b22162c2b887730d3e0bbc42c9047016e478c89a8657229a4bec2ac82391fa2135a2acc1f1068205bc96840fda63a163c2c892fd263a03f41c5c5910b1e162c5c340fda5e6092c07e858f0b22162c3b7877301261a7c1c5922f0cae40dc1eb83a30e4a008405393072102441c0e18549066e3e5a1c5d2f30d3e1dcc2c780fd2502187498e874f116223442c8858b0ae21dbc049872707164c346bc874f1166219c42992f10212070c03b817f0ab20ca444c8da08ab32e74846926d0ab22e8a1c5c58f0b1615c43b986a50dee120c988858f0ef60e2a988c74f11761aec99385cd0b32) (q (ReplayFast.packedGroup 6 0x2bf458a86671626292c1808aeb20d64144562870f04aa35d411c918891ab414c46a8a5315e523565248301148e199c52883730d261abc1bf8a41161a228c46a86d10b8a46a2586c8831b622c0e11c887e9493414c2848ae70cce2bc452286930bee0dcc39786af11ae46a42ca85c523aa1b4455f8737914a1ecc31b463ba92214243668afb14922c34574863b0cce19845838b0920d62b0c39b905316064a3435788d68c77524c5878b090e521d2c45c85b71c2629249ba8ac304aa35dc352863a9aef2c24524834304aa35dc8958269065646226bbc36f1aed524ea488afb161e0fa470954918a2e2b52a47d06f25834b0443f548d86da522e2998ddc9e4f3c9c32a54898afa34da3eac429093d1b7e0e881fa8daf1b7c36b87768ae715cc28885970fa9521e4da837713b952161bd837915dd520e1bd8ae49c97063c0ca81eb05093926725844d1c9151fe03e82970391372644883f295173724a3f83b91515520609481190c0d20de0258836a8ff0f046e4547d81a60232a3dc6650c4d51e62668112a8ef100c9a9914905b1455607587c8828708840a19154a8eb16b423885eaa8e70ca491fc11b247d0c2e3bf830aa8e32e5c123943ea8df03dc0c851df8086477aa36c0f703c60642a35c89107ed51a619391aaa8cf091ca22c775288a35066a0833ea8cb13142618fe6a8c74cfc0e6871ca46348c430c54618a323762436c6a110d9444e34b86af222644ca95cd2b90c21517e24686d09eaf3d5c79b82711cb147163a58301238951762a3873f0eb547063a591c104f1516e99f833ea8b337d43145457878243ba947c71b251d4a16300865b25094df69be9362867b0ca41b28123067951561b2887ea1a30ca48684e858652180444c92789ba30ca49b18363072a0e5c6e883589cff08542f84e7586f2279214dc29b1d0a39d41498e7ea8a71dc41ca54518e860d6aa27c70d0e360d6aa26c3150729512e35084a292571a4c2fb892a88b315dc347843b08b23842a24c4b70e4e34d4272850907624f5aa23c5271a3551161e583d309ba4c8aa21c32d023234b2340c68b0d0151061e684e30e2e34aaa1fc6a30c5550f6354868b200150ee2878f5b895a0f042c084ce8fef005c08c87f69e5b0914096833e9e4f1c6438583588dc311940f0879085371b847ad829b1e591b8614f82971e4d0c8617286e1064150e63f3801b23a521ce0668872a86f0b8c8c79365063550d60548264a867144c28c8c18a8470ccca1150b7845e463c1634d899b9e463c32b937e843b4d8c8974031843a00c485b425980d2362412c515383a6454aa0fc39f283d36fe0ea8dbea2cf038c8b3543182060414a17c64b0ca61c72a16c54b20691ac60ea86b0a8571064413516785ca459a16cc0c500b90a0e16c8282a17342e4030538f818e4e3a100c0df0401454e1c681fe903f0774029834b103e443c89e9153001a097a40fc0070012207a85bd0b700bd1ac623286b0a85310843238d8907e9509e06d80b8a84b074c1688790a8470e946c846c9815202ac3645421815601a2103c20700d10d4e20a9402829305241c681d306a5507e20990fe9cd7310c28c8c1e9c4f39ac713541d974a0dfc59d4b3d974e0dfc59e541b89f213cc38e54199fa22b42a0bd35122cb5054a04837f22c950565ce85191745504e2fb8638a823141438e479b81d21e6aa07c04d07b93e2e1bc857f1f15366e1bc8d9aa81b3cc47a882711c89502e10285eaa8130dfc59c540786fe2cc2155c69d055550161bc89de937306b46d647b186ee0de44dc418381da1ec403f8182a80701040344d978b1e083496b4d19830e0aa24c2c3651a3125ee03a80771b2d25d64ba850f0a3226124bac9750a2625eaa00c48d0ba13976256850f09a135c63c28d709bb7376c72e53ff879a44e29fec58d0a6a34824c5c5770afa262a9fdc53522414fe61b992bca7ef1c8c33a53f58ebe161c3bb53f380ea01e470353f18bca1bea9f7cdf70e49366e2bf8d9aa7db161c1435223815e029491153eb833a07ea9f4c021002a0f629f3c4db07b54f9625e827ea7c702c405786c704ba1b2a9f0c6a9264d4f7e3878338a7bb1a841ef53db8d1e161421b53d9983a15fc4fa53d7a4623faa9ead3d30af215d44f053d393ca160c5e15233a46615fc2bc8c36a7a315f42c289e699bb15f42bb8cdca3071a8c1e99182a79f0b1c9e6c0d501114f2e3458dd8a7930c5458353c786f615fc21b53c587823faa294c5290b5217a270fce1f003d096e07481df0265087610e827104b5397e34c845f1cbe186290cc1dd24314f0e2fb8e00a5fb032497e4e399c721bc224dc49b0df54f068ab81748c6f1cdc31b51bba3760bea6b5c3671ad54efe7a8834b1d9d369e2fd86a71b4d478613e91e0a77b122c6a553bb847642ba9dcc4f504ad4ede97b80289a6734cc6294819803220629dac043011d4ece1958338a5030c748eec6a3048e38fa7a1c6a30c4d3c868ee80289c7312049404e359e4238e471a4f219e4209cc1388f2c9e433c8413a8f42961b29241808b0c83fb17240fe53b180a2031c166880ea157166485553af8e56165c81e410f81d2074408751a5807646929d6c0450fcd4ea60e683a100553b6e7f8851b246138462588e109cd74ea476d8e6aa75716442725139896a44e29d4c1a71cd54c263869308a74f02f402f53a585d2) (ReplayFast.packedGroup 6 0x7143b9858f072e1d648d282bb1ed20e34a0a8bac9b0f0f846c2438b86820ecc788906f03323ae4720802f018a1f4c765838b1b0e05f23e9c1d301d2043485a87c7071a438c7b48131231e3d2a1d9c7d30765064e75c8dfd0152035406980d11ed23c44720802f21b20664837833b0e361c3c3f081931e9543660698f111d720344720802f01aa3da405d93951d96230477a80eb0336073c86c539581a63c4475c80d11c8200bc06a8f690176029c0e88eb901d20cec45b8ef5033643661c690b4885b03442168f908ff71bbc284812f21b11f4e06c83410fa63e42361c7fb2259016e01780c500b50ece72083b31d7200bc19d834120de0664079838b036e05647458f8f0d864e9c3d390b128f23dfc6f8c04d260d0ece75c8e41005e066476580e90766043477a87fb8f8e01fc42343b39d7200bc0cc80e9021a02543d587950f6a1f1c028833b068241bc0db8e8b00da02f49d3808305224e54a498f691efe475c8c783b31eba37c47a5438ba0de03cc75c8ef501d601bc017805106760cb41a0822b033204343e3838b017602f40638e8b1ed2011415d943723ae00a47a58f5d073a37c21c5ceb9005e066477a80eb021a02543d5906f01e6015c19d832d0682017408986c31f1e13ec0a581590716029c3fd54938456013412686211f211b0e20186c3009a3dfa833d06721454e5607480c1006a04343e3879521c61ed404182971eba0c240988f4a82270cec1a0824520de03cc196823f02264c1c1dc8f7e8d87100c9838f7e82273ae414883fd272a390401786c3022604440cc80e901d63b2c4608ef48d870a441fe93951c8200bc3ca80950f6a1eaca4a8f110d863a2c05e8083033206849af8ef48d870a441fe93951c820aec7b494930d85525604a87ab0f2a1ed414883fd272a390401780c5118a016c74582bb29263da29cad15728f63a2c78888c5034e00d49ca87b4a92709cc7c88f4b0c8e09a2a48c071059a443a96ac0e3094d4ae63ba877125a909263518665049242346ef508386ee1a6c17b823b25712c8e0f58479210600948da483d8d321a7459144078a1a40e441e84069e8b17dc7a24c738b3231ca8b1d163116511d623a84a6a8f7036406154778cb638faa36c68f19714f662478d9a84930924312528982ae17b2124cb97049218b28d0d08d251120a605e8828a27b11ac89e516390a6383a3e7c4bd0f9d35a69ec85830af627ea2d9c4bd22c608642d982dc9733468462347cf8f9e0a125cacb950d1a2e6216bc2db05ae3cea3e7c4bd1ad223043e753138e1e1c5438d93129c97392c1434d378afa166c69b546b87764f5a684c72b0962165c68444598b2e122422c545f822e0494014539f839e4e7a7b8c6991ee124ee397893aa40b1434902535b839e4d6aa2ec03328ed51360e88138a4131cc49044e118aee38429d8c0712761330e0118cc2800b0764002435f882e0d7a827c58d209d492e29e924a9adb1e0c6b64e7f893239faa00c36d28b94a3e096928ea7d71a7ca3d5065856a4192103c0db040d0c860718320a74f02f49c65379862a4de29abc02d274d4ba60cd93569a4b148c6924d458d4235125c1c58917054aae0da946c9cc701b473150a383d2428a893c0d7118d417e39492e89f831c8c7e0435d86620d727b5c6a11ed5185e34c86169ab71a748934cc3802e330a639c57b20bd2f462be8bd08adf15d42b7435f88e20d7a633cc670b3631ca051c39f0eea05e4020841501b20f6481680b50432028c6ad92aaa7cf034c4635069809241a29cfc0bf27d54e760eb939ca69f0a5c9cf532585d22502892c70d224946ae38587190e2251aa525c7831495437e1cf90dea17f46ac30c4d338afa0f0428c8d329f17049ca234d218a7a3482520c1f71f15224e2be94008a4b1494520487b8e7a14943aa47398d42224a2e6c7390bee12ce12a863889371e1c18c869f0cca126a254c4a9217d065e256872b0a3215ec3a4887b116622c445d885310b61aec72e909f09de12cc2e6803903a204340668795032d4b663308778a4eb12dc915524b824a0f3c271522d8efe0602417d133105e470a90bc69528bd46a639c934ea2271cbc35788d7235133ae3918ceaa09f14dc2704ff7878e137a7ecc53920b136966d2874a9fa314d49924f718b02485a7b1c69722f53a4e28d92749adb1cec82746378d5e17dc31b4afb95f635b271cc6612495384e3c3944c9a0f1a2c96c4d059ec63a4c14b8f709a07340c68286b51a0d340e35486af1a0536c6346869b15e935de1b29377024641ba49dc5fb12752c561bd80810b0a3f641564b1385f2444a586c69d278d2c2671c86fa86bf179c1af4afd80964f9a57dc5e91fee17b2564c60124592b16331869f0c4d294e1b3887e94970dc4524c3390e1e1d62520c4b51a36137c025839f07b1226619488988c77524431d8a4114a6142c5258a4915fa199c5894a499496414c524937515f6199c1bf8ac894970dcc52585091bba1e0c5628a4895f70dfc5604ac5a6ea3f42525c6930a162bf452583730cc22c542fb86af0da6228c45288830f6636c431b823910fe2b12524cae70cc229245794a53948218eca488afb0cce19845838b090bee1a4c35786d3114a1ecc8614a4195ca146456a48d5823e05f231dc63b2922235428c8ae491ab142446a873b0cc241445738301148d2356285850911aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e4127845082b7059c075cc3502b60dbc0ad80eb14b20dcc9a841d985ee0c0459641cd8e421c8c65a40eb82b605c4075410580e201b40398e7c81d71db401f810503de076408682270ac221f407580e901da3ab2075c25901d600fc113815b02d60ccc1f383e3039a50bc3df903510fa0fa408687b50332070c15d82b506ca16d41328f770596119476e878f019e0334787478f80a61e3c4478f0a8f6b1bbc3da47bf875a01ec3df476d82b605ac01f82270a1221f42b08ddb038a16443b6487d87ce01dc43e4ddb82b6089c20a8259066603ac2418509007e0f9c1f181cd285e4c4408281ef0dde376c2738fc30eea1dcc03c80af244644541624ddb8a1215840ad876d86ca4592082c74702b61054199816b1e82091c344876d0eea46940e58e0709ce15841f483e3285e376c0828365282d376e6f69464820b47b426381051bb6521c99a4e0782e2056a68fc6a10ffd1586075848302b6089c20a8259066605ac01f85eb1ff64c44a1785611a3e1dd43b9858f1e821bc437781ef2702381a68fc41501d6120c113815b02d600fc68f85f3038a4e043b88f4103de1bbc703d1690589361e29a8a838b1a139a52cc10d025e37f20ecc10d025e37f40ec464b9f8613920ecc239049e015c1f4926703b103ae0ad8227082a096401f817106ca0dbc1b98265243a02bc05b82eb07d2295c075864b092e16f4a0b8fb08c97056c1b283e906e60dbc11c824f00ae1146969845126a2192c0ecd1c103b1192e1bf91c514b111465d5837f168103ae01f8227082a09640ad836504ca02bc086812f07d202dc90e918f06e60dbc0b88067066605ac11c824f00ae194c325887d098a03ac2df845109d63eba327cfad1e41114632787d121622a0c074912d1ee6114478c4a839d6e1144758464fa4324e74755415b844e00fc19d832904ca02bc20f410d844e00fc086814f02b62a0c19d80ff06520994079937701660fbc0a5410d84b2089c6c3810d21e24cbc703815f02ca3b441c9864f174e1abc5d54e07821a30d67f0912a8c9f3b0c1c68ec8821b089c01f8dfd04ca02bc086816b02be0cec20fc3e3267d043611384151bfa463c3fd803f04ca02bc1f48a57016e02cc327841f0836194c32583e3267e0734262810d0b7e05dc2f88373282e30d2327c2eb0c9e1b0c8444d878836361a6fec7430d85369e37790a51c0e07ba6c3c259044e4c4437a8dcf231e194c3614c359dae1dec76a4a83a256296e0a78fe0896312c460d46c386ca1b0a262c75f0989295e7e19372898b1c741d6c4c5098600a208dc3ad023521f61f181cd07c650c401440eb9e3603ac75f48478a1e146455047fb86de0e4a3e9c5f127da16fa0ecd33114b5060e8089401225503ae0f881d91da63c04074819b01d63a7c3e98f75071a032c0fc87ed21a6211a075c19b017e00d4075818301060e3414894371ee91fa655d8a5705fa2a0a3e9c2bb286d03ae0cd80eb017e00d485a43459ede3e7c7cb86cf06891f1e23386cf09211efe03a87b59d4611347d246c386520d6a228c38d14f230d493391c0885b373c0a794508767412c05b92d4873b161c3c084bd1f8a1cf42d492890a0d0e2e3948da6842b15f491340e5842a03921a6c49d0ded0d167e48cfd19b2142c65e423799e6166c667405ba5d208dc02d42bda17204ca0ecc1dd03b2074c76042af8cce4af212cc4212852191c01382590152099a110c0792281076e03781da83cb13ac9ce4193814e02d4253418588a2112c33f4131a5ce405a089d43500d1043601e93b6818312f428340558b0247a2009c37b15a9001675c838b0262230477a80eb00de41bc1a0833b01e608ac19680051ed246bc8eb918f1d163d747a580350342088402a8013018204347208113073a00a40268f7f02aa052c27d87c91f1d055605980a703ca21f43c9411381d601bc1a6410d9d7204c41c588c11dea01bc075906f06820cec07980051ed246bc74581a1231e3d2c8eb8f5d04420154009832d045600fc128815d11423e3c6ef86c31efd030605f80c0802700d41488245267e0e7400987b501062314060c0bd1c820554788400586823ae41c5813111823bd407582d103b2044c0c98e8b006a068406080051eba0c244a08f4b05d201547c9810d0f8e01fc4668185285a3e1a089c341071604c475c811311823bd417782af1c820554788839303360e344ee42af81d600bc06387bf00ba3c443d390b1021a0684745814381a647aa098c38b076604c406991eb068104c61a08eb91d1600d41d98ecb01d20e2c098829106760cb49af8ef50342050c7b480c10fd1050e1d9838b02620cec196935f1dea41bc1488ecb057a0abc85b8f5d02863d2a098ceb91d1600d41d98ecb01d20e2c1a28f6901be50dc7a581310fa242c43e9810c868b3ae474580351d9610b418489411e9602cc1a587fb1dea0684074881106891fee1c588b7067510b67458eb907660e2c7ae842d0fa7068477a935f02060cea216c29701823ae401a8ecb01d21fa20c9c38b008a064c04343b39d723b2c788838b20de0d041d98e8b0ff63e3c2168172876700d40d387d287173ae40cc906f07660d047888d871d960e2c74580350fa702fc3e9438b9b0e0e2c1a083b3085a05da6c3c3b31b0e419c0e14d8787663c4419d832d1bfa0d041c5871b0e1e41bc07992fb22ae05749158f8f1b0e) (ReplayFast.packedGroup 6 0xa1e25b85891c9603dc1434f0b814e4aa2780c37913c53bf61d8909e8a9b15341ac4edd952a144c54c4ed786ee2b6a76ad2c1067531ae3c287750ba61bc262fcc6b0a1e317a769c379290d177e3c287750bbe1bc2768c59b032d2c5634e8b148b57161c2f985ed0b563f4a765c5830aea289a764c74305ca3c9a1d6c3ad28e535e625f910498bb35e462e8a069d8742bc760c3b10472296275fc6a9242d3af61e08daa9d73165457dc4b50b1a385c2908afa98bb35e42bf8c5c98d3120c8804c6798ce16642cf8c689d5b3ab40228e9e9d6f1e247c44eb186de3442756cead177d3abe0848d289d5b3a7c8c688b3176e3ab478a91609d5b3dc45d74eab8b1e083446181c522ae428c0ba4e9fa80e2e6a6e3cdc7051938063908e009d1f22448134e7186ca1392733c1271a452616093898489cb049c83744b989ca1f4c25d84b9048a3ffa72fd4051735392629c82189c5338a4716ce2d089a112c7434e2d9efa114c7444bd597aa38b422584531c5538a67458e0d9f0e113c7bf4e078b2204ac4ef83d92242013480a4df18c9241226edcb9b06ee2b4a6d3c31d1edd2b9e3958e14811b035404647b18f6227cc1bd8ae69b4750ec6044d798b0615ec50648898b020f0435c87010e0622248774c539ee2314a6afc69b0d1a2c02127c43b049d354606790ca9a9f008c95a4d3381ae128a697c12709c924ae24683c11255320e63283c119053476a2b8d1d1eb5346e0938d349a2f04a49a04d0d8f0a47ca684c26125b530d63a48da305752f567248e28966312b46754b11848e1a8c8044b0d8f4242743684a5b8ef63d3a3e9c7d3067d29660958b110e364eaa4efc12b16221c6c27049c78f0e3aba484c0351071223e19f871b224121f62c48d2e8fe31e1475747d38e3613923dac7290f691efe3478e148f6b1a2c3538da48953144c254478f8e5a38523b6c58522f51c3682c871b16211ae634c8d32832b160c0ca46ab8d324f0a329c1d503f515ce9a68ecc8ac3160c994453b8e761d6226cd1fd0bee49f2263c58d0bd1067e34689c6832b143c84f4137824e35ca047c6210ce501161b7930d20ae1c6c09384c709ca16242b887730eea138c293850927564dcc022836f20de1c3c70687191a520654125908b0c4a023c09b819f13ca2b641bd84598d3a4cd20cfc71f1a122cd44f18ad70e9a2c344594137977e27c45ee8be915ca520c244859701021a7409b8d510ae504de24f86ed073604dc7474195a0ae1c6c09384c709ca16242b884e30a4e14249b980450e1e3834694823906de41bc0ca8483033e2fe45df8bdd17d20eec22c8c02833f067c26c8be1275e2f5226cc53b166a1cb426c453b8e5613620cfcbb1275e2eca0cac36f20ae1c6c09384c727560cb42728589032a15c427185270a124dcc022870f1c1a34a411c906f0a7615845988bb713be2ec45d9872d0d32165c3f88dd9033e12a22b0c1270912001229dcbf9177e27c424483bb1cbe3bf40d08ebc898f0dbc0938d2920de415c1088df0890b2af41bd89ca808b121402283b1024e34a411c836f20ae0cb48378211009a00a41e58beb0d321c3c7068bf30c3215ac45c918c808b0dbc82b871b024e41bc1088d2916721c3c7068bf3098e2ed4396823909c61424022908b17d613661dd8699246101161b781271a52415c38d906f16721c3c7068bf30422131c5da80450c96138c9d589e70a1215c43968adb0d3a0dec6ec404584960914026804517d62b6c9d583bb13ce020474344c7a4964ddc1e38a56890b0cac82b44518cce0f3429d87550ee21dcc6af442d8d56121436843d98b22139a1a2c0d902da500c27343338e161c3429d8d0c85771a54800426584ca09a2149c53d288109b697b84d920d1099630282270c4d093e7f58d4f25b908c601e8068840f161c2c684c683930cf4034418f8a92060e62d8f96822703f41bf8c26814709640758041082a0e7c0518069015605940b883f503060fca051c39f082a01040518113031e098403480a5027a00a20c7c041082a0e7c051811307ae063c1f9814f02ba02d40a580ff271213843b7942e831f105410380a30226010412c80eb07e2063a089c415073e4b7c1fa850509fe02dc0a7814504da49bc118876f288d028e20a839f04b203ac0898207049e3ef496f92e707ea3fbc05b826d046649bc25a852720b6141c051815f28ea2064377908d039235e456d41c987263c34a0c947f03920a4c73840a3a0b6149ca238e17014605da127c4150226081c020825901d650840c7c39f07ae194c32883f3096a149c0c18117275208c401490c900f201d4160829b1cd224220c1c3d71a361dd471f83d88227010420a8069073e105488e8041014a0cbc1ad40eb844e00fc075811300d202a46e18dfd007e03ac1138a5b022503ae12c80ea82b701b40398e66821b01dc7eb84c528dd03ae08680eb02be056c0b28183049e089c878932f04ce44ac0978127023e0cd468b81150166063c132841b07f6513c05b87d3068a3e42132c0eb044e1054127912b02ca0434097830f023e374c878803f1b4d093e01f80eb044e045412783e30051093e075803f04ca07bc0b2824f066a02bc9f9842d2111093e086812f1bfa03ac0b2815b02be015c1f48183231e0e4c127426581d610540b2815b02be015c7a0922f048e1dc435c839b14b20fa49178183049f)) (q (ReplayFast.packedGroup 6 0x34dc6164e119812303c2cd94491c22302a095c72d0e9222ec35d88b90f4222cc3cc87670eca0664095913aa0fb10b4247907d0da21b542e8859d218d04ae2c88121265a4a2c0f881cb00fa117c1d8812aa277253c4a88c152516224c90b913b0daa07549bd90c78d5a431a760c72d10d23b046d55227864e489aa0ac247079a1f1aa03d2b7185d393e3af85871c9d431699f8338932b4f844db48e5932a244c472503d8af6216481e81d521894f0e612901b278550169ed89dca3970b1c8e582c8a7db31247e393ed140524ee12a893a948b1c7c4d48a7d1bc629129fdc3cb267d12ce2fd84b2a4232b7c7e99210a7e719940495313a6260b0a8f0d1e10476314c57453ed8afe4cd28f0cc5314ed1ed68f087b4a78f15f46554af78d221a2c57b53c395ee2fc43488f32a76f1b047cc53af9c2a4f2c3488af6a7572bc46d88eb313f94e568008e14a69f4c4c19f4349895a1cb41a452919bee1a8c313871925214d0e2be878ea5e30de41bb89baa5ab4cf496a43498bf646f431c834909e14a469489342a46337dca2182489e5b161497889d493970de44e549b386f20ddc4d94ec995d627dc6158de38d224f1a444c69d15c11f1e6f18ebb287e1c6479642e385c63b22295c51911110d363c2834c819f033c3e3439d8a560e728d8c0bd269d362618a8d8887171a2c1c541fd819a07f226bc4d7025738740954d098cca48c24efce1d13bd18263048d088667199c1994cc3804a330a0adc06f02b5073638f81cca1c301448704f338af65182439c0cb2849207e0ea887285b70b6c40f403184e200c20a4c0cb029107f60ea81fc9e031a4c8d846178b02185a76dcdf728cd3aee6fb9470972b3ccc0944b718afa2dc25c9cb950d261a2c5c94013802627824f6cae106f627b256acf01173d1c0e3b38edb0e063aea55fcb9d06ee2b524e6c9cd06f62afa4fdd48513f54cf6575837b13ed067e2fc819e89af387426b419f895a4cf40cf538997520ddc5704af595d20dec4fa49c5938a2bd41bd8a00938b0ddc1bc89c4a70f314c6b7538186fe2cca9afc3ef267d3c4666e8feb0afa48e2143c28705f602d46b38f10a69b507434d9418a69737643c78fb689970f3c710434f8e3e17e46d584cb069d4d06655857f14314cc69839104a6234c442c1857513a94c465b1857913a14c3e4fe857f18854c364ec857916fd4b764fe857918714b6e2be8b88928b1aa44a252d598323acc4fb52c1a22a0dfc8e044b189623062515c5850aee28aa1e7c3cf078e517c7e193faa5731c7c1a88e150f3a1c04395872d0c1e2dca4d3c9a706f6290a8cdc76723354ad64f4837b15b94aa64f48379174942de6168e5d183d27be4f78ae386f62b8a51bca3706f23122518ca3106f2310a52cc5810afa2a624d0c07d08bd04ae0958a592756092c85b499b934223844cd528584964a120d2c1a508b9415e2c29056a35b1e248d65223a552488c5b252a98a32144c5b04b8f971e14645b552898b0a15dc4d74a178b02285a93ec5850b02286250dc5811435333e659850f199d49163478cd481eb05f407a817a9437161450d5231879a49da7fbcfc31fed489e093833e9fef14f4270853d1fee517a911c50f16e14876124824723e6045419f4adf974e0ddc56f5211964a3762800d001174947f6621857b183d3c6e2c08f1a96eb1ca45ba51f38e320cac19691ef9bbe34aa653c57d194d3c6e2c28a14942f161450b4af19e362bc44fe49eb95be0dec4f54b8ba01226a41bb89a493872bcc4e1837713fd2bce1bc837b15e52da65c5851916d10a1625e91d1050947a66b3833aa3cf330c7f351c98afa16045b2412986720d04094933e9a2f345c99f833aa38b2cbc1bb8abca25b161489651c18b02479a8b4c127269536c66d8921118994596101817aa283048c99f512d8afa275a88ac5810b0a27427d7c5811f5d25268918948a1e32d743488ac096eb1cac3968b74964b1a743478b24a1df00949bb4afb8b522bea098c13f02613dce7b982c2a1b331443488af2858b034c16250b98b1a3e2a85bc2431f852b2e1e983cb0051277e2c8812b0db2277c56584e0a16b0a1c69a50b18d3a1a3c580509d8e8e3ab2833c5850aee28b282bc577144d2bc61bd8af0a0372eac1bb8ae2a02f083495c933b118540562ca848325fd40261bd83791489324e28a851b192540061bb8adc9ff71e1c1ca839704060c420b4c16302d20e5a76ecdd31db9098613083589fdf1a54a364f75896a180480d44c189823dd27ebc69d15ed234e35188d29fa715f42c08ca89f9316042be8cac9e0b3f0c7824fbd804a35da7d8d38702f93ebe2c289ac9f5b1a8c9874a578486092c52b4f1d8d46468276ec26705c60b0a6c5c2e301c60c7a423c8471db911d66c584749e0b517c94b4c118c5a189c6088719009634b237acff50de93a867508f05033a3c727d2c3cd24b9200e0b4816510053e261b4814106ad3e1e5e0851317891afe3a186bf04c619527bed4331856143c60e4f77a5ee05e2585cb1d0a322c2a7bac74523dd3dce8f582c49ebb01142a44f5b9fce180c44c4f278c0a517a098c603026109ae171826a9e430d940bc4f1b86ee0de44e04949929246942174ed3988a144c6174ad1a90e3b4c1bd8ad09e33009c00d824c9e23442c23c82869e1f0e5c9bf814d06ad3c360bb817b007a4722725d24518f5) (q (ReplayFast.packedGroup 6 0x1a2c60f8c2d0b06214c72e810b032a00e4854850f12c625941db856f0d52341c1c183810b4a1b4418190cb0bfe06120d1c9fd1c9e30e443393db034649ca258c72d0bf21a347ee82390e9622cc0d2812b0e3e12c419f8327246a1b145cf44b1973e1cb40d2810902561d2c45988532382397425846c5895a12c634691c11ade3852257c4af09610696092812b0a72049c2c684e109ce04dc39683b109561c7c3a58dab116627f496e81a51871167611f945a834b219c3cc93db0d1e10ec0d28fd4833f14e4890817d02f212ec102814a824b04947dc812b0e5a1c7c3a488b3117222c445d85b710b6067c2ce8d690d8a3b243818e150d222bdc4db8ae90ac20d241d8922f21b11c0e57a89fb240a1ec2362c12b0e5a04947dc8749033e16746b488b90b6e1b1456a8703279630ca381c24724f230bc49d8a788d8b067c095872d024a16746b487bf048e35a47dc87491166214c3628d2d0e3235bc77e943e8d8b35a47dc87491166214c0848e5d1add1ab638c8d2c896730842598a768b3b049c914868f26962b44254cedb1bee091c3e38d2d0db20f4c99f419f8e5a04947dc84a90e9222cc441819f181230b47f88c18833f04ac2548d690e5a04947dc87491162216c2ce934b0d1a067c5cc459d8e5a3ee43a4859d116512a639681250256065e2548fb91856302461689f70d1a065c79c44a9824e1b147dc84a90d591b16919887d076236ac98746ad8d1e4d2a254c74911761aec0cb8c431a6e303a0cbc7491166220c79a8e5e824b065c095872d0e3e1d2c45988b90b6e04947be84a90d5a30cc76482470d4629e4a3b94068d5b35a4396874b11761aec45c85b71166214c12493af10a635a412487b915ea27ec6bd8a451ab6224c0d489b6849337dc12382491a5a1c641968f328493042409181151cba0922254cd690e5a13b434784a889db37dc90e4125832e04ac3969169282a04949198af709532b4470a419782561cb438f874b116622c442d85d91efa35a40cb84370d1a2e64616819f89da307a0cbc72d0bb23df43a588b3032e1cb42ec8f7d1ad21ab43a588b310a6067c62190b70352166c254419f9ad23df4396874b116622c438f819f1add1ab63a588b111661c7c4fb89fd033e27d22ecc74b1166219c441871f024e14f48b48c49215e51a40bf42099352280c95b89fe824b199434f853d079a0a4c98f8d09268e04948cc8803022e44ac7cb8b971ea23b4c12a88ee82ff17e444192351fd612ac362412b8e5a04ac0bf82090d5a1a3c2c08e148787047c2c7820d0396150c381417f8e5a0f0c3a588b1116616040bf43cf9b0e0f3c11f888e8b2f3b0c60f42098256163c106872d0e8e1d9c3a588b310a6165c0c586ad04123c8c049811f039607146c2915702ea176442c8c3315d64f8453c48599166214c93f8dda8bb3163ca218d2d010a3aec38d871506560ec486490a1099e176497784ae8e0705d47b891a48d5b062c5ce42098b1e08342a1811f039607146c2820902ea3dc4032808a8317163c10681210a7234840e283d91b0a0f4c104818a8b3b3c8c42987031b45165e3b3872d0e9622cc1e1817f116115be9348c4e82ff04ac441886702fe1cb438f856f0a1e4f14616456f832e067ca0e43c382561cb43a588b31106219c0bf8c1f1d861cb43a588b3110642bc11c88b90b6e37542c7820d25ae150c612811f038a36140ba8065067e29dc99f92b707c630820bfc58f041a3f6409085391ae612ac0e283d902fe0ec47f58fd51871065e61a8c2c825704ac7be819707863074615872d0e9222cc429927f18190f0e095856f07861cb4760442d8eca1d2445d86bb11721e840cc93c31bb610b424786d10daa298442c86ad01960be447e88ff207915be396812b1efa1d2445c87a111761aec70881970b2e1d9c3b288b310a61e642ce810912aa3024244932d0ade0ee40f88c2908be162c96649558e9222ec35d88b90f4222cc42981990e8e024c93f913a8b3b35ec6c7919a8b2f1d9c3b281990e8e30644ab8955180e024c83e8c24832f2e8c396812b032e3b041e1d1371831065e708872d02563df43a488b90b6e047c7538b9f1ee229843b387491166214c0cc909f095a065c1d883c30b2a16742cb90c7174225ec125874911761aec45987990332330ca328b9725de34ac21893c311262f446ad8838a18f0cfca2c83270cb646f49084f719bee091ca218d2d0e323cce1958ddf287d3a9e55f824728860924042806507a2013a124c6a312b22e5c12491a1184a29dc32d92b7184138460958e111d4d368e60f8c2d24fe303a381c85311063b0c3818da29d873cd46034ea78e5a3df460e8c53188538460958f7d0e5a38447538c1f1d831a3c7994ea78e9222cc3469107186938460958f7d03321d9c7088c1f1da230b2708c72d0e9222cc38f88b1186a067c5ce4c359ee23062095c72d02563ee461a8fba825704ac70881210b221b64396868f1bb248f47058cc31fce135a708c72d0e9222cc4418e1118863b0c7f54e1182563b0489b8c2c986b49741d892751106219c7f58e10825730d44ef872d0e9222cc4338121186a34d41ec83b127ae38440958c429c233e94624cc43185a3a9c61c4c358a7a1cb43a3812b181a38440498c490d5230d2708cec1188504ae3a38e11012604aa708c72d0e9222ec35d88b310ce16440908e111d82) (ReplayFast.packedGroup 6 0xe0c94892a711863dc4338871b0e2a021499890ac8353099403282492382013c01c806504ca14b4347872d05461d2c34781a88547163c106852d0f0a17b42d48c910f1d09960328039009e1cb4151842d081a0a146b78e5f0a361d2445988b910a61e84a1e8264881b1034123804f0e5a393c3a592790eca22cc8548ba1174e10ec8fb442d881a0a8c3b28039009e13b47e3872d06921d2c45888d111721e84123852d0d524a0c92b86d10b2a0bbc2418e7f1f5a17ac424815726de0cfa142c5870b520a12206c2a300ca1cb47dd88831ade4f1495442a38072013c296820d1baa047c46180850546091ca218f7128b63aec75583a111550a8e01c804f0a5a0e0c3b280651c3606a64598883035230949e28c4e84cb309460a8e93187d06a645888d111721e843549283202a1b420bfc5850aee27e2032c04f217200e2027c03900ca013c0bf8ad103522c2c8f6878e835306a428e8b1d0f1e15c47c541a9824e3e2c2b8878f16423494858417f809e019401c905b04ca06a40bf8bc484cb2afc28c821b9dae2e8a027c37f0436013c91482498e5a1efa10dc04f00ca00e4396824906f21d2c45988b9110616dc10d82651426146c9e28a0d146226c427683e9146e4adc51942658a3235ba124c7470e5a086c613874b116622e444185b7049214649e28a7d1cd613b41f48a37256e3112124c72d1ade086e28481271a460ec41db8dab2551013e1bf80650072416c08f8747184e3dc4735872d1d7a17e4346803920b61cb44ac8dab1fba0ec402741a98d1e4d0a027c239009d01961bf806482ff1a3c2c0878e80cb1cb40bf868f00ca48a45688dd880cb1a3c01c872d20b61d2445980651bb212c42be8c1c80cb1cb40bf803920b61a3c0328a610e9222e42db88b30f321d1c3b38abf0352406c95b8adf07d2376c21683b909162bbc22f82a3268906a6049869f0a620fa43328adf04aa09947aa417f881a1cb438f87491166501420680650e5a1d2445988bb0d7622e43d088530f3200e414887650976086c124876524522e8c9f68e5f02fe224c1dc81a909a909261db824884370edc12390450eca48a429e8ba31ed6397c03e821a8a7b0edc6b744bb8e5a1d2445c85b709da0fa45308ba7256e4fb2206c03900ca1cb43a3819920b6091c08f833f1ee21c641958749287e22cc45c88bb076215b43d086bb0966214c347923d0f321c7c21b923d05221d9420690eb186e302c0bf848913423daa259c247023e0cfc38a8f710d46162c3bb80930f1510363b38765183a301ca448489265a103422f81d5005a20e2258c71f0b0210da0bfd13b251612ca032c0390e5a01946d8817f188615f48008dd882ff1cb40bf922915a212c20bfc72d20b6478443440658e5a019491484b100ca00e4954872d0e9222cc4348239270e149c0bf406580721cb482d8065097647f425844bb80ca1a3401c905b023e1cb43a48dd927ae21a44598571076208e44418895009e314c2cb406580721cb4032941c809f047c02783e128b501963a488b311061d9408f87470bf2183c85783b1047251ac75683e1009e516c03c8075014a02bc42282c0809f0214032804e89674cb4a4483b908be07544848cc889631a3c6ec43c3841a047c46181c51b0a0f0c9e044af86f20ddc978850f13790ede09384a88707393c08f8d971d5505fe38f8127244e05fa1c0c24728860214a2d839f1d750c6e123831b213d0d162c68539024e38741068e07039607141e791a51f4d06be36c87d307a64c8a0d2ce0b131500e61bf803882173874093874b1166220c8b4853d24ba48ac38683b1078e013425d8dab1e2200a42ce810a833f2ebc28a8bc0832b326428a8c62830b1a3c72d412b9926317a092c58d0a72067c27384270309042e590939480731cb409581250072042c0d2874b1166214c0ca81af15ee4b541a283811d6649fc3d84381984a2ba49f08a76868b280c4ca89a8841315d44fc41af832a3c8c396874b048e1a8c0d782090c0218ac1d883450b0615846198ad527950d163a588b90f420926612943d180d082645c85b7068a0e020d7c72d0e9622cc42989f713ea49fc4f941958e5a1d2c45c85b71166214c2a1820904922bdc96a81950cb647044a48e1515ea143c72e81af1d45065657b81951d661ee480492b715e5092612386a328ee06542c18249070330cca038a788693091c6fb908b06720f241e8933e841327dc4fa8a0313520824287865b23ba26dc18e82f91ef1069629c858d024e448436c84bb251e247c7f39322832b309461092b714ed042e39681a5024a00e40d18f230e9222cc095810b245e0ec45ce8b9f10a606544ee410b8e5a3c8c3a488b90b6e22cc085838106922bac34892d486931cb43a488b110b622e42db84b30b060e0c6ec834913850e0e1a490d887031cb479187491166214c72784af068a3064617858309a246f408483271a590d1612388b90b6e22cc429872d0966160c0ca831b9cba0ec408486ad287d068e34f87850a86125c33284ed0ffe068c8f187250636370473f85ab1de1069601c869f024a14e409391210e2635c20d1c69f0f0a150c24b86650ffe478c3c98725037e411ca13883e830b163429c84e7033e0d147d8410b935224ec4ff4039896230b40d28c1f025627f42c1872d0a1e1d2445988531cba22e43d081250e3e4eac53f81a3189e)))) (q (q (ReplayFast.packedGroup 6 0x381433682470c76465c17786d31146378c21b8a0910a2281a259c48f0ac2145c2888c950d4e127c7c9437586de1e0c52590510e1e0cec2588d6d20260dd46318c871a723e621bac36f06ea12cc310866c86eb145c2888c9883271e0c26a878306de0dd43bc8169072a0cec1a091af065a064c002865904ae38b402687fc86eb1e0c1b784d70f060dbc3ab866d1ac2058c1098341048e0e5418f80b707f10496092853d0b2e300c02290531e2a0dd467c8cd50a1632e21bac3750cce414c02285ab0d26169467845ab8a12292c11c83750cce0dbc71c87830b5633d49b58cf08b570dbc2848045097641441ba866720a61e0c2d28721072a0bbc0d5848d1a951696658850b199916760228cbb0b0633aa2cbcc0306de0dd42a38e390cce3c541b7878320da29248958f4d008a12ec1b787830eb21c3c19d8dff20da414c1cb81f1029a3b341a581ab16ee2e345c98fca8a7b0494022853d0b2e32ec8bb8f1519f5165e02290531e2a15be2b78c6d18c2142c63d456f8ade461c2868cc48adf45b46554561893e3e3a29ec38b1805149e78a8548871701143c1836f0716404c14e84d78e1e05a419d438ba0a61e0c1b7838b1ada414452586c10e1e3e6419d866d0c4212c48c584b3a74636da258c15f1be50e2e1c58bba868f12b41a38cea87171e0c26a84b30a8a12ec829836f07160cec1a0832d0472064c00284b1091e33146558cf10d260ef495791908327064c11e814b02e611c468a44b38f060dbc2598a0f18c2322c547872302d20d0411c824716020be458a44d582d24d92259c54506de0e2c3ea8005091612c69308cf887171e0c0b443858e460e142b583bd0c1e1c1469e412598ae31541c58509024a0dcc71c8c510d8244c42588c47096630c4285859b18463e748b485b48967311c7fc82af0ee6313454091130b8e17142cc8f171f2630f407085b289630dcc71c8c510f023f3c3ac8b4f0e1e2a0412a8f5322560ce2254c737242d101e1e082a2824b0e2c62a8c1306e60494623848f0a2e308c093849f000904961b985090f023f3c7e2903318621434611812702490e2e1c583730a8e38e4203438b87161e041b985450eb21cec203d131276d0e2e6098c55188e123c500857f093e0dcc0028f8f024e14cc6118c310772101a1c1c6a70c690e062be85770b0a28921a7c58513750c6e60f850f185909962c28577137d06a62c2857713c9068e2c289e8831727d42bc8c1a830b3b2c64f85791429042e4d88579154d03f63b191f7243610c499540858d3a396a01cc08500722cfa042c1a3007203f40c2818b02161d1c0429114834700e434781a30e4e0c6a0d1c0fd030a042c3a38085810a09920c2c1a3031600e488a8184834706142c081850ae2042c07e83c30a12083408f81cb1baa0e040d1818b00722d145b5834f1585068e0c2818b021603f401c87470346024c88a41858716062c08580390352135c0c28acd22f5061601c80fd0216062c1c581a90346135c34781851f822d1c4e98b570a36396a0d4c2470d461a3c25481a90706274c1bc8e5b1c2a146c5ba947727150e0e39583828353499c0d444a996c212cc573431b832e38520d4c1a906362d1a0c2cb4516c227445aa851503090e2e08580fd00721d1c106858f023e0f0c0e58dd50a12150c0498381159a471499a434f85fa341a0c5c10b01fa00e40c58527026e1a3c8bd83458b0a15dc4ea418ba0b6062a085c03901fa042c1a29115007203f40858345069e16045b3434f823e03f401c810b068a17e43b187270e963f744588239067e0c9c1a78b32868b15c43b187670e3e14e409b812709ce0ec41a2930d1fd61e747964345a1720d120d4cb450a1e2d1a085c0391676042c01c87271b560f04599410b81fa00e429c858d024e139c1d890b90d1e4ae485c8345032d03f601c810b01fa15c48e4912d09aa069409084b081fb12e4254810b00721d1c0d4922301fa14f426b86a3048e13b41f48b8f16d21ed41c5453da38a047c7b841a98e9e00e40d4819689672d141bc89d0835322cc42984a9021600e43a391c50d46091c59981a909662cda254c4b9021600e42548527876e135a254c039024212a48e2410b8072042c8e4912d20b604845b8872b09aa34d443e850907624f5c96d44d58afa49320cbc9cb165d042e347917b021600e40cb84d489af26cc4e644d589aa0de44eb89d90a56274226acb4b169a14ac5a24197821600e409381970a4e348c4e583b1169a1c9c6d541978072272c93385d9032d042e08584b98d1e45ea085c039238a00e40858b33167214ac59d410b823e38742c884b90762416c01c87270e96042c6d588bb1f6e2dcc5c48b5b0d7634da25dd3410af6160c51a44b189ae1b648f3442d8b024f1a206c07900ea37ea01cc37f00710e0e287831b9a160c6a01cc03917510a8e44188530c1e1c14269424980f201d41634209a2ae38da0d4ce0f21d604241d88d4080cb160c104404f916e47a201cc039009e0924032826503522ca43968e150072013c0328ad104cb14b4106858f023e230c0e291a502ea428c29688ab0b5250e497f424986fe00e40278265054642e48e082488547013c01c806515a209963c2852d041a163c08f8d970bda16a475541a9a1724b02032c37f0072013c0d48747010a01948e08265049102161238df70d4614b41069443023e) (q (ReplayFast.packedGroup 6 0x2a4c54485190c750c7e1b782c106760d04022831901ea0c7c123824b003e4d7a18fc49f0ce60f5418f42c1808a0c641b782c10ce2048c1f8912b262e0e6c588801f06320114160836f02460fc4338912b262e0e6c19a8115093e03d45cb8573283619122b9ca91150a2a4c5468a890d2a1464246907487e319c41b7833904221c6c3878719267e4d7498b839b073e18a21cdc49f07aa3ab454586351f410b060228319093e0dbc07a811502460b0419a83f100f2029400f8f73048e1dc43398ead0736058c32243f18c0e44142d88fe9044e19cc98b860f09e61912160c12306720cac1f8937700f201d4160801e87e30fbc07a43978c6a001218cc0f520a61e1c07a83190e8a374218cc573062a1e1c1b780f5003e0c64022867b072e0fc423e83eb0d8a0d0419d832d08de3f9c337831e8d8b05340b18123022a4b849b790250672090c337859d1d5919ee2b9836f062a007c7fd446f89ae4c1a18cc57306320dbc07a92a50cf61284999846f008a164c02793e48d5b34b412387191e8519ee373849e862316bc2d683108c8b206c2ce463b95262a3454889a720bd16c62d88d79005116762ce863b08060ffc729463b9c9a10147d041afa88a06ba31ac48909162ad2307d09d152503d607a811f06de183c07a834104a2082c1c9460f81ea375c30780f51d623d72307c0f50bb30dbc10588d48b4b11c4253459d9f463eac2008e548aeb323c2468c7e8ac3082c8bc40f5808a03d229dc49f09610fb61f68f9e8977373c1ca43ed990e462a18fc4b11d590a763c1853a830716d40c142239f223e0c2298e90842726ac5428a470e462c520c1cc671f2905a61b89099202505461b893df053903d607a836f02a217fc1b787870ae9054607a815102d20dbc3c3833b0e1e43f418f416986de05442b0821302c6080c457818282a30dbc07a878702a215d42ff415186de03d43c3839506de12ec07a93631c3e0d04091833906564ddc38a81690dca2f640a8822302f6080c188930707da41fc337422386de12ec1118340897703d425d857386de403a25dc16906de03d43c384bb063f41bc78a83970a92080c18f44bb81ea0dbc3c3919301ea0c5425d8d8902d20dbc2b0821702c6316c62e83570ae62d7c56089cf16b22d5c878837b13b5158698d80f4897703d4376831500920f6c12b91af06de2f5425d8e2d1c19149e8c9835689773a1c2008e8a87b718841ed4193817e43020b4c36f01ea1e1c0c9834102d2292a0c9c0f50cc619740c990510e1e4184024838b049a009c1fb438b86de384a0c9c0f50cba198c0c9836f0446228400d83f6844703d43c3816883270dbc70980f4831f08c41a040f586de03d42ff82ed01e904969718cd71976143464640f58326063c0928f15097615bc07a819313da34a40848b29266a28fc66b8cbb095a167207ac19301ea0e2c2b786c481eb0e2c092818f06de19cc33880f50b4a080c111831fa5a205e2111c38b024a19cc338824b0486064c2b782230ac103d630780f4824b064c1c387470249063e1b7838b0a4e176478a831f0ce6063a18fd18906561c3c38a836f063e422a2ecc38b0a4e091c33986d91e2a1fec8d783d50c75149e1b78a4b202635b4123866c87170e2c29343dba5960f6a1c5c50903260e2a2d9c36f0961158619a81150b650c7e351925b008e231c9e6888701524c4a189c6451b91064e0c9836f0bfe064c176c25128f61fea0c9c19305da0dbc3a38f15031d0bb60c98747063e085c62d939306de0bb41a0810923da202418994531f5a41fc59483b10e4e37643a490bb00250c4e18f821703261d1c176939323da316c1b7834102c6084c19c832b0e1e1c5438d887f23460c4c6e3885d16521c9c12b8dd91e4a158480289a6863f0dbc17681930e060dbc3a3854907260e5c3b885d885db064c31a82ed063d060e10b8182863f3c541b7867a85db1ab41258243048e064c3a386710e1a080c1098713063e1904323836f2642007c176937707da02e218fc7130c6a064c3a3870d042e316c111821304061ab4338824b0486091c1b7831f015e4ddc012814b02f20cd42d9471383261d1c386860f0ce11c3678a870c8b4b16941c9470d8d5a064c3a3863501eb19c4125836f048605f419a8c5b044603d42d947038f120e5a36cc2170a92316c362c36f1f2d1ab678a86ac840f081c8d646ad86de18d40c993930cf71d1c0c1463b98b63a8c7d18453093e3eaa31ac1930e8e149a307d365029a37f22ffc341007a057c03480db0ff517661a0812306720cac43f883f0b4a029c044925a8b6719142d5c891204a37222d2c17b02aa20fa2cbc74306b115d6a3d8df28ac338ec72b867b1ca114f606281fe89af012c026834089ab11cc2f644b39f6a3d9433d8fa889633e4472284011f0511d621d8aae83273c540c943758b0615d4517431386de422c35182470626231c937925a83270dbc0c98c5b0a920dd423a8c7118fe1aa42cd8f991f2a480c24085bc88eb0dd42a48c5b0d523e6423a848b1f1d0dd62a48c5b191e33f466c859b1f2a3c2c80584891f1d064e1b78783032641445258d6d0e1e08e4360833b09620dd467b8f991c0a391c63e868b0966317463c8a0d26d6251463b8437048e0dec57f44b388064b7c7c2437586de1e0c0c98a4b20a21c3c19d81091ada1b0480983750d1612cc62e91171f32) (ReplayFast.packedGroup 6 0x22246a2937905d24394404934e91130c543c386a10dee4a8c6a291df1a5121f618a8d1e845f4d8c78a81a32546463445c87a1050a08bc5fb8beb1d7e2fd2117c31526f2351411786ef050a29b41b78e328dcb1b9470a41a3a6c6068a15dc6af057512661e0861881cb126403380e4854301dc03d82a08347007c3a38d29023e068a294c4970b0e14a20cfc19f0a1e4c1225bc75f1c1612dc9aa4869828e0d6a26ac4d50be5107e021841e90bb473472548598d2a3fbc287924490a34f847d748478d164a52143d0b51a6a35741d08286861f0c3c313436986d23ada41fd36113d51ffe85e8ebe8f732f7c8758bc48ef32a1428a8a948edb085c906466b8cb649ea295c58508b9107e161884901520a3a142c285083e12a607a836f0691107ea2a8038850b0a148a6930b06de00e2142d45505090e0e3c293f4865b270c4e293610f710a160d48747034506a600f803883470cb414284a9070603d40d181a9231a22cc44180450026107c2958f1515b5107e1e090028353068c8c688b311061c9c34c8e1503524f44335878915f644cc1f48a1683471c9c95a81a3083e38521c1c9a7070601147d7466b8b0a26d220fc69d15b90e0e3938e150d322142142c7270e9622e42db88b3065a12a41c1841f0cd61c7c3898285086e12144f6893b13d5107e07a841f23110a168f6828527a91c4e34788888cd73ebc4d380f522f61f3c8f9918889532b44a0c87f50d3a1db21c1c127288a3e2a196c383065a12a49a882c1039a20f402a84390cee01545fc8bcf17ba0f042568eaf09a515d62c382dc89530114423432d87060b043ff832d06561c643358055108e03d4694836f1e2a107c6ef91f3021218ac3bc8713180a12a43b8883f128a15d2423c38326a119ae3ff87190e360f4c31587751a5d0e0e335885910ba34a408483830e4e211a42ecf1523d921661c1866b269a2b44960917a90a31a74528466b87061ffc38d8045024e4a5c568934d27a245ea1c1c7ff065a0cac38c8851007203d41b7841f1bbe47cc3158b2907061dc43354851808a00e2423c74b11662c8470a8013080e4ad2422ca1714364d8493e47ffa3121e723f4c66524ed129605384a483b307643f4423384662e5c05782668ff710ec5f447f78d3e19943ff4281850246cc28341d983b231640ec87fa824704540918028854f0be4153478f8d2e1e3a0c6c58b031a1fda41fc4370e462f3a41cc48d19551b1699a86c51c29200e34c8cfe8ffb2fc45fb852b17991fee17c8af88d732e745d186b917491fe612a8be28fab16142bb8a2e8fa7196c8ee441fa50a107a316c23b0529126e18a86a101ea091c24d86651f5a231c31647c784d244ac9d947b396da1f1c5bd46ab87821aaa1c1d1ed16ea0e0a389c7d3154915d666b8cfb0a1632ea254c7790952335c5988cba89531de42ba84a90f661c4c65b43838db21d2445c85b71c2a27bc4f589ed0bf60e0a3dac2430f691f4e3df8b3115391f3e34a869d14a912a65678b2709522c7a3d9c2f90d4e1b4c45287b3256e2d0a3e3c50b17211efe4238ab7154a142c54e47b5972e47ba3cec03926a11e3e17c8da489531a9c2fd84a88ef31a7434a8b2c8e031c045d64737a43e134a38ad2c506a11c4e34b8b3117b90dd61ba8c828e1b1c843fc400589160012381cb0f01022872380c37913e116c62468a40874b04740968029074a16c2257d3671ae906560ca850f0a3631ba1cdc747073612bc287933c8dcb1c0414a46d99f0e143c28c8bd28d8b1ca43968b688cf712346cd463b974615ec5ce43bba8122e8a1a6d04306990e5e1cb83bb15f118d664686b519110eee1cb83ba8c1f162c6ca45ff942e1abc50d45d98782452ca2b45b39b6a4e8c378431f825a0c7a2d8c12d26d116a699c883e87a70f4c9fd4575997a2cc466c45738ebe425229dd201173d12be257837707770de44e442c3a79e0b0a1bac3bb077232d20c5c375194a15e450e406580ca062a270c5a90f9d132e9c08b9c87e31a7471243ed891615d21f5c53f09c21dcc3ac439ba5e22bd213fc2dd04fe1dd48e9920f05f50e5e1bd837714090c7e7e184ca85db0fdc973936e852b1c84810420b92ea260c4cb850b1311080e14a8f3c81eb0dbc07a82ed0bfe03d6101836f01ea082c08f85d909f605ca18cc129047e091468b42039e2a0dbc09d8202861b1d7c37542c1a90627c2109c3351121080e101937501e9080e07a905305820bbc18c836f008a0fc4338912f072e0d0419d82390422475c6ab846f0406091c8598ffd042619c429d420386de084419d846f068219c424f80f5063e3ab4122859d267e13ec1f5817304060c32109c2131cd232144938b5c872f0b041f883190ce2011424f836f01ea0e5c0248335022a0e6c6f390b3063e2e5ca0d8ffd0c8a0fb21cdc36f01ea08fc826802111220fac18684f90a0a45921cbc67106de0ce41cb82110e320e6c237862887e30b0418c836f01ea1d041f883410676463c38c85730caa11fc17286c68ae70dbc1a0833b01ea19cc12582471bce4d7a1f8c2c1063203d41f886010ae6012419a8243048e379c2d8457381ea0dbc19c83f1008a048c1f792e1267e422c00f43f1808a0c643398ead07aa0c6424f85b2872f0ce4a06832b23450c7e8598f1907e90b060228319093e0dbc1608341063e19c489593170736091c1cb91ed150a))) (q (ReplayFast.packedGroup 6 0xa0606e8e3701c23c1c7a684e901c63cfc169805101ae39dc03680bb014e3d3c2e3846d03aa203427b8199033a152c1408ede888738dc7a5840110ea3d1a216c7210d260e221d6c84b0fd6031c2e581ff0602444218cc7f70125068e3bf8ff281fb18ec1d68fc901fa296417c83190e8e1d8c36e81a3116622e411c87970f42115436a43ad86321d1c64e875f01fa15c44e38ca70dba22cc4418a59277610b218cc4431bae47b2102c37125b203d207ec63b040a19148e48571193a1d7c8f683ad0f06428465393dd1f9210b43b18ded0e661aa452c837101ea0c644a292d9098642a47e988d701f919162b88c9d0ebe0eb43c190a1194e4f743228fc8875b110c33d8c9d23da15c43b18ded0c6a4d8c9be9365194e08e411f8119240e0eb47e9467b914a18d4653463b8cf618ea36ed18d088519ee8a691ec8c8b1cfc2b88ded23da294c19483670c8a08e446a46458e7e294c9498329009225d231dd1c906fe18ea2cec73f06ce1d5c49f906c8ab31cec3aa45078a1a41c226bc66701e9131e34a867a8937091c60843dd8dd61dda0b5c0f52462126a0b0c0c51019055e3c2815702c205ac83682c581ea3a7a0b5c2c502c2055c5df416182c217ac0b583dd0dba0b946e0842f08fe0e7c2f587850bd2163c9f3911f0eea131ca0584ed2476503c16343dd82d60b143c285e90eea1bec334876d072b0d949a8416b858a1e142f487750bd605ac1ca876d06720cec0a687850df60bac1ab87850df619a49a843958f0a05ac162870f0652247c1ca935082d705843c284c70dba447c3b6842f10c20e7c26b8b1107b9058616285eb02be0cfc0b5906f0676085c38782ff26a1055e3c284c70bd60ff40b08157067f51ec19f415787fa0f540ab859c867f057c0b5834082c30ff416285eb0a0e49e40b085b924ed0586331816107fa03d42ac41618672058419f464387fa18ac30190fe8a0f0ff416287850bd21dbc26385eb28f6092c2838a130c8a18744eb889907fa03d49a842c58f0a17a43b784c70bd61d1c44782c507fa51ec509859d0496191430e83fd01ea28922cec3fd0c860f542ce42c5858a1db407a42c58f0a17a42c785eb14621dd437d8a33058a15c45688a35164245ea51ac71f0cca4634858919e9467223c11493a4946317ac3c285e90b1e223c0a184c70dba447c51880f510c218d41ea909d06ca088a518d11f0dba17ac3c2888f098e1db4430863514620e7ca074a31885e05ac0af906f007128964eb88990071190e1fe86410cdd0bae32182eb1b85284e00a802121fe1912283c25d0b72055e2ce89d721fe377439e84bf02ae141a46dc59b11b6482226cc72909b128362268e90940700ac05b9134861b02ac18644558ece11524ecc53313b10fae0938a0307d525263c08fcc8f870dcc2998ddd0ed64a4c529832912923f6c3e14a058e7619b2272c37309c9271639d89c48533180432c873b24a60a648444635848e0a122cfcbb9176e18d436086a517621cc42fb8a05177e436c9278fdd0b3e357c3468c751c9e31ea31ac66f0c6a0d947cf463597621cc431a874b1166220c5068c81140e3212506c6b51775282639d865d21f9281e8578a0584725152501c71b20c1280658c82f7155922b6456869f0f0a1bc423d901d214a0e0c82048ad8d3e0ebe8e99265075d01860628060847b199434f823d0c56421c45686f6847b08f412886f693ff0b1487249fd89fa409a4fdd049110a1bc238ac6930e291de6256877893ef1f4c07a49f59b5251f46a449f38f42354a4d9c37b1365277611d8a5e9187083446149db8a0213f411649d98e7a1d6a4ebc6411b69274e3bf866c93a300cc02e92fd018a3c224e7cd4f0459273605388b6909f02a442749cb824e4ff24e4c0791cd2268a434d06f0092090c4348898938b19643ab49c385ee2c524dec24710fd258e4b1906e848309044de8e2090d3180c3a2832f10d200a2120c6a30c0a090431549bd8e2e460c7e142c5858a3dca4ddc6951fad137e2c685391e0a3f0c1e584de936f1e4c0df85be9317457ca3e898a85271a7c33293470526466479348978b2a225a4d5c6970d5e26aa4dac667280126ce34b89ab9bca4a624d4d1ab25be18924d0c6c11a063dea4cace1326fd262e9da817c92f716149de4975a90208fc26249638e7e1dfc3ac81530d85256683589558a8e03d2486c90d1f952526a4790d0924f1a4c9ec491f8efe19a43ab46ab8e42160435549098d260e1247fc6af1c1108162be8581160905060a0820502f50fb61f68cfd0912323a3bcc7211aa9146e3bc850f0a362a1a1d6c75f075912ce2da84b291fb476c1ac48ef816602d436548d5895e3f4a316c69b0c5922be8c491411a51042e085857f246d229601c88a1808a186644782390d32463445988830c320f0439390ed0bf22f2a1a2c37f0689225617788888cff085c1cc42258cfe08946e2441f883e472a449d1630e9d134e1e084d2911f51540d180389073020421d8e9a869f16041a7480982120a8a260c025098114a63c2852888a3091c948433386661142086c71b02190e6634583988ffb1a4c9b546b1a2e24e62203c0cd0d6104c63008130845f277c70341a3a54608bc14288091a0246344598727034601141b78d29231204241958f1523da223ca2982ef0ffa4a549a284071071223e20f925a91130dbc75b48098346) (q (ReplayFast.packedGroup 6 0x13e47a984c309d2033c7a384431cee034c78380d5085238dc07d80e10176140ca0f8ec7262e074415e44f98006000426184e9088639dc0698f0701aa3cfc07d82d321ce13de2818ec6875b000402881d310e60eb2279c7ab088a454a261c0cf1e8e02ac1cf83f30923104c7a840cf84023d342148e37088639dc0698f0701423d2c2e580d51e7e03844e887ab0f5e11142a780cf013e0e3429e444381f602847a5844d1e92114c9358f46887f02842298f4a81ef03dc75a442981423d2c0688e770852114c7a3442981f602ac6e6839f082a0fcc4fe8f50865f053c76343139dbe4e5c7a44305871a21cc1c98950840303ec0558dcd1ea213d420e83131af903ee0508f4b015637347a780fb0b8a3d347a8841d04020c4c1fc4201883a13e42798e8e826b053476341338f4a4e9a07dc0fb026a3d241d382011cee035409942019e9e03ec09a8f49074e080471b80db026704cc79f4201826a3d241828f3f01be0802182c3a702670b4c0994201826a3d2404e80a11e96119407080bb0156373478382010f4a1eac3d7886f088a153c2488453206a3d1c2a585a709d21acc1fd88c91ea619247a6856526a6067476f420181c24e9a09ac0a11e9611342258e771e8e035479f82d301c503ee0508f4b1e9e119402f8e7701a203540698f3f019e38dc78380a11e96038405d8051109a212c8a3881f00020172067c0e101423d2c05d8491019e019e3668f531ea21904364405f81423d2c7a78465017602ac036805f1d8e014c0ef87c50aaa114c2268f471e9240d42a585a709d213ac4648f4c80bf01b40508f4b1e9e02ec05580a9014a019c78380d9040238dc79f80510dc2017a071c1351ea5017e01680e101423d2c05d87a51096017c067931508a63d4ca0f8f4680cf01b40508f4b1e9e038c27480fb103e019c2268f4880cf014471b806704ad03ee07080a11e9602ec3d28453089a3d1c7a48257082a4e3471b40e39e9e075403680a11e96119405d80e303e2038405080511c6e019c4b7897109f617aa070c0a11e9602ac6e683fd01c23d3420283ff1c6e3d1c7a880db01a203641cf941f1e7e39dc78383f31ea6172c27482d301f63d3c19781d5204e0c1427f80531d8d03ee0508f4b01c23d342028e3701b63cfc7a883ff1e8e507c7a982d308ce0ff4055839f07e613a406c8f070b96034473b806d0176029c41a8ec700a6074407d880d089a3ad407b8f48865f02847a580e11e9a0ffc7a384051c6e01041cf80a5065e036478385cb01b617ac1c983ba81c303847a8430581423d2c232806d0176038e27b844d0a9640d47a440e187fa02847a580ab01c2507c32084431aae034471640e181c2038a07dc1a710c64c02073c77b1ea5038e52d8f5281c302847a583fd227e4ee47a380d788963d22050c0a11ea6038c79f80dd1c6e035c73b80e110524c5401680bb00ba0ff4a0f8641060a3d1a070c0a11ea6037471b80e11e0e035c73b80e31e7e03ec1fe81911e9a039c75a82131e8e3d4432083059aae0a062278f488427136c1cf92e083e7275c7a8419188063d1c09ad41f1ea103ee0708f0703a61e9c89480dd1c6e038478380d71cee038c79f80a901f63ad40d390d7118a46c41828f1e81f704d407d40f78332067476f80f721d104d61d380a10267456c7a940fb81ae39dc7a480fb081e07ca07dc0a11ea63734099802501f203ec6f841339e9204cc3d5844501423d4c06e8e3701c23c1c06b8e7701c63cfc0538213026a17049cf91591dbe06640c8844f1156440c7a34213a62a507c0f9c44f1e8d04d67a680a11ea6037407081351e9a3c1c0bd8a890a06171c7a741359b6a275c5d8864d0eb62a242898a92826704cc7a4821303e504ce0718f3f01ae39dc0708f0701ba38dc0508f5303a6039c75a841702a63b1c3d3843f0f4a438c01680ab014a37341d382571aae43fc81684e909e6192498b813301f2003483481351e3d084e0708f070176037471b87a500a236fc07182d11e7d039e3d39129034e435c46291b11e3e0a449928f3a814302847a680e703e73d3c2eb84f51e15039e0718f3f05a6037471b805101ae39dc016806d01c23c1c05d846d03aa47943c891290fd643840738eb5034e231417b81f881cf038478381d501ae39dc03680dd08da02ec0718f3f05a602847a68f510852130c0528dcd0092054c76381f309d213cc27c90e7045a039c109802883e73734a1593a307520cd431e40a185023d1c0718f3f05a6037471b805101ae39dc016806d01c23c1c05d840305b21e940508f4f08da07543c840a18176038c06e80d71cee038478382811e8e38dc016840305b202843d391291e7e02a40f98edf033a46c404183059e760a444a041f38f4a038c79f80dd1c6e014406b8e7700da0384783887308d640bc7a440a18f5a1e7c3d39129228e3cfc1698e3700a238cc78f90d701420a7c75a844f033206741828f491dbe07cc07b8d9f22a211b47a744c380da38dc0168e3321c10a060718f3f05a6037471b80d71cee00b403680e11e0e02ec05580a51b9a103c1cf9103205a13a4140913f09f613cc7a78ec708da075487090e71c66039c1168d908503440c20780ab073e40b40718f3f05a6037471b80d71cee00b403680e11e0e373414088351d8e130c23592651e91130e0e884e9073e02ec05290e121ce38cc07389db1b21) (ReplayFast.packedGroup 6 0x3b7c076881501df066402f40cf80be06e406740e59e96036c7a7846501a23d342e2814d1d8e13ac07281df1dbe4aac2a585a702be21c471b914725f9039606d8f4f01a23d347a5814d1d8e079481587ab25fa038e0af8e3681b7036c783815f01a2036c783814d1d8e3d2c71b92fd0f4a438c0e88edf273a13a407140db81b63b1c0f6847d0a0616f206fce770006212206dc00f01b638dc2108f5081b704bc06881f101ab015c0bd40d1801e10747a840679082503202fc00308a6212473b400f80ce035400780d11e8e000c4248e7708a6036c7a5400f80ce003c0688f4701be3d2c067805f033207c40018dcd0372070476f80e500de073c5de8167019a000c71b805100664bf49a487a50f560e1c22281fb090e1e4416582f506463cfa072c86d07bd037e001881c81b7000c22792a5109e43d47a4400f80ce03447a381270a92058c0b38f071c6e003c36680db00ce03447a3800300be037a06dc033018a000c02e87af0a9e037c27a87c11e9d003e0688f4700ce049c0b38e370066058c78380c502a63b1c2a484e90a1203f408480db00ba1e943d390e3088251343dd800f01de027430683c509a2127c33b8f4b11761d341f640db80ce03447a3800300be16947a5409d8ce63d42033c12700ce3d3462d80f521a2044a033c0d11e8e000c033809d01b63d2c11880e388963d2423c92f5267216f204ec0670e8e3d340688f47000613a46ee877f0f06402c7a583ff013a38dc97e87a50f56438c249851f0b96140c7838ec703ce4e7410c81b51dbd019e3a3800301c6377439e877f00ce03061188e3680cf3d3c7a680670b8a127c7a540679e9a3d3c27480d11e8e00cc20180e51e0e147c0a6885f1d8e0304871806681cb171c2a882d881c703447a3800304ae3d24070c44b01bf20747a540db88e62e1c97a81ed1e1903560b18f0681a3012c093881a8177500c0bd40a189d213ac1f9847d1e9d0276001823080cf4e749558ede80bf10040b38e36806f057c783402d82b23b1a001c05f1cee034471b805101aa3cfc01b8f4f00ce3c1c0ea80a11e96172401684650006038405d80a701b63cec04e82b51c6601843d287ab0f5e11142a78d9503fe1f0476f82f503b5036e02881d50b92119403882cd276252442038445228e07fc1808060813b000c054809c80bf02847a584531e8e00b40508f4b0156113402f409d846a0a22033c0a7015202ac4658e77005a02847a58453089a3d1c02fd0411e9100b6001854b005a017c76f80671cee068475a819d1e0e037c06c80370e360b743b9857522161c3c0a6833502c638cc7a6936f0eb21efa033c03700061c6c2a5805f05ba1dd476f802d0332034c783819b1d6a4ed419a832b083d017e001802d03322732016c0a11e9600dc7a7846501c202ec06d8e7700ce3c1c06c80df1c6e3cfc02f85c51e9a02740ac8ec7005a4e6c0718ede805b00b4028806d0fba1f7c8a387b7101e4d5c178808281c7037c79f80d91c6e038407187bc813b00dc0f08f4e80bf036c73b803701ca027402f40e581423d2c01b8f4f08ca036c73b80671e0e036406f8f3f05a20392033c0371e9e07540508f4b0b9202ec0fd80371e9e02847a580e10fe6153c3e0877b00cd036e0508f4b006e3d3c23280e10176034406a80d31c6e3cfc78380510b920e4c1c682d103fa1fac18286e10be2258201bc0e101423d2c07d8f0703a600dc7a380f91c6e00cc07f80f71cee03ec78380db1dbe066c75a8043000600dc7a380a11e9602942258f49074e4cfa06dc0371e8e028406d80031e96040c8a880d681ef00dc7a380a101f63c1c7a580a701ee035a06dc0371e8e02847a580db033200dc7a380fb1e0e074c07080a11e9638dc01980ff88a64d2473b80d5071a3cfa07cc0370271036e06880cf88a639da01bc037227e3d3201bc0cf1c6e034473b800301f63c1c05380370332067445b8ede806f033c71b80db073e00da06dc0a11e9603ec78381d30b96033c71b80d11cee036c79f8189117d00de0688e7700061c3c38d80a51b9a00dc01a8f1f1d6a03e497d40cf81f6015c067913f02f503de0d380f6819f000c06780a701fe0ca40a540fb81f63d1c05580a9014e232c73b80a11e9611349358f488313000c0548291053e0a5c78f8f3b04560a2207dc0ab0152029c46580fa81c7000c387871b01520a4414b80e2819f000c0508f4b09d2033c7a381891c6e4bf43d287ab21c6111427a85031e9a3b1c9ce8edf243207740818eb503263c1c0e8d2ab0ac6035a0c9c5cb22b2112c0cc91511e91062606781399e8e034407dc43f1ced038e3588f3a819f02847a580cf08ce038a067c0ab0152029407d8e77019e3c1c06c8db91e7e0b4407281dd09ed039671b805100da038405d87910265033e0f880cf1c6e036c1c980e509ea3d32072c0cf1c6e036c79f838d05a2074c07d8e7701c202847a585cb00da064c4af80e5129d033e0e980fb1cee01b427480e101423d2c05d8051005a13d47a685cb019e0b643d287ab21c61e44222837d273e456409c8edf0332230476340fb81c202847a580bb01a203540698e371e7e3c1c1c681d309ea3d340c483ad019f172c7f182d8800703840508f4b017603ec1008f4d085238dc2218e7701aa034c79f8f070b96130c067800309e60b62067cdcd08ce118c7a98f4909fa140480f40038006))))) (q (q (q (ReplayFast.packedGroup 6 0x19c14880831ced00ee01782d92292456201ac00f1d6a06640d391271ced00360f891d11e92003c75a8f4f00863d34006846308d63d2c7a98035007638dc01782d90f4a438c0258f47081e20d41cf8ec701424c02025c1f11e9e010c8e88f49001a118c7a5846b1ea600d40078eb5007638dc01782d90f5611143d28807013e1184001844f086a10cc73b935b00ea3b7c0f582210172459c79d808f1e7e066410f91eb1e3d00ee7a7804323a23d2400684631e9611ac7a9841b0076140c0f9403b801e39ba01ac00f07fa3d444eb850302ed00360068f5300863d3401d81911c6e0ff47a78f5101f6275c73b84e90a0600d4763403b801a3d4c0e980431e9a3d3c8e88f4900e6003c75a8003007638dc01780c505b2039c3d387ab05a20b5c89484451e7e088402f804b03d639dc2e58edf05623d2c0cd915526763d1a01dc00d1ea6010c7a781f1001e000c05f80cb00760b5c07c82208197010c7a781f123a23d2400780cb1e96039479540cb80a63b1c2818f4d001e3ad49ac841b104e3d1c82e84cd12d502fe7a7804303e2003c06680bf01963d2c73b8f3f00ea459c07cc1ed02ed00ee0068f5303a6010c7a691d11e9201cc00191e50f2244a43f5805f1cee00ec3ec81d323a23d2403991e522521e443f5805f1cee209407c8f4a80bf074c0078eb5034e02ec462805f03f20a4479f83870641039e0288138801b039c73b80bb001e00347a380431e9e07c49ac817681cf00347a380431e9e07c40018dcd026a0ff40738f4b08e6044c99d413585be074c8e88f4900e6003c75a81351c6e014401780c50273425c16c4135801a3d1c0218f4f03e2003c0724113a896176c25041038332231a072c41501c9003616f81d300863d348e88f4900e6003c75a83b1099a00cc71b800d089e39dc07d844b0dde3d2c1ec841b12d503fe2278e7681f70ff48ab400da3a23d2403980431e9a074c16f80331c6e003406680bf1e9639dc07cd0851ea100368e88f4900e6074c16f80331c6e003c75a910f23ca23343ca911b0fd6113c73b803b0dde46940cc829100be202c79f800d1b760a0c79d403380a2100c06290970065039e7a6800f07fa0ffc7a380e5906a05da021c0431e9d038e8ab8e768087000c07184f50085038e23e85d7082e128206fc65d0345035e37790f3234900b60078eb501d200b206ac01b05f5027671b809d1e3e000c36686ed0db63cfc7198f53018e0b4c9c787ad0f3e44641838e770522372a04ec42300063734310809d092a1e1437180d50eed0276310804d001e108c1ea93e910323f0c827809c81ab12842c683d481a3000c1a940bb9e96114c7a3844d01763d22060c00f1d6a13a427d825b1d8d02ee1d091ce806b003c75a80e9034e00d44089300811f0b9479f805f81961ada021c043073e124402ec3f308fa3d3c92880e6808f11341eb80471ced012e0078eb503da079c0f58ec71e0e3b7c0cd86de80873d1c01bcf4b08960392007c00f00be3b1c0258f4700863d340a78e3708060172007c003006e003c4248e770f56111402f8ec70b820534783939f11823b7a02fc11500963d1c0218f4d0006017c1fe84030181017e097808f017638dc01e804b1e8e00dc00180690836017a05dc04301a9023e0258f47006e003c0478f4f0bba017e02f8f4a811f023c76f80431e9a079481587ab01c6017601b805c811f22a40478043025e003c00185eb02f600f43e6408f825e012c7a38043006e000c8a88f49011e05ec01e806908360182047c04b1e8e003c2ee806188963d2a019c03305b1012e02584dd073e1244970405da74e037a025c05d1e96103c238804b001e000c6e690df0fe2128a02ec05d1cee0e7c0218037001e11347a48477206a3d4420984e107e5010e021806100ba39dc140800f008614b412b406184263d1a02ec003006e2122021c543001d00de0308f4700863d2c01b903501ad00de0308f4700863d2c01b8e77037a3c1c0dc8edf039e003c2e08199019a07ec3f7914725fa38dc3f690d30a964e6c197404380c23d1c01b8e77037a3c1c0dc8edf039e003c2c781990b82000c6e680431c6e00cc06281fb0fde451c02e8f5107fa1ba46d94043806e39dc021800f00063734238841b011643cc2514061806e39dc021800f000603ec001806106a638da030c0371cee06f478381b91dbe073c00785c103323d2c06681fb0fde451c2c780031b9a015c05d806110423c7c3ed8d131a76210498b8413011d02ee1cf8f4b07fa10147a684db25c100de00781990b8203bc7a380371c6e02ec78380f91dbe01dc07f8f4b01a20ff4202839f1e9a2e5457e40d1817a4e9c06887ab1e9e111432940ff81de3d1c025800f000603ee207910308e23f1486f8093094503e605d807d001e163c0e340bb806e03bc7a3804b0332003c0da8edf026a075c05d85dd0bce3d3c7a681e50fa2434c9cd854b0aa63fb47a440bb81763d2c71b87a5089a4e9c7a483fd080a0e847a6832504ad02ee03f8d9c806f00dc07c800f01de3d1c001816703e217ac20a8835017503e60778f470006059c212814f02be02ea07bcf5305a63cfa077c44f01cb47447a440cf859602e2007c0cf001e036e20c8f5081a34e9c3d58445089a4e7c18940cf819e3d1c248800e819f03447a68f4b01b63d3c0728f07019e3b1c0a78e3701de5172067c0cd019e) (ReplayFast.packedGroup 6 0x180435f91f50de10316352869f0f0a1bdc2e9869f0f0a1bdc24a83dc80f70314067807b01830d943ce407b818a01ec34f80cd0c421e1406085e30bc217540ab86f70b1e050c2c38247037e44d471440c5818a01ea060c07b0cae19943f88d57005501ee34f878500f617843bb88ad005501ee34f8785018217742ea8b090df61bc403d802b0dad030634f80c101c1038e48588e7134620e44c940e18f0a055c37840db9f1a1fec60140d7a3aa3e347cb8f9b1df2067c2a9892f09bd033e33180cf0bce03461b99032819f1a7c33180d10c4a1e148fc80d7019e4f8c584815681af00ac23d93a881a3198c3c287110e161d54067c5e124b103360668ac50cc61e1438590f8818f22147fa80c6819b0a1410b945526a1032e96f91ab0c55031e1d5862a818b199407a40c18d3e0e0c3c284950bc60f72057c0af01621b2a05fc5850d3a0d4205ec285177d02ee3fb80f481430a149a8409f8cc64bb201dc22905120b848b5402f805e00ea04ec7310b3612b428587231f962cc47ac84390cea074c066867908ce0b7c3cd84ee812b1c8481184391c0208e433b8ef6811f14d41e7812d063e009c11f90c481070954001407f8e7e4a1a03bc77f1bb9019e180869325e62004030d36704ed017e3e3800280bb135c0a84053a19a0b9c026881a80a31a2c453404b8bee18b2021c387195225dc4bc8cad0d261abc0258043195e481c8db918d24ae13640f088b9059e09bc586404b96262a62021c04304724d8c1b88b650f8e490c00140438f0632a43fe8d7506d6490c5b2400f8076003c09d88690086000c1a1800f09d201dc03c806b00ea01ec7488e451ec23e3477c80bd05aa05140238ecf1f3e075c076913c808f02c405783e90d95010e1f4803b001e44ac6e180af027621a201dc00f006a1fa49f592790d3e0f44021803b008e503418781470465011e021803527d6181493c87e9001e011c71a932f0de9011e02193f9050a00d493c8bff27d61c4438b800f04d6011c05780b113461b2c35a8f56808f00d493c93eb0e2e1c44135803b0fd20f443858719172e051c1b0403b87ca00ec01a92790f0e1fa434f8ff523e100ee0078043006a4fac302927904d238d4a0687e90d3e0f441e4803b0e324a9c29884ed0e4a1e4c5cb81230722476201dc4970f0a00ea021c28527f229d201dcd0d08fe47c201ad3f9006a0a1453a403587d200d201bd3550fc100d601a93f9007500d600780350d8200da01ac035001e0c748598ffd043a3d5a01bcf7b1cb209d479b4035a7f20a14007908d20f63d0c35183b107a20f343008bff1dba00d401b8451058500de03e926d04fa0ac471a8ab915762a743408581113a18cc22e845f086211d424688ab156d00d6351908d2395003e9fc800f050a00d401b807900ea010c35182c6808701d403c8de70536242a01bc00f006e010c1e883c902ca516a021c00f006e0594a2c4037801e10548038628806b003c20a87e8801f4fe400780eb048e43440d4894c801f003c017c3e11fcd00b61b7801c801f003c01f801d804a00740119376801f0d9420d83e507d24fe4007869f23e21e1c3ce400f848e0fa49fc836f063a00e40ec89a0801b2d2461e92b7187d000e001800d09223d1a006c00323a23d2422580db1e95000e01a8e37001a3c1c8e88f4900e6003c75a8003005a3d1c01784e9006e3d3c2348047080610047a88f4d1e9613ec23885e71d8e129c07481df00861bb46c980c71e7d011e01b8f4f005e00b47a380351c6e00347838047018240ac3d592fd06be3d2a023c02f005a3d1c01a800d1e0e47447a4800f1d6a000c7a68d23099a05e4282844f1cee03844a4820d18ca050c4474037805e00d4007850309ea05e2017c0371e9600bc1f9801b005a3d1c8e88f4900063734227805f1ced00de8e88f49005a3caa017c02d1e8e47447a4847100c100b61cf802d09d20172016c02d006e3d2c8e88f49073e00bc82d8046805b00dc7a58f51283e3d4c1cf80351c6e003478391d11e920fcc5d8847d080a3d3c7a6802d02b23b1c0ef82df1b3100ee1428d02806f3d4401a800308e2207404e84a2806b03447a391d11e9201848438f47083603bc071403390760254088402f801a3c1c8e88f4908963d1c22693e71ced003600680331e96172406680bb1cee00dc7a38003118e066401a859503e247447a4800f1d6a0e7c02384c90b222e0c0e290a31d8e043c0178208806f00cc01b403580663d2c8e88f491e560ff401980bb1cee00347a585c903aa003c75a8003082a38dc081803a806700cc20b80351e8e47447a480ff0066012c8e88f49001a11a40ea80730006373403384fb01823b1c815805300a2203a033c8270036017e238805f103a128c689808880bf512c3f3405b8bca1ddc253877f0a9101460628208806747447a48073006a3d1c006846903aa012c7a680331c6e106c7a691d11e92003401a8f4700e611a40ea804b006638dc0018dcd08e2113c40e84a301ae39da025c0031ea211c48c280438dda1b6c07b403583e2003c01a908702e500d601a90871c6e010c76f807703d201440258f4c80a301448e88f49001a11a40ea80730006171c23880cf02c1012e27d9102808738dc062800f1d6a00bc028803523a23d24006846903aa01cc2a9805b25d21f7c03f87b7101e1fac16581f9070e0bcc79f887723ea)) (q (ReplayFast.packedGroup 6 0x369a002c05117e6015c5f8800501fa031c07a8285048e2b6c10d8f6280af29ac0288bf3000a45845da80af17da1ca43a488b110b622e42db856d100a22cc429807b01fa2f144988933013e2f4c2a48e5d0a0e40e427883b5077e03a40ef805900ae09e4205827b059e094c2328d5080af2ce4097810900ae3c8202cc255235209e413b863905a611b402c85fd2195027e5da9375013d02be002805117e6458407e8bc5018e24d491783b10e9e4ca44598bd310a61ee407a875f1d0a0eea028c0c700a2198c05a8bed1ad602ba05ac62f018e0144331877f0d3e48b42d9405181762fb405a80bd01ea2e8c10d805117dd02f60b48a6b17e22b6c17c831d06e63dba05dcbf114d602d456d82f9018e1cec32c80bb017a0c741b68f6e818b19648ee40b581962fc45358301070e01ec5da8373016a3ca41d9848b1e5d02d612380c6810b0dcc985407b8472515403d4051800a2f1439180fd018e198c5358bf106021a9c0284005800a2fcc05a807b018e03d431a8ba315b6453404289e6800b0014063877f0cc61a7c43d91991ad602e406240cb81ea2e8a05ac0b517e6139405a8bf30a12032c062800597e22ed40938373093e0012065cd6d077502d62848bb50a2a2f4c7c580c7096a24d43b780b501962b2205ac0c7050a02d412180cc816b162482d84b5004a04c408b813f05da00943b781070e3a424c05a902c819b24d45658e668197049c1e984e2818f2fac39080f51746031c5f9918d116a01ec8a689e706f24f4434c8350818f03d41dd873f01822ed45f58bc501fa0d9c07a8ba3126a45344f38379018e2f4c286896312122fc2063c367291a1f0c4e989d8818b03145f58bed167214fc53580c70cd22ed47a2888106e6159c18585cd17a5031e1b987d6818b1dfc331869f066621ec4d440c186e60faa057c77f04ba1a7c9178411073e02e443d80ae817b1cec1dd80bb92aa414205cc2991c7d02be34f8052813f0ff403dc0f50775016e08e812d0f6a3422023c5f90e19010632c8558807f10f46a5878d09060e3c0f8938280231a7c1c18010802b198c9f9401180f6004400a803f0dda17ac32b809f0d3e14b41fc80b701560104065403f808e027c00a86571aae00fc03d869f0f0a1bdc9d180c7110a187425f802b0bca016c19b81750a0a208a02dc17d02f60cd4a084047813e0054008807b0db6275c29685ea808303d48474015813e00542a2804101ea0302020cb11002a027c02080470a721a7c384870f074636343c2805b208602bc43093f080b7027c00a80410e121a7c29c852d0f0a1bc42ef8495093a016a023c0150a721514296809f0d3e01043858625015e00e49678c9b07621424049849b072e497c02340af813e03d2020c0150a72027c34f80410c4a40dc05780b907ae0084313926f1a8600aca1140af8d3e010400a8539013e350c31383a30a5a00fc03d802b0e3a0cd40b9869f0c4a40dc3c2849b06524fc40aa814a802b1a7c00a80ae8173338431340158036005400c824b024637d431340af813e1a7c3c2801100f617b42c6858f0bd60ebc01f80410c4a49bc06880af01ea00e41b281412126035a057c09f01ea4d4434f801100f617ac1d7836501b5010604f87850d3e180c30089fa807f027c008807b0d3e1e14057803f0c4e49dc38887190e160104443858d272100fe057809f0d3e1e14128803f0df6127403440af813e1a7c32b80af018609441a640af8f0a02bc36d882b047a00f46fa40af802201ec2f5816702e20d0204fc01100f64832023cd3d179d004602380110cae19946be4011808e004434f8785013e02bc34f8785016a02e405d91dd23e102ee223802b00f602bc87280ee817302bc34f87850de6477447740af815e011c4db87f70172195c6be40b9808e02bc4db869f0f0a1bcc37d84810ba60f72057c78500f645e204fcef11c464062023c011008e0c4405d4047817a004402387850172031404f85ad0d3e111c05791f127e64cdc06687d50f0a01ec07c809f24be16b434f91f127e60e5c5ff8595179e1cbc9fb40bd8f0a02e434f86f7088e004405785ad013e47c433280cf017a199434f85b90c85033e2d68447002202bc3c280b90d3e027c8f885af0c3a111c01580cf0f3902e6223869f0056176a057c741245e180493c86570d3e00ac1f480af1c2e466413640af809a0fbc1eb40478b5a16bc34f8785062e011c24e834d0cae1bea023c09f0b5a16bc18b83190d3e1e1405c8f7307ba0ba42e986f6802337dc22380e1013e011c07a8093002a029403480c50d3e1e1439280e3015e004437986f70ba61ba2071c0750042005432b922f0056038c1eb8f750071011e34f8665008e3432070c0b1015a16fa062c0c50d4a111c34f878501c21bcc37b85d300561ba2070c6a501c203d49f740e5933e1ad44d140c5818a03ec2d685af062e1a9407280ed01c2024c04680e70f0a1a7c07b86f10cae111c43a8e2881f71a943c2869f01ee1bc432b80e11af9039e35280c5019a039407380ed072903e62c685210be503de06280e50ba61b9a077c5d30f0a42843c940ed8cc647e463586e681cf1a9407080f481cb111c01540cd81c2111c01580cc81c31a7c3328d0c819b0a14123828501ea06fc01c8793019a1874067c8990b7d03363c280f5007203343c982850d3e1bc42eb8e2309823d6a066c69f0cae) (q (ReplayFast.packedGroup 6 0x41ba083c8a51ce2042c452936326ca08e4084812501fa041c34d8727231a3f74459870510a61b64268914d13c10496148860d114a042c08bc32926c60d8c9bf90768217042c1bb860d0e4e1ae2085c72701fa1a6c70a4107914a1a6c083837b0472042c8bd410783320dec34d82910c1a1b9408b80fd008a041a08bc8a506f61a6c372810b930a03f2083c37b0d36229437292071e3246342bf80fd0d3622cc45e88830f1a18442fa810b020e48cc08b8c44820f041c8e1410b81fa042c5598117a44a12da07dc6af1255038673880e081e7020c850852481c303ec9a84083896a4dcc7c58083078e12d4925877509ba092499140839ce2020c07083c7079a12d492580f3045a0fa41f2860b28c503ce82d8523050e03cc09f8117237e424c0f1841502e903ce73880e1078e12d49258ffe81cb1a8418a89fe81c30f341d88523015a382c07983e901ca0384108803881cb12d485c92ac81c31cf4072899d1326093c4d140838ebe1dbc89c9247005501e603a80791d8a23ea021c3710f061d74021866901e9010e78a8125149608e4070878300861ff43ae80f50cce0a7483587c71bba04bc0418aa2825f0494525823901c21e0c02187fd0eba03d4333829d20d61f1c0978045026a04c40418a9a826b020c5584125949608e4070878300861ff4357875d01ea199c6ee906b16e63c545c4928d11b21e8490b40439496010c02281250f061d7407a8f150cce33ca092c1350f061d746ee85c101ea199c65982370249010e02280e10bee08e43c18759035604e407085f7026a04bc14e8f15008602fe25680be8273170407e8699052904d60708783053a37748358b790f8e020c53940e181c20a745e487830eb21c3c82a40e181c21e0c6ee829d0eba03d43348cd30cce332c349812f0b020f0415180cf19a1038609787830eba0a7425680f5149619a43338239026a33fc40180e0826b0a7409a87830eba03d4333812f02623c546774135825e292c11c84ad0d2603861e092af01c104c66bd885310f215ec285859b1ac6173a097c7830eb21c3c8bf412b8a163e52092c50b0af61e0c1b887590e1e0cec0848d8081f72294a0e40af824a03ec2878bcb015e223c11c80fb0e5636ba057c0af02560dbc688888f0472222417780fb0a1e033438f8cb1142a04bc58a93c9199d02be07d872b0a1e033438f8039229a1d2c45980af063632c450a837927b502be01c8365028203ec2878039229a02bc6118a1906f21a6457340fb826200e41948139026a325c8c680fb116504d609c8131026a00e20a0c5f90d1a2c0c8b94139826200e48a680cd0e3e0c6c6668a21231a0de49ed88b282633c5409540cd819a04ac0088859015e18d478a839b22f504be3c4867e819b0334095c6d9024b049c0228fe1007103a68a68038815f02bc0748121a29a3ac401c40cd8a120332074c0e927aa049407480af0a1204843958a2b1b560ec40938a82824303a409081250bf222943b18985047245ca092c0e9024a16142bb8a1e824b03a4057850f0a2a16142bb8a0b144e272c5084121944615e466040e98a121d1c07481211a360492090c763024217e48b98239111d048607480af01ea048428d8f23025603dc008819481d302bc09b80af0ebe04c493e8f1b0022286c35480e9231a04bc45c8a170b6e17ec86140e98022286c2b88039222a234c0748fae825f18042b8874321b61654150812f0046005c19884c4826b46344598883140d04c63b1888f24fa08e48c040e981d20d3a097c12f0cb62112097ca1b24fa04bc3008844825f3c74428834e815f02bc1c080fd0243142468d40af81fa14249b680af0afa03f47d2925d19ba1c9c1d88dab247102be1c0812f01fa15c4284885d20b2048425584e70262147405741318e4e0ec46d580fd0a121c7c4ef87671fca336a097c5c3000904b65318bbd05f24a8208ec2470671044e1028659250104461b98e38821f1d845028948820f0ddc34d879713724bca081c57125c903fe2c092ea81f71a6444185810782202485f40cb8602032a07cc23f059103de1808846802b00542284053a45e104402940ef8a163472076c869067103368a680cc81d31cb43c740e788e24612071c3cd048103862c084d281b737dc0d440d7834a03f2068c3a708ee46d43e540cf8d162512066c58f0785032e34a88de818f092c3da40bf8b02176205ec04d07b502ee3c08fc50ec215147e793830bda16a4215882b1e1a005c0f6814a81730dcc52440af8a262ec2029c6590d3e48bc05c83cb00a501461b38962803b39745e24005800a01445d180af17e600745f588a526ca4d8c8c68109047222cc44180bb232a01145e280fd0f460fa45e940bb80a22e8c0578bf3003a2fac452936326ca0d8c3c3807b932a149a00ec0af17e60a14125807b15b601445d18a6b000a24d41b7801d0f6a2fc49f08bee816b0dec05f40af80a22e8c1028bed06e229ac4ac8b39013f1f1c041407b800a1a8c31a824717e6199c2288059a11a015e20f86ac80a350245358387000a01445f9918d116622f43cb878d00ae2fac142863504722b6c10d82f723861a748bd82ad01fa06b47d289e680af01445f9918d1166220ca2a8239215e2fba028c00506ce014452982391c722fac00283670e7e247c5f88329095e2fb2028ca6b000a0d9c39f891f17e20c041c383490cce) (ReplayFast.packedGroup 6 0x44528939000218d445990a900e601c43418001114a22cc3cb8999120e1a5c000828511e608e40044007923a22cc44180070d26002c0a1806b00de01cc036937d06c60ca49b19365047e08e46bf8611127a17d43a1871d00523bcc74481b9021900a63a192f7023600a2005c60d00de01b4038937d06c64d8c9b2910d1cf63b8481481b92121001e45987970002002c31a9363047200cc003890680671a5c00488ea8017001c4cc400980da01c41534007800201cc038891b2319000609a891d000223e4003803306fe23a2003c00706f201bc036807105ee002400582a90ec606c431888332385002600381f7000a252c004823900831e042a280b88017061c41891c28013001c17b837900da01c415288170c62244c019894b00120dcc1bf806d122a246400880df0016245a004c2f712960dcc00081350d9a0c74004806d1d0247ec79440338002252c004813500de1cfc01986cd05fa0c741b383291dde23041ad4033806608e4529894a8067001c1bc894b001201b4038803314e60bdc15288170c623f3c472403392961cfc003837900da01c41b383291ad647fc49e80330d3617dc95d8610806701b403888f105ee0a9440987a900c1002e49e85f721050006019800512961e04003800b00de01cc038808b113a19f404c8001008215e4467855f01220de4347886a8123252c3c08009027204d44ab809112b50106005813500e601c44ae898d06f216148ae40018016001c4a587810116227433e80990c66227c3838613026a0044020895d00022642020c0110016001c4a587810116227433e80992152228c2b48009027204d4035806f00e615e4467855f0aba1bfc04b858d0a6e038c07980411762251c15d893c812f255c4c083790d160e22045c94b0f02002c037807300e2022c04c86830d0e025c49e80110082264429b88cf130102660378073131e15e4467855f0ab625fc75c8986812f01bc03980710d062384343899b131a24f4467873b0cba40fc4be408b929601cc038867d0116025c34186871336282449e4097801604d44b4898f13320de42bc87210d3210e2045c943129601cc0388687011502462c680f2806700cc003408b818a24f2019c135123a002c48981490fc5002e4a1800b000e04d44a38033123a15fc34780908067393c002400b80e601c44a18683113e227430987070c66001c000808a800f002446e40018d16002c003800100de01cc036807106f216142958d5308b645740d9848b00660f12048c07300e20de448987e50e0e184c048408b826a002447185850d1e252c09c807300da01c434186a9025e22744b086330f02161c1ce845b08ba42844ad8483091625cc4b287310bd217e444b4009929604d4073814106ce0504004806f00e601b4744808b1de500260a080970012429c39f90fb00d601bc036929302320d9c1948a531cca40ec7f39064812f247400490a7027e01bc038836d1dc1024634286fd0879022e0dc92928013022c00481b901224a4c4874009801202440a6890e81230dfc48e4009811600248b881470aca05546e3408b8012022c145828d016e450a045c06f00e23bac045807100de1dec776408b80de01c4775800908f6398c037807128723b9c00285c91db2034c06a808a801301cc0a8806d020a00240ac8e9c8013055c094810502a20024274807300da056c8518e6100e239f40788091013601cc036862f0ca20b6c73c4009820a01b4039815102b604a48518e61029e3a6449484eb1d2e00242a38db4801301b40398009000e025c04c862f0ca239e41a5888d04bd05660a7877b1d31055e0828151029e11fc039806d1d321dec74e41558e7a1cec1fd4151825240d20a7c129020a053c0f5903502b5053e094919c829b01b4038836d1cf504a63af858b27ba04a2082c14d0d424dc408290fb0efe1ce4002892d123a0dfc492890f18e61cfc17f8920829b053408280050b16053c4a3848d00de01c477382b90ae63bd43a98f02829f35642528da0829b01cc03680050292210c5e88946829324b4432806f00e623da082c1050efe04a60028947025e250a082c1b90376050c15f8cc681cf01bc03980710f02163c094814325f2039c15f82b923a23b940dc8cc681cf039c8e8810481cf15148e881430f02163c9ee81490bd24e84039806d01ce3a6a0a4c06d00e647440ad814325f20adc73982b31d06163c9ee82910b8206640f5814d029239b410785dd04423a5474e86cf14e50536039806d04de09d473c8e2b04b23a6a0a3d1b9089242020a1d0fb1f661d7c86e8a03051d04a63c0807300da01c409490fb22e2351c6f0916f22122c8c2f74129826a04a42a2811f25f21a240cc806f00e208bc0a1814702a246940a7814d228a3ba477184031c5d053e2c7814f036e09749c187e7003622120a8c11f1185053e2c78781036e4e0c26a8d32828f051c1ea4129823e4be42a09017023e4be42c78129041a072a094c54103320244003806f00e2469409481b7029a45147528ee91dc61f2471741298a82163c9c1806b0fce4eb400d837302510536048800700de01cc77f8e311d521f2477d41478f02187c311837327be1d5a0a1c06d00e225444808a6312da0ddc17b8d191aa5050648e813f86fe243a09cd14f21f504d64a5813192aa010a097c07300da01c45e88d0f0d050496361810b82a6)))) (q (q (ReplayFast.packedGroup 6 0x2f605e869900ba45ec05e918d1166220c4478239215e28aa05ec63517c102ce82b917a816329ec056c37f14b902a661f837f170901861b78c4080bb39d45348ba100ba2fa44ac8061040a1fe459b405d80ba2f8473a8ba1015a22949b180a917c9017673a80b10c6a091c5d0805d17d102c656c80ad86f62792054d18d1166220c11c90af17c218d456c40a3a592001a050cc050d52300a04ec16702da455c71340998476270a044c0070589021e07a8007007101be026908d048e1ab431386030245014e029866302d1014e028877f0cc60604029806f0131014e029825c80eb02b405885bc809b091c332800702d6198c05040199ee64e9400c808901f1012e1b380070cc23dba01bc00706ca006a018c31506d100a61b18e12804f4a249f08a2a8003000404e401b8cb647447c680371f22006c20880288037196c01391d11f1a00dc7c88e030e861804328835d00363c7403a8a0c8037012c32d862f082a39141fe80270ca2000c1a1801b23a23e3401b8f91019200c479883cd07a23e5c80883e907c60f9c300804d00221afc3df8941262e3d8442086f91d224354099404d9f2e404470187430c020d740268f6f262e076447a87bf040e4d52026c2e30d8d012e32d91d11f1a00dc0148f90806f196c300840f24f64e147c193ad089e3a42013c01b0cb618043a186550c12098c8e88027082e103c808927b270a42946c593ad06123b147348b2a804f196c7c883e323a200dc2088415004d00de32d8f8d0053112c7c140278c02196c32a8e03202210bc1e889c9006e377c0808f768037196c007865b07ce0f8c00d8f91015e3e5c2088f8305f6112c7c6401b882e02bc7cb400786ca0ca419c8007009241ba003c0a3044e006c17580070052298c07a80b30ce219bc6e782671ba6009c049824701522efc043918d117a1e34569804b009a3412059c7430652028c075813b000e006c11389230c7e1c747e184c506524dd40148007067604245df8bb3175e067c44940a3a1a20ca400d80290146165c01340a3a0de001c0518029229a02cc5df8285176e041c56940b3800e03d405187b102122ec4014801b024e152405e8c5b01fa3e04398898b1d1a115c6ec8b310e05028e014801b065226f42cb866e80530ca439f8359014621fc075813b00360bac11f8329067601244de873f000e03d405987710ee640c43bf8751081a0e94336863f0c9e131401488fd030616d46338f5f0add02ce39f832906b61cfc08587588147028c39f83291daa0d62051c0071246001c07a8d6b025a0c746f580e101ea35ac18e8007025a0ca419c801b0e7e001c194824b048618742628fcf0b6a319c7b6401b86520d9419c836506520cec08a80491ce203043a1800700362ef4051807f229a298c07a8e031f2e02cc11f8247106e03347b7830112a6305c303864f1e45033617191af2096088a060c01b014601fc1b2800701ea4dd405982470b3d02ce18e812d1edd006e00d9375014601fc1b280f51ce23e5c62d87850131006e738836506520cec3a180a300fe380c7cb801b048e20dc7c19375015e0dd200dc0a306ca3e5c7018329067604540248e7100fe1d0c003832901ea0d640f78bbf0d3e180406686252586006a051c0a306ca0492051c0a306ca0ca419d836502a60d5a051c0070e8a1d0c39f914d06ca03d40758dcf06aa370c05480b30146152406080110b3d03065318bbd1ede0c045cd40a3824e39240b9404d8c361ad48e18a0f03ee31ea025c0071771009e33780110ce1006e3108fe70e4a01e2003c007073e4474361801b000e009c1cf911d06520d940a2813d027616ac026833c8037001c00d839f223a0ca41b2814504c24b7a013c39f223a0ca4051854c80370e7c88e86c2800f012c1d5801b0652008401383a70056193c01283a9247e0fe405580072746224439f8365229a12c4337811d010e38a2025c365223a0304413888501a604ec02540d381ba001a060d11d0182001c05583f507e60c34025c3291a4e012c1ac40c1865204ec25880d301820354194866f07ee0fd405880ec81ab4474194877f23fe41b41fb84fb06b5034e258813b01a6035433683f707ea02c4070c86914a50356258813b06520306060863c81a712c409d83290ce219cc6c680c18c8e4c2205cc0a722fa183c839409b8136431411f9376813709146de409987f24e8c6da85b3016e02ac87b402d8182049c6b24017802e00b204bc9c50ee20b9a048ca01187d022e671907919b501ee94e8a4d15d901ce2a3804280e31cec17f406f8cd2482a036c25500d70dcc02f406186e2081402f404b89fe50ba019c94d024e0f3452b81ae80130dec025400781860722000c00111660022000c0330002018431a8007070e00043a380e080c3018449c8797000e01b447c8dad11d501863cb8007000201b40388285047223e46c188ea80670004003871f006601ac2c0806f00c20a1448283770d3a10da030c7970472018447c406f800218d449c406b8f2e00044be82850472018431a890280c3001c036807106ee0aaa019c79900662492005c68b086d001e0038009a31a0002003c91d0002001c00489470f0e24e4452836300164d8a019c07300da1a64698400b80f64d92004c8b3116a000431a886700021c7c0378073128e23e43c3869f0022001447b892d0ae602d446e4007800e) (q (ReplayFast.packedGroup 6 0x17403b857f005200ac03d80af0a32020c5e3407b8072463445d86bb111e439407281f1219e17441748c688053019c039807700524634459805d0e3e4aa49ed407780ba019c4f4407380e61ffc02e8bf680e701745f5406780ce01745fb805d17ea03a475880718ffe0012037c05d17ea2fdc07b8ba480d71a3c5fa4067a29a4c7401c401d80d6019c31a803f134e021c00e85c1007e085431a917b07e20a4c3e7406b80ba29b2033c05d14da00742e080fd0c6a2994521851908b2007453286351486019c035876506ee3b44533801d0a321d3c45c87a1010e01bc539848d24aa0fa4537406f91da18d41428087003a031c0c68a7100db155c004406b8c6a00742e080fd135a269c4d2851908b1019e02e819900ce269c31a8a6c80cf00742e080fd00ba29b453286350a324cd434e8a42803b007401c8f15000900760339365021201148c688b310a64dd478a8aa101fa0072033c05d14da453404386351716019c4e580110f9e3ebc8bd40678c6a463445a914d0e3e26c405a8a4e80b703f402d83cd0c950196125828480c315c47fb80fc80bb228401c8e710c3101668b4808680971a6424c40498a1a0222021c343013e2ffa01fcfa5010d00d61e68d5d266a15dc004402b81ea5072004c03501ea0024015852f008600d601a8ba0805700240159079006a15040218c3b0f0241b453d806d169100ae01a80090b6a00ac6148c370b3600b41b9854702562e72015c07300132fa4004802b007100d601580cc801300245f4802b1149002601a803f17d200245f28a6927c22b62004c03500122f9c497809323e64a6a01fc63517d100d60048eb1001200d498e8ce6806b336c5f487270e9622e43d08ebf19c900ae8a68008801b0ef4044400980d601dc0398077005a0174006802b009201dc035800920f200d401f80fd00961c841bf8aed256601c402c8b14809729745638b4916fa0bdc91081f7249100fe01f8b7e8013012401a806f009600ac006806100ce30ec032800915d9019e030804b009200ac006837f158e2e04988800880c30124058404b805a01da024c00d00ee00d40288367063a01646f5802d0e7e294c949804926ea273c126402b801a01dc01a89af144e27e44df82f706fe2754028831d145a2c4c0258a28801b01dc035803500ba00345548a2700562dfc01f806d19c500fe102806080572aa44ac80511872339c180802b0c5e028c04585090b6100ae0288ce70d2a2aa44ac8c390602338c27286af178627cc369400d80ee017403d802b001a0e0403e895906ce1cfc52984e5047200fc19487210122019c38a8c3a80fb00341c0802b00f6017403e8091019a01fa048c6930e422a9c555848d11fd01fe03d802b001a01f41c0805d085a159c03b806b00e62d2431b8c3a80fb01f403b400d805601ec03b806b0a821e04021906d00fe16340548095006a340403b806b0a821e04836804300ba02440bf800c812b01dc03585410f0241b402180b0812300d4680807700d615043c0906d00ba0d14006407f80ee01ac2a0878120da010c03d805d019a132c3558c3a807f33a43558ca2801b010c390842d0ace00fc0068c3a807f0c0401f402b80ee01ac334802b06e64032015c077005600b42c9402b8d420f7c81a802a80f701dc035873b0cc241e403d89670d42164c1ef802b0d7a44d203dc07700d641e41c0807700d641e4330872100ba1a6421b88a300f602444d78a73154e131c284807f0159024603580770e4241e402e8699086e228c03d866101225004963409180d601dc03d80cb00ee01ac330837f28022e1203dd079040a30dc61f8ebf1879006624b887d062a440432f834d003101de05e8be880d702f40648089006a0174016837300f61424048850d0a2e01dc0358cbf1f8a336a03bca9f1f8a2a9a035c373000e025406f807717ae01ac12a8b6e812b02241de8373021e03f466f8693012902461b9802d01ea001c044803500ba2a5c64f8b9d0e42024439d80df1292328c07e8bc50d26123c8ba407b86e600b407a8007011200d403d8c9f173a284404887210e76037c4a48ca3124e2f12048ca9716c601b4650407b81ea001c03d89f906fe275203dc583011201ec02e8699070901ee07a8007006a01be5bf806186fe30e202cc07b012100d601a83b7006a37dc35180bd00b201840378cec80c301840038059006a014c062807d94e633a40368b8480c300d41a4837300b200d405e84ed19d901669e980590112001c07a86950996017401a872309160ee407f8e1905de01f47d640598d2a2f0c01a87d306924f4c05e805d0e4610dc45180590cce2abc5ff86af0da60c0403040598d46091c02c4035817a017406080d301aa264c58d8a2f155e33b4019869705f2062c652872306a226ac42a8bff0cb64a1458a8239006a19ac1d883c90e6e4cfc94f40d581a6030403980d5136a02a206ac0d306664f4c02e80d515da29ec5ce87231356044461d40d581a60dfc4da8b3681a703d406a80d302fd035607a8007018202a406080f5063a022402e807b01a62bb44dd89f90102122c4bd8def22463522069c007019b0dfc59b40c9800e03d492040c1817a014c5f440bd817a1c9c447823901820334064826520ce4a2417c874b268a22cc3cb8454819b02f439380c904ca0e04944801120ae485451540c9818201748bd40c1962e) (ReplayFast.packedGroup 6 0x541a08109002e009403087bf015a009a00bc00101ea0e2c9b1801f067247cc0548327001e4b4c00b83e3115d005e041809500260194038803101261de200ac0390022002c00080f50716005400f801b002e090c1259376802f00a401c801100160054007801700e2006402c4017800200541c5801f002e03d200cc039000200440058019039a1e1c07e838b010624342b0807e8033000407a838b002a007c00780a30f7e005e00983e71ff50056000838b0032000407a838b001e4d94084801d00021e1c041807300ee082c0568074801f000407a8017002a1994017800f1c3d005600080f50716045c00f83e51ff500461b7800080173c54000c001007200d401f80c900aa020c39186a900da022c00588a3257e00a2000c035007e000400880a9002a08e430b80c901150056a2a879c80231a8400a4001810600a40648055010e000405481cd0022008402d83c10476011a010c0c90056020c064808700aa00040e68029015200ec21e8769010236b2008c05d173a026401040018192021c01480830022000402e8b9d0042027c5e282f700ae07dc4fa808d0f2635341c88d3e80030324014808301960044043804d00ce001c3328067000e01ac0008365001e2e7a065c011010e1c8c01d805780aa10dc41691c3005607dc002404d86861e7200ac04d211a091c00a805681071a3c01f407d86de004a023c047007d00ce019802d1ce203d43ce403380660fa4016852320c6020c03e8045010d01f6016852320c6015405480950bee020c03e8e01096a0ec49b940c9a29a1e72040c081007502262048088818f100404440c18a22022205ec517011102d62a585ba8013161c00440b3897a0022058c053022500ce1998032815f16f46f485ba815b15ec1a340018af60002048c7210e290146028859c80f7142c46d40558122015409b807a8087122404440138026010a054c01317f1028600980a08147004c3d94033802600ca04fc0130e0502560098bfe8127004c4ee409180261f52045c0130e01021e009839680ff004c16040558026015203ec013107901ee0098a3880ef004c4cb407580262622039c013130501c60098b7a80df004c5ee406d80262eb2035c0131895019e0098b5280cb004c5b6406180262ada02ec013161d016e0098af880b3004c5c8403f8026300a01dc01315c900e60098c04806f004c5a1403580262f3a018c013159d00ae00989f08053004c53a402780262a92012c013153900860098a1c803b090c6bb801b804a031c78c4019a6c64d943c38f0e802700a402280190c6a008400c801b01b600a400e8013010e0a1412189ed004e3d043b88560804f005c6ef4021803a009c04383e9015e03f438993348027004c01380708027009c07e84b9003a00a41c38027000a004c5718bcd010e3b441f48bda802700640138005231a22cc00e80fd00521c7c34f80870f0e49e432b922f07ce00ec1d891bb004215cc009932907d2278c6f18ad68043463445888d10012166485586a507d212ca00ec01b004e03f40148019003a0a1411c912b00421a7c043816b0f0e19949908005231a22cc45c88b1215216dc468802b006200d434886c50d6a47dc3be893b2156493c2188595166a121498c8008806b03f434e8b3f0d8a095410191c680632b848c688b90b6e24ec55e402b81fa2c943628bfb13d62f242b9806c80430084002918d11721e842db802b0062123492a4031980224ec5a0402b97f63afc5fe40218c6a2ca200dd14d0052021c00c8363003618d40138021231a22cc07e871f00562ca421b402b93da20fc4f740218052009c00c869f0f0e021c142832906c64d94332801b001e380c25d80af0eee3e247cb929b002e359c0a980c7224a164c010807504fd00a6013801900521a24015828504860194043917b01ae0182015c01900521a7c31a918d11721e84013821b27123afc80d4029803218d401380290ae21c4c8bd863515a2086c9c4803f0b1601b455f402981d20064142824300ca18d40438027005200ac5688087050a090c31a803922f60fc47de80c68057035c02d40298e8e1e2c59487770ebe2b441c0917a804f00640088727024200a4018803900562ca40138e15006e0cb2013c265004e419a015c0310052048400c801d010e3f4401c8727002200dc0158b29065a3852018c727003a00640908029006200445948e1513de1c9c00e8019024200a401880111652385444a884713d900c62b887630ece021c008803127fe14d4057803480630d3c50d93e124f900ae1a785ff264e286a014c635003300ac014801900ce016402e8b21016500ae014801900ce01740228af080530064033805d256a00c4014801900ce0074037917b003a019c00c8029006201ac02e81850b0628ec4e093e1005628f2037c06b00ba2c1c658917b27c206140158cb280d703f402e92b522f500c600c8b20805714a404340298032019c02e92b5164202bc99a805d1e35006600c805d17e9006600e80290032463445888d1116642a41488d010056002439385a100ba2fdc49b9263108e1aa421d8fdf0b460c0c112402b9a02463445888d111721e8402e858717ee01bc93192710d521e248d38595090617a40b78398803300a4033805d0d4200c40158019007100c601480310d4200a41c1806700ba4aa482b806b22f500a6002807300ce))) (q (ReplayFast.packedGroup 5 0xeec24f80431efd005600883d480270004008862f002619b43bf948b00020044a0e9303001200b429d8735077603042fb80fd0996003425684cf10ae15ac2b685b70c2a0224138941280270004a0e8011005a2764265800d25be3e0a008c001283a4c0c00483bb002219843348b3d002614ec02f82551222005c00c85c707c2026ca0c882f002900668898b40802f00043308b3d2606017c12a89110cd2005c18e83e10135005e000866126061f1c01984cb0a5e07d421383c11f01004e000941d0022198459e85f700120eec01680ef0995004600092bd0a7600241dd802d0a8e132c007c50b1f2d00260008011201a003c00490792256199c2a092131e2a08e49818b3d283a000c12a80132832471400a8b41000244cc44188a311161e343c0909b1f7e040c048401596262d42009c001001e3c540089079167a4c0c004912b00060954488900d0cce50742fb8fc50a761e042a087590e1e0cec084808f017e132a008c001001e3c547e2853b000a00b42a2894909961cec0248e4325be4e8c7c080c71f1d003e7e7800080170be417b8baa801301040004005800a002406e800a801300048ab8009010a047c19f80c30172070a004c0090017030c0c740098002002c0169157000e03d405380d900c600247e2853329161dcc02780130002029c0278fc50156029405780b501660e9c99f80d08013000406c80ab014e003c785889b001202ea007c001001e0364053802d22ae001c07a85eb0022359c009c3bb000e03d426587f5017a3a8478985c91f1d004606c800f00c6029c052800702ee052c01190ee801f029c0b3833b116e03d4003809d0fe9002e000802d0ec203f4005800f0e1e1c643ad875702ba1dc41a0823901d6030c052846f0c4a4efc00380f5032e132ca0e800d0d32408a007d0610001002e00089d9007a059c034901101560fe2002c373000300140008e710f39001602280018002004400287890ac2003c005803b002a00fc01486a9006a1c8c4d9802a8023003c01f86a9006a1c8c00a800b0106170400c88a3086e01fc0088029000203d41b7914d006e0fa400940118b82003c00a803f0d5200d4037801100f5005602a80011d6203f2005c029007e003c000800b26c6091c05482391e020044007800100164d8c12380a9047242bc44183630f12033a005c035001e1b3400a8239048e02a4005804b1106028400d4015801600d40078015002e006c354803e8037228c00cc00f010600443684017800227dc05483c101fa020c75782a2802b000404a8f15002a02a403e800f00b203ec032401589520002008c48d0009003e00080390f0e020c008800b001e) (q (ReplayFast.packedGroup 3 0xca439f835b000a0d640a2805114a61dac6e180b72561001600089b5000d000e000800d000627140588097018a196430087710486092c03c8625073e4dda001c001001a014c0018df9063a026c1cf908a8007000400483bb005a132c981800d000a004405e800b001e1f1c000800303ea38cc13985330c423d9c06393a31ed1004600080530692199c71c831d001f1f1c98b4005800200b4265800d00120eec00282af0cce151c007853a8017003400583490021002e000800d00a64c0c18e9419001638f2008c001001a014c00483bb093e010c720400d800200b4a0e80110996003400a800100262cf406f80110012) (ReplayFast.packedGroup 0 0x106e6000409880010006001c71c80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37861 : (runProg 6 (evenMask 217) (s37861,get4 s37861 0) p37861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37861 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3509,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R Z4987 u117 117),Z787,Z787⟩,⟨Z1831,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2535 121),(R Z6560 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u38 Z267 38),Z3775,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1044 u29 29),(R (R Z5123 u84 84) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),Z5693,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2741 u61 61),(R Z6982 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4207,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1200,(R Z5254 u117 117),Z1200,Z1200⟩,⟨(R u99 Z2232 99),(R Z5857 u117 117),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u57 Z2939 57),Z7388,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z606,Z4579,Z606,Z606⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5483,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6216,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R u126 Z3302 126),(R Z7744 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z5023,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1854 99),Z5612,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2602,Z6700,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1089,(R Z5158 u84 84),Z1089,Z1089⟩,⟨(R Z2078 u102 102),Z5763,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z2813 126),Z7031,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4375 u29 29) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1232,(R Z5299 u117 117),Z1232,Z1232⟩,⟨Z2269,Z5976,Z2269,Z2269⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7499 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,(R Z4711 u117 117),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5513 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2415 63),Z6292,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3335,(R Z7810 u52 52),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z5058 u84 84),Z897,Z897⟩,⟨Z1897,Z5630,Z1897,Z1897⟩,⟨(R u99 Z2645 99),(R Z6843 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),Z5210,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5792 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7173,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5428 u29 29) u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2285,Z6044,Z2285,Z2285⟩,⟨(R u121 Z3058 121),Z7582,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z696,Z4931,Z696,Z696⟩,⟨(R u38 Z1729 38),(R (R Z5542 u29 29) u93 93),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2454,Z6384,Z2454,Z2454⟩,Z3386⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3729,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z958,(R (R (R Z5102 u29 29) u84 84) u93 93),Z958,Z958⟩,⟨Z1977,(R Z5668 u117 117),Z1977,Z1977⟩,⟨Z2700,Z6911,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z369 71),Z4069,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u122 122),Z5821,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2914,(R Z7333 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z584 76),Z4443,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1393 u95 95),Z5464,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2334,Z6116,Z2334,Z2334⟩,⟨(R u62 Z3190 62),(R (R Z7650 u28 28) u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4969 u29 29) u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u99 Z1793 99),(R (R Z5560 u29 29) u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2493,Z6472,Z2493,Z2493⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z4993,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5589,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u121 Z2548 121),Z6608,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3782,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1072 u117 117),(R Z5131 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z2041 38),Z5700,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2772,(R Z6995 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z440,(R Z4240 u117 117),Z440,Z440⟩,⟨Z1206,Z5272,Z1206,Z1206⟩,⟨Z2242,Z5878,Z2242,Z2242⟩,⟨(R u121 Z2954 121),Z7418,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4616,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u31 Z1608 31),Z5488,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u126 Z2380 126),Z6232,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3306 126),(R Z7755 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3611,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1861,Z5617,Z1861,Z1861⟩,⟨(R Z2610 u122 122),Z6723,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1100,(R Z5166 u84 84),Z1100,Z1100⟩,⟨(R Z2082 u102 102),Z5769,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u63 Z2827 63),Z7062,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4387 u29 29) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5307 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2273,(R Z5992 u28 28),Z2273,Z2273⟩,⟨(R u57 Z3020 57),(R Z7512 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z664,(R Z4908 u84 84),Z664,Z664⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2428,Z6305,Z2428,Z2428⟩,⟨Z3353,(R Z7840 u52 52),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z5063 u84 84),Z909,Z909⟩,⟨(R Z1923 u117 117),Z5635,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u99 Z2651 99),Z6857,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),Z5216,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨(R Z2876 u127 127),(R Z7246 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z538,(R (R Z4412 u29 29) u93 93),Z538,Z538⟩,⟨Z1355,Z5435,Z1355,Z1355⟩,⟨Z2289,Z6057,Z2289,Z2289⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7591 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4935,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,(R (R Z5546 u29 29) u93 93),Z1741,Z1741⟩,⟨Z2463,Z6404,Z2463,Z2463⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3737,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5107 u29 29) u84 84) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z5673,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2709,Z6928,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z389 1),(R Z4131 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5237,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z5829,Z2189,Z2189⟩,⟨Z2921,Z7339,Z2921,Z2921⟩⟩,⟨⟨(R u76 Z588 76),(R Z4455 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1426 76),Z5468,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7692 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4973 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1799 99),(R (R Z5564 u29 29) u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2501,Z6492,Z2501,Z2501⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z800,Z5013,Z800,Z800⟩,⟨(R u99 Z1846 99),Z5593,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2582 u52 52),Z6664,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3787,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R Z5135 u84 84),Z1076,Z1076⟩,⟨Z2055,Z5754,Z2055,Z2055⟩,⟨(R u62 Z2781 62),(R (R Z6999 u28 28) u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4316 u29 29) u93 93),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1217,Z5277,Z1217,Z1217⟩,⟨Z2247,Z5930,Z2247,Z2247⟩,⟨(R u121 Z2958 121),(R Z7448 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z647,Z4639,Z647,Z647⟩,⟨Z1649,Z5492,Z1649,Z1649⟩,⟨(R u126 Z2393 126),Z6248,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3319,(R (R Z7761 u28 28) u52 52),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z5036,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5621 u117 117),Z1871,Z1871⟩,⟨Z2626,Z6773,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5172 u84 84),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z5775 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2833 63),Z7077,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4393 u29 29) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5419 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2277 76),Z6016,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7529 u28 28) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z676,(R Z4914 u84 84),Z676,Z676⟩,⟨Z1712,(R (R Z5523 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2438,Z6336,Z2438,Z2438⟩,⟨Z3372,(R Z7849 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,(R Z5067 u84 84),Z919,Z919⟩,⟨(R u38 Z1936 38),(R Z5643 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u99 Z2658 99),Z6870,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z361 71),Z3880,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5222 u29 29) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2159,(R Z5807 u117 117),Z2159,Z2159⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7256 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4423,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1375,Z5440,Z1375,Z1375⟩,⟨Z2308,Z6081,Z2308,Z2308⟩,⟨Z3114,(R (R Z7595 u28 28) u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z710 7),Z4956,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,(R (R Z5551 u29 29) u93 93),Z1754,Z1754⟩,⟨(R Z2480 u64 64),Z6432,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),Z973,Z973⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5678,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2717 u84 84),(R Z6949 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4167 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1183,Z5241,Z1183,Z1183⟩,⟨(R Z2213 u35 35),(R Z5839 u117 117),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2925,Z7349,Z2925,Z2925⟩⟩,⟨⟨(R u76 Z592 76),Z4485,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u90 Z1433 90),Z5474,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,Z6172,Z2348,Z2348⟩,⟨(R u126 Z3201 126),(R Z7696 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z758,(R (R Z4977 u29 29) u93 93),Z758,Z758⟩,⟨(R u99 Z1808 99),(R (R Z5569 u29 29) u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2505,Z6516,Z2505,Z2505⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z5017 u117 117),Z808,Z808⟩,⟨(R u99 Z1850 99),Z5608,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2586 u52 52),Z6680,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3805,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1080,(R Z5150 u84 84),Z1080,Z1080⟩,⟨Z2074,Z5758,Z2074,Z2074⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7024,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4359,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1228,Z5289,Z1228,Z1228⟩,⟨Z2254,Z5960,Z2254,Z2254⟩,⟨(R u121 Z2962 121),Z7463,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R Z4679 u117 117),Z652,Z652⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5503 u117 117),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u63 Z2404 63),Z6272,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3323,(R Z7765 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z5040,Z864,Z864⟩,⟨(R u38 Z1877 38),Z5626,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6816 u52 52),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3862,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1112,(R (R Z5188 u84 84) u117 117),Z1112,Z1112⟩,⟨(R u121 Z2117 121),(R Z5783 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2839 63),(R Z7132 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4399 u29 29) u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5424 u29 29) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u76 Z2281 76),Z6032,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3034 57),Z7567,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z683,Z4925,Z683,Z683⟩,⟨(R u38 Z1723 38),(R (R Z5527 u29 29) u93 93),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2450 u127 127),Z6352,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3378⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,⟨Z940,(R (R (R Z5088 u29 29) u84 84) u93 93),Z940,Z940⟩,⟨(R u38 Z1945 38),Z5650,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2694,(R Z6883 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z365 71),Z3884,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z5227 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z5814,Z2171,Z2171⟩,⟨Z2909,Z7295,Z2909,Z2909⟩⟩,⟨⟨(R u76 Z579 76),Z4432,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1389 u95 95),Z5447,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2318 u61 61),Z6100,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3120 u122 122),(R Z7633 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4960,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1761 u102 102),(R (R (R Z5555 u29 29) u93 93) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2486,Z6448,Z2486,Z2486⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5118 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5688,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2732,Z6965,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4199 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,Z5245,Z1195,Z1195⟩,⟨(R u99 Z2223 99),(R Z5847 u117 117),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2929,(R (R Z7360 u28 28) u52 52),Z2929,Z2929⟩⟩,⟨⟨(R u76 Z596 76),Z4563,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u62 Z1516 62),Z5478,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2358 62),Z6188,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7728 u52 52),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R Z779 u12 12),Z4983,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5575 u29 29) u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u57 Z2512 57),Z6532,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z790 76),Z4988,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1833,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1833,Z1833⟩,⟨(R u121 Z2541 121),(R (R Z6564 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3776,Z268,Z268⟩,⟨Z1046,(R Z5125 u84 84),Z1046,Z1046⟩,⟨Z2030,Z5696,Z2030,Z2030⟩,⟨(R Z2743 u61 61),Z6986,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4215,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1201,Z5268,Z1201,Z1201⟩,⟨(R u99 Z2233 99),(R Z5864 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u57 Z2940 57),(R Z7390 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4584,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5484 u117 117),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u62 Z2367 62),Z6220,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3303 126),(R (R Z7746 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R Z5025 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1856,(R Z5613 u117 117),Z1856,Z1856⟩,⟨Z2605,(R Z6704 u52 52),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z317 7),Z3827,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1090,(R Z5159 u84 84),Z1090,Z1090⟩,⟨(R Z2079 u102 102),Z5765,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z2816 126),(R Z7032 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4376 u29 29) u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1233 u84 84),Z5301,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2270,Z5980,Z2270,Z2270⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7502 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z658,(R Z4716 u117 117),Z658,Z658⟩,⟨(R u65 Z1694 65),(R (R Z5514 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2417 63),Z6296,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3337,(R Z7813 u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z899 90),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1919 u102 102),Z5632,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2646,(R Z6844 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z338 7),Z3873,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),Z5212,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z5794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7200 u52 52),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1341,(R (R Z5429 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u76 Z2286 76),Z6048,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z3059 121),(R Z7586 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4932,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u38 Z1730 38),(R (R Z5543 u29 29) u93 93),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2455,Z6392,Z2455,Z2455⟩,Z3388⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3732,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z961,(R (R (R Z5103 u29 29) u84 84) u93 93),Z961,Z961⟩,⟨(R u7 Z1981 7),Z5669,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2703,Z6920,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z370 71),Z4071,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R (R Z5232 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),Z5823,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2916,Z7335,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z585 76),Z4445,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u90 Z1421 90),Z5465,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2336,Z6120,Z2336,Z2336⟩,⟨(R u62 Z3191 62),(R Z7651 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4970 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1794 99),(R (R Z5561 u29 29) u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2495,Z6476,Z2495,Z2495⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),Z4994,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1843 u35 35) u52 52),Z5590,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R Z2556 u117 117),Z6628,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R Z296 u102 102),Z3783,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5132 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u38 Z2042 38),(R Z5702 u117 117),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u62 Z2774 62),(R Z6996 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z447,Z4248,Z447,Z447⟩,⟨Z1207,(R Z5273 u117 117),Z1207,Z1207⟩,⟨Z2243,Z5898,Z2243,Z2243⟩,⟨(R u121 Z2955 121),Z7430,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,Z4624,Z629,Z629⟩,⟨(R u31 Z1609 31),Z5489,(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨(R u126 Z2384 126),Z6236,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R Z3315 u127 127),(R Z7756 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u65 Z845 65),(R Z5032 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,Z5618,Z1863,Z1863⟩,⟨(R Z2611 u122 122),Z6725,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1101,(R Z5167 u84 84),Z1101,Z1101⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨Z2828,Z7063,Z2828,Z2828⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4388 u29 29) u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5308 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2274,Z6000,Z2274,Z2274⟩,⟨(R u57 Z3021 57),Z7517,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z666,(R Z4909 u84 84),Z666,Z666⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5518 u29 29) u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2431,Z6308,Z2431,Z2431⟩,⟨Z3355,(R Z7844 u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z910 90),(R Z5064 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z1925 38),Z5636,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u99 Z2655 99),Z6858,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5218 u117 117),Z1129,Z1129⟩,⟨Z2141,Z5802,Z2141,Z2141⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7252 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4415 u29 29) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u31 Z1358 31),Z5436,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7592 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4952 u29 29) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1746,Z1746⟩,⟨Z2472,Z6408,Z2472,Z2472⟩,Z3415⟩⟩,⟨⟨⟨Z194,Z3738,Z194,Z194⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5108 u29 29) u84 84) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z5674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2714 u84 84),(R Z6936 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5238,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z5832 u117 117),Z2196,Z2196⟩,⟨Z2922,Z7340,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z589 76),Z4473,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1427,Z5470,Z1427,Z1427⟩,⟨Z2345,Z6152,Z2345,Z2345⟩,⟨(R u126 Z3195 126),(R Z7693 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4974 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1802 99),(R (R Z5566 u29 29) u93 93),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2502,(R Z6496 u28 28),Z2502,Z2502⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),Z5014,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u99 Z1847 99),(R Z5594 u117 117),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2583 u52 52),(R Z6668 u52 52),(R Z2583 u52 52),(R Z2583 u52 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3789,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,(R Z5136 u84 84),Z1077,Z1077⟩,⟨Z2061,Z5755,Z2061,Z2061⟩,⟨(R u62 Z2783 62),(R Z7000 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4319,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1222,Z5279,Z1222,Z1222⟩,⟨Z2248,Z5942,Z2248,Z2248⟩,⟨(R u121 Z2959 121),(R Z7449 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4644,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5495 u117 117),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2396 u102 102),Z6252,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3320,(R Z7762 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z5037,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1873 38),Z5622,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2631,(R Z6796 u28 28),Z2631,Z2631⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1106,(R Z5173 u84 84),Z1106,Z1106⟩,⟨(R u57 Z2099 57),Z5776,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 Z2834 63),Z7078,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4395 u29 29) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 Z1316 90),(R (R Z5421 u29 29) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u76 Z2278 76),Z6020,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7553,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z677,Z4922,Z677,Z677⟩,⟨(R u38 Z1713 38),(R (R Z5524 u29 29) u93 93),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2440,Z6340,Z2440,Z2440⟩,⟨Z3373,(R Z7851 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,(R Z5068 u84 84),Z921,Z921⟩,⟨(R u38 Z1937 38),Z5644,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u99 Z2659 99),(R Z6876 u52 52),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z362 71),Z3881,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R Z5223 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,Z5808,Z2161,Z2161⟩,⟨(R (R Z2900 u52 52) u64 64),Z7283,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4424,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2310,Z6084,Z2310,Z2310⟩,⟨Z3115,(R Z7596 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4957,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1758,(R (R Z5552 u29 29) u93 93),Z1758,Z1758⟩,⟨Z2482,Z6436,Z2482,Z2482⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R (R (R Z5112 u29 29) u84 84) u93 93),Z976,Z976⟩,⟨(R u71 Z2012 71),Z5680,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2718 u84 84),Z6953,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4175 u84 84) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1187,Z5242,Z1187,Z1187⟩,⟨(R u99 Z2217 99),Z5840,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2926,(R Z7356 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z593 76),Z4491,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5475,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2351 62),Z6176,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3202 126),Z7707,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z761,Z4979,Z761,Z761⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5570 u29 29) u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2506,Z6520,Z2506,Z2506⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z5018,Z811,Z811⟩,⟨(R u99 Z1851 99),Z5609,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2589,(R Z6684 u52 52),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z310 7),Z3806,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R Z5151 u84 84),Z1082,Z1082⟩,⟨Z2075,Z5759,Z2075,Z2075⟩,⟨(R u62 Z2790 62),(R Z7025 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z473,(R (R Z4369 u29 29) u93 93),Z473,Z473⟩,⟨(R Z1229 u84 84),Z5290,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,Z5964,Z2256,Z2256⟩,⟨(R u121 Z2963 121),Z7479,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,Z4683,Z653,Z653⟩,⟨(R Z1658 u94 94),(R (R Z5509 u29 29) u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2407 63),Z6276,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3324,(R (R Z7766 u28 28) u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,(R Z5043 u117 117),Z877,Z877⟩,⟨(R u38 Z1879 38),Z5627,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2638 u35 35) u52 52),Z6825,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z1114,(R Z5190 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5784 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2842 63),(R Z7133 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z519,(R (R Z4400 u29 29) u93 93),Z519,Z519⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5425 u29 29) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2282,Z6036,Z2282,Z2282⟩,⟨(R u121 Z3046 121),(R Z7568 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z687,Z4927,Z687,Z687⟩,⟨(R u38 Z1724 38),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2451 u127 127),Z6356,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3382⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3716,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z941,(R Z5089 u84 84),Z941,Z941⟩,⟨(R u38 Z1948 38),Z5663,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2695,(R Z6891 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z366 71),Z3885,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5228 u29 29) u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2177,Z5817,Z2177,Z2177⟩,⟨Z2910,(R Z7297 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u76 Z580 76),Z4435,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1390 u95 95),Z5448,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2319 u61 61),Z6104,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3121 u122 122),(R Z7641 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4962 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R (R Z5556 u29 29) u93 93),Z1762,Z1762⟩,⟨Z2488,Z6452,Z2488,Z2488⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5119 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R Z5689 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2735,(R Z6972 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4200 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,Z5248,Z1196,Z1196⟩,⟨(R u99 Z2224 99),(R Z5848 u117 117),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2930,Z7371,Z2930,Z2930⟩⟩,⟨⟨(R u76 Z597 76),Z4564,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u62 Z1520 62),Z5479,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),Z6192,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7732 u52 52),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R Z780 u12 12),Z4984,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2518 57),(R Z6548 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z791 76),Z4989,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1836,(R (R Z5584 u29 29) u93 93),Z1836,Z1836⟩,⟨(R u121 Z2542 121),(R Z6565 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z290,Z3778,Z290,Z290⟩,⟨(R Z1047 u29 29),(R Z5128 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2036,(R Z5698 u117 117),Z2036,Z2036⟩,⟨(R Z2744 u61 61),(R Z6990 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4231,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1203,Z5270,Z1203,Z1203⟩,⟨(R u99 Z2235 99),Z5866,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u57 Z2945 57),Z7392,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z4596,Z621,Z621⟩,⟨(R u31 (R Z1574 u29 29) 31),Z5485,(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6224,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u126 Z3304 126),(R Z7747 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),Z5029,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1857,Z5614,Z1857,Z1857⟩,⟨(R Z2607 u122 122),Z6708,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3828,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1097,(R Z5163 u84 84),Z1097,Z1097⟩,⟨(R Z2080 u102 102),Z5766,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2825,Z7056,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4383 u29 29) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1234 u84 84),(R Z5303 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2271,Z5984,Z2271,Z2271⟩,⟨Z3018,Z7508,Z3018,Z3018⟩⟩,⟨⟨Z660,(R Z4904 u84 84),Z660,Z660⟩,⟨(R u65 Z1695 65),(R (R Z5515 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2418 63),Z6300,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3351,(R Z7838 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z907 90),(R Z5060 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5633,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u99 Z2647 99),(R (R Z6846 u28 28) u52 52),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5213,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5798 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2874 u117 117),(R Z7205 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u31 Z1352 31),Z5433,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u76 Z2287 76),Z6052,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3060 121),Z7587,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4933 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1736,(R (R Z5544 u29 29) u93 93),Z1736,Z1736⟩,⟨Z2459,(R Z6396 u52 52),Z2459,Z2459⟩,Z3390⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3733,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5105 u29 29) u84 84) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z5670,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2704,(R Z6922 u28 28),Z2704,Z2704⟩⟩,⟨⟨Z386,Z4111,Z386,Z386⟩,⟨(R u71 Z1165 71),(R (R Z5233 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),(R Z5824 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2917,Z7337,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z586 76),Z4447,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5466,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2339,Z6124,Z2339,Z2339⟩,⟨(R u62 Z3192 62),(R Z7685 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4971 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1796 99),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2497,Z6484,Z2497,Z2497⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z4995,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1844 u52 52),Z5591,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2560,Z6656,Z2560,Z2560⟩⟩,⟨⟨(R Z297 u102 102),Z3784,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5133 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u38 Z2044 38),(R Z5703 u117 117),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u62 Z2777 62),(R Z6997 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4313 u29 29) u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1210,Z5274,Z1210,Z1210⟩,⟨Z2244,Z5910,Z2244,Z2244⟩,⟨(R u121 Z2956 121),(R Z7434 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z4627,Z632,Z632⟩,⟨(R u31 Z1614 31),(R Z5490 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u126 Z2386 126),Z6240,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3317,(R (R Z7757 u28 28) u52 52),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z5033,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1864,Z5619,Z1864,Z1864⟩,⟨(R Z2612 u122 122),Z6726,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3835,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1102,(R Z5169 u84 84),Z1102,Z1102⟩,⟨(R u57 Z2086 57),Z5771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2829,Z7064,Z2829,Z2829⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4391 u29 29) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5310,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2275 76),Z6008,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3022 57),(R Z7520 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z667,(R Z4911 u84 84),Z667,Z667⟩,⟨(R u65 Z1703 65),(R (R Z5519 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z6328,Z2432,Z2432⟩,⟨Z3357,Z7845,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R Z5065 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1928 38),(R Z5639 u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u99 Z2656 99),(R Z6861 u52 52),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5219,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z5803 u117 117),Z2151,Z2151⟩,⟨Z2878,(R Z7253 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4416 u29 29) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1359 31),Z5437,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2299,(R Z6061 u28 28),Z2299,Z2299⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7593 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨Z1752,(R (R Z5548 u29 29) u93 93),Z1752,Z1752⟩,⟨(R Z2475 u64 64),(R Z6412 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u67 67),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1997 7),(R Z5676 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2715 u84 84),Z6940,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1177 u95 95),Z5239,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2210 u35 35),Z5835,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2923,Z7342,Z2923,Z2923⟩⟩,⟨⟨(R u76 Z590 76),Z4475,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u76 Z1430 76),Z5471,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2346,Z6160,Z2346,Z2346⟩,⟨(R u126 Z3197 126),(R Z7694 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1803 99),(R (R Z5567 u29 29) u93 93),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2503,Z6512,Z2503,Z2503⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),Z5015,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 Z1848 99),Z5595,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2584 u52 52),Z6672,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3801,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1078,(R Z5148 u84 84),Z1078,Z1078⟩,⟨Z2064,Z5756,Z2064,Z2064⟩,⟨(R u62 (R u38 Z2786 38) 62),Z7022,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4343,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1223,Z5280,Z1223,Z1223⟩,⟨Z2250,Z5950,Z2250,Z2250⟩,⟨(R u121 Z2960 121),(R (R Z7451 u28 28) u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4663,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5496,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2401,(R Z6256 u28 28),Z2401,Z2401⟩,⟨Z3321,(R Z7763 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5038 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1874 38),Z5623,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6804 u52 52),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R Z5175 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2836 63),(R Z7097 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z516 u12 12),(R (R Z4396 u29 29) u93 93),(R Z516 u12 12),(R Z516 u12 12)⟩,⟨(R u90 Z1322 90),(R (R Z5422 u29 29) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2279,(R Z6024 u52 52),Z2279,Z2279⟩,⟨(R u57 Z3032 57),Z7563,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,(R (R Z4923 u29 29) u93 93),Z679,Z679⟩,⟨Z1714,(R (R Z5525 u29 29) u93 93),Z1714,Z1714⟩,⟨(R Z2448 u127 127),(R Z6344 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3375,(R Z7852 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z5070 u84 84),Z926,Z926⟩,⟨(R u38 Z1939 38),(R Z5647 u117 117),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2661,(R Z6879 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z363 71),Z3882,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R Z5225 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,(R Z5811 u117 117),Z2162,Z2162⟩,⟨(R (R Z2904 u52 52) u64 64),Z7287,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z4429,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1387,Z5444,Z1387,Z1387⟩,⟨Z2313,Z6092,Z2313,Z2313⟩,⟨(R Z3118 u122 122),(R Z7628 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),Z4958,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u102 102),(R (R Z5553 u29 29) u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2484,Z6440,Z2484,Z2484⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R (R Z5113 u29 29) u84 84) u93 93),Z982,Z982⟩,⟨(R u71 Z2013 71),(R Z5683 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2723,(R Z6957 u52 52),Z2723,Z2723⟩⟩,⟨⟨(R u65 Z415 65),(R Z4184 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R Z5243 u117 117),Z1191,Z1191⟩,⟨(R u99 Z2220 99),(R Z5843 u117 117),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2927,(R Z7357 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u76 Z594 76),Z4556,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1439 76),Z5476,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2354 62),Z6180,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3207 126),Z7723,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z772,Z4981,Z772,Z772⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2507,Z6524,Z2507,Z2507⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z5019,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1852 99),Z5610,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2590,Z6688,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z314 7),Z3808,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1084,(R Z5155 u84 84),Z1084,Z1084⟩,⟨Z2076,Z5761,Z2076,Z2076⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7026,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4371 u29 29) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1230 u84 84),(R Z5294 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2259,Z5968,Z2259,Z2259⟩,⟨(R (R u121 Z2964 121) u122 122),Z7483,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z654,Z4688,Z654,Z654⟩,⟨Z1659,(R (R Z5511 u29 29) u93 93),Z1659,Z1659⟩,⟨Z2408,Z6284,Z2408,Z2408⟩,⟨Z3325,(R Z7767 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z885 u26 26),Z5044,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1885,(R Z5628 u117 117),Z1885,Z1885⟩,⟨(R u99 Z2642 99),(R Z6829 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z335 7),Z3864,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1115,(R (R Z5208 u29 29) u93 93),Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z5786,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2857,Z7147,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4403 u29 29) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5426 u29 29) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u76 Z2283 76),Z6040,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3047 121),(R Z7576 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z689,Z4928,Z689,Z689⟩,⟨Z1726,(R (R Z5529 u29 29) u93 93),Z1726,Z1726⟩,⟨(R Z2452 u127 127),Z6360,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3384⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3722,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z942,(R Z5094 u84 84),Z942,Z942⟩,⟨(R u38 Z1949 38),Z5665,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2697,Z6897,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4067 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R (R Z5229 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R Z5819 u117 117),Z2180,Z2180⟩,⟨Z2911,Z7303,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z581 76),Z4439,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1391,(R Z5450 u117 117),Z1391,Z1391⟩,⟨(R Z2320 u61 61),Z6108,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3123 u122 122),(R Z7647 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z4966 u29 29) u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1763 u102 102),(R (R Z5557 u29 29) u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2489,(R Z6456 u28 28),Z2489,Z2489⟩,Z3445⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1023,(R Z5120 u84 84),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5690,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2738,Z6976,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),Z4201,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5249,Z1197,Z1197⟩,⟨(R u99 Z2226 99),Z5850,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z2935 57),Z7372,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4567,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u31 Z1558 31),Z5481,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6196 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7742 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z782,Z4985,Z782,Z782⟩,⟨Z1818,(R (R Z5578 u29 29) u93 93),Z1818,Z1818⟩,⟨(R u57 Z2522 57),(R Z6552 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,Z4992,Z794,Z794⟩,⟨(R (R Z1839 u35 35) u52 52),Z5588,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u121 Z2547 121),(R Z6568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3780,Z294,Z294⟩,⟨(R Z1049 u29 29),(R Z5129 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2038,Z5699,Z2038,Z2038⟩,⟨(R Z2745 u61 61),(R Z6993 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z436,(R Z4239 u117 117),Z436,Z436⟩,⟨Z1205,Z5271,Z1205,Z1205⟩,⟨Z2238,(R Z5869 u117 117),Z2238,Z2238⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7413 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4607 u117 117),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨(R u126 Z2377 126),(R Z6228 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3305 126),(R Z7754 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1860,Z5615,Z1860,Z1860⟩,⟨(R Z2608 u122 122),(R Z6712 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1099,(R Z5165 u84 84),Z1099,Z1099⟩,⟨Z2081,Z5768,Z2081,Z2081⟩,⟨Z2826,(R Z7058 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4384 u29 29) u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1235,Z5305,Z1235,Z1235⟩,⟨(R u76 Z2272 76),Z5988,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7510 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z663,(R (R (R Z4907 u29 29) u84 84) u93 93),Z663,Z663⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5516 u29 29) u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2423,Z6304,Z2423,Z2423⟩,⟨Z3352,Z7839,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z908 90),(R Z5061 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5634 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u99 Z2649 99),(R Z6847 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),Z5214,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2131,Z5799,Z2131,Z2131⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7217 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z535,(R (R Z4411 u29 29) u93 93),Z535,Z535⟩,⟨(R u31 Z1353 31),Z5434,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u76 Z2288 76),Z6056,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3071,(R Z7589 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z702 u94 94),Z4934,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1740,(R (R Z5545 u29 29) u93 93),Z1740,Z1740⟩,⟨Z2461,Z6400,Z2461,Z2461⟩,Z3412⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3735,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5106 u29 29) u84 84) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z5672,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2706,Z6926,Z2706,Z2706⟩⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5235,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),Z5825,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2920,Z7338,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z587 76),(R Z4453 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u90 Z1424 90),Z5467,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2342,Z6128,Z2342,Z2342⟩,⟨(R u62 Z3193 62),(R Z7689 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4972 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1797 99),(R (R Z5563 u29 29) u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2498,(R Z6488 u52 52),Z2498,Z2498⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z799,(R Z4998 u117 117),Z799,Z799⟩,⟨(R u99 Z1845 99),Z5592,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2581 u52 52),Z6660,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3786,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5134 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2047,Z5705,Z2047,Z2047⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6998 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4315 u29 29) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨Z2245,Z5922,Z2245,Z2245⟩,⟨(R u121 Z2957 121),Z7440,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4635 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5491,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3318,(R Z7759 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z5034,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1870,Z5620,Z1870,Z1870⟩,⟨Z2613,Z6767,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5170 u84 84),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2830 63),(R Z7072 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z493,(R (R Z4392 u29 29) u93 93),Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5418 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2276,Z6012,Z2276,Z2276⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7526 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z669,(R Z4913 u84 84),Z669,Z669⟩,⟨(R u65 Z1704 65),(R (R Z5522 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6332,Z2434,Z2434⟩,⟨Z3359,(R Z7846 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,⟨Z917,(R Z5066 u84 84),Z917,Z917⟩,⟨(R u38 Z1931 38),Z5640,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2657,Z6869,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5220,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2157,Z5804,Z2157,Z2157⟩,⟨Z2888,(R (R Z7255 u28 28) u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z574 76),Z4421,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1360 31),(R Z5439 u117 117),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2304,Z6080,Z2304,Z2304⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7594 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4954,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,(R (R Z5549 u29 29) u93 93),Z1753,Z1753⟩,⟨(R Z2477 u64 64),Z6428,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3750,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R (R (R Z5110 u29 29) u84 84) u93 93),Z971,Z971⟩,⟨(R u71 Z2007 71),Z5677,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2716 u84 84),Z6942,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4140 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨Z2212,Z5838,Z2212,Z2212⟩,⟨Z2924,(R Z7343 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u76 Z591 76),Z4477,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5473,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2347,Z6168,Z2347,Z2347⟩,⟨(R u126 Z3198 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4976 u29 29) u93 93),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u99 Z1805 99),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2504,Z6513,Z2504,Z2504⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),Z5016,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u99 Z1849 99),Z5596,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2585,Z6676,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z308 7),Z3803,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z5149 u84 84),Z1079,Z1079⟩,⟨Z2073,(R Z5757 u117 117),Z2073,Z2073⟩,⟨(R u62 Z2787 62),Z7023,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4347,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1224,(R Z5288 u117 117),Z1224,Z1224⟩,⟨Z2253,Z5956,Z2253,Z2253⟩,⟨(R u121 Z2961 121),(R Z7452 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4668,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5499 u117 117),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2402,Z6264,Z2402,Z2402⟩,⟨Z3322,(R (R Z7764 u28 28) u52 52),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z5039,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1876 38),Z5625,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R Z2635 u52 52),(R Z6808 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1109,(R Z5176 u84 84),Z1109,Z1109⟩,⟨(R u121 Z2115 121),Z5781,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2837,Z7123,Z2837,Z2837⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4397 u29 29) u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u90 Z1328 90),(R (R Z5423 u29 29) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2280,Z6028,Z2280,Z2280⟩,⟨(R u57 Z3033 57),(R Z7566 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,Z4924,Z680,Z680⟩,⟨(R u38 Z1717 38),(R (R Z5526 u29 29) u93 93),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2449,Z6348,Z2449,Z2449⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z938,(R Z5071 u84 84),Z938,Z938⟩,⟨(R u38 Z1943 38),(R Z5648 u117 117),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2693,Z6880,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z364 71),Z3883,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5226 u29 29) u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2164,(R Z5812 u117 117),Z2164,Z2164⟩,⟨Z2908,Z7289,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z578 76),Z4431,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1388 u95 95),Z5445,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2316 u61 61),(R Z6096 u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3119 u122 122),(R Z7632 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),Z4959,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u102 102),(R (R Z5554 u29 29) u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2485,(R Z6444 u52 52),Z2485,Z2485⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5117 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5687,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2729,(R Z6961 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4197 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1193,Z5244,Z1193,Z1193⟩,⟨Z2222,Z5844,Z2222,Z2222⟩,⟨Z2928,(R Z7358 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u76 Z595 76),Z4561,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 Z1515 62),(R Z5477 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6184,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7727,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z774,Z4982,Z774,Z774⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5574 u29 29) u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u57 Z2509 57),(R Z6528 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z5021,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1853 99),Z5611,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2598,Z6692,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z315 7),Z3809,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5157 u84 84),Z1088,Z1088⟩,⟨(R Z2077 u102 102),Z5762,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z2809 126),Z7027,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4372 u29 29) u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1231 u84 84),Z5296,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2267 u12 12),Z5972,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z655,Z4704,Z655,Z655⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5512 u29 29) u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u63 Z2413 63),(R Z6288 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3326,(R (R Z7768 u28 28) u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z895 90),(R Z5052 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1888,Z5629,Z1888,Z1888⟩,⟨Z2643,(R Z6837 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5209,Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z5790,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2858,Z7163,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4404 u29 29) u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R Z5427 u29 29) u93 93) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u76 Z2284 76),Z6041,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3048 121),(R Z7578 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z691,Z4929,Z691,Z691⟩,⟨Z1727,(R (R Z5530 u29 29) u93 93),Z1727,Z1727⟩,⟨(R Z2453 u127 127),Z6380,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3385⟩⟩,⟨⟨⟨Z164,Z3725,Z164,Z164⟩,⟨Z943,(R Z5100 u84 84),Z943,Z943⟩,⟨(R u38 Z1950 38),Z5666,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2698,(R Z6907 u28 28),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4068 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5230 u29 29) u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2183 u122 122),Z5820,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2913,(R Z7322 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z583 76),Z4441,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1392 u95 95),Z5452,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2321 u61 61),Z6112,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7649 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4967 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u102 102),(R (R Z5559 u29 29) u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2491,Z6464,Z2491,Z2491⟩,Z3446⟩⟩,⟨⟨⟨Z259,Z3763,Z259,Z259⟩,⟨Z1027,(R Z5121 u84 84),Z1027,Z1027⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5691,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z2740 u61 61),(R Z6980 u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4203,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1199,Z5251,Z1199,Z1199⟩,⟨(R u99 Z2230 99),Z5854,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u57 Z2936 57),Z7384,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z599,(R Z4575 u117 117),Z599,Z599⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5482,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u62 Z2364 62),Z6212,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3301 126),(R Z7743 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4986,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1829,(R (R Z5579 u29 29) u93 93),Z1829,Z1829⟩,⟨(R u57 Z2525 57),(R Z6553 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37861 ok37861)
