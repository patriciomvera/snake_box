import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s36033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785695515344940) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 8855256905078282829868) (lf 11208532131) (lf 11208532131)) (node (lf 5973352457) (lf 1080981565829988436) (lf 5973352457) (lf 5973352457)) (node (lf 1062978719843958954) (lf 7969930263337716285448) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 105562445086784) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 8633941016587685855284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223437) (lf 1144042956669255786) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 7305649325995941199894) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 9329115236) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 918834387595395126) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1103503965234642976) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 7969930279830390702118) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 7896071240443822080028) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019870952112286) (lf 8633995066380284166208) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1859683) (lf 6124949611188743929864) (lf 1859683) (lf 1859683)) (lf 3539301))) (node (node (node (lf 1138823) (lf 864790088797028363) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 8633995055385167888428) (lf 12148121765) (lf 12148121765)) (node (lf 129206375243971) (lf 126451891093588) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438291535) (lf 7453151215494289850380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 112159514853452) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 1053941275965423668) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906966672) (lf 1103503963624030216) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1720444884563640414) (lf 1044917584304865302) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 139647037456504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751396) (lf 1008906378800791606) (lf 134152566751396) (lf 134152566751396)) (node (lf 14899822746) (lf 1103500667102363686) (lf 14899822746) (lf 14899822746)) (node (lf 3522869) (lf 882802291370393648) (lf 3522869) (lf 3522869))) (node (node (lf 87971467575444) (lf 85768618541084) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235326147) (lf 963875881427320896) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 7969669054559328321544) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3441009))) (node (node (node (lf 1409392645) (lf 1080962875676033076) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1008900882584829996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 9371981935014948159574) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057660081) (lf 7453205258689818394636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187979) (lf 9060679764) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 9371954894725486215220) (lf 11879702695) (lf 11879702695)) (node (lf 5704818709) (lf 1103472078591655956) (lf 5704818709) (lf 5704818709)) (node (lf 3260681) (lf 7969876233336327274528) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044238822162438) (lf 7084360458003596869660) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120705077) (lf 9371999931821271629878) (lf 8120705077) (lf 8120705077)) (node (lf 15101321431) (lf 1103503966308384816) (lf 15101321431) (lf 15101321431)) (node (lf 3211591) (lf 7969930297422576746566) (lf 3211591) (lf 3211591))) (node (node (lf 1302683) (lf 1008892086491807772) (lf 1302683) (lf 1302683)) (node (lf 112163408068740) (lf 1053947873974894656) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805189808295) (lf 6125057697579801018376) (lf 135805189808295) (lf 135805189808295)) (lf 3359103))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 1105927) (lf 1105927)) (node (lf 127555161325704) (lf 8486322028001467220020) (lf 127555161325704) (lf 127555161325704)) (node (lf 7449747535) (lf 1144037459111116896) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7674737324360576057356) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 1035951068658057312) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 837769591886659638) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 1103500666028621846) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 7969759141945038684196) (lf 3326231) (lf 3326231))) (node (node (lf 14563860617) (lf 819740900799725596) (lf 14563860617) (lf 14563860617)) (node (lf 12953542815) (lf 102262635135034) (lf 12953542815) (lf 12953542815)) (node (lf 9371954918370892693662) (lf 1103500669518282826) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490133)) (node (node (lf 123708011454623) (lf 1144000075715772444) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973270597) (lf 1008918474770874444) (lf 5973270597) (lf 5973270597)) (node (lf 8121032805) (lf 7969786148149640167432) (lf 8121032805) (lf 8121032805)) (lf 963856091224653852)))) (node (node (node (node (lf 155659) (lf 94567328940076) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 837764096744439852) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535097922191368) (lf 1035951066443415636) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 15906726061) (lf 8560262102494514708488) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 1008911878976176192) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 918833285667848244) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 1103464381204840456) (lf 7583965201) (lf 7583965201)) (node (lf 17114783959) (lf 7674728322658879438870) (lf 17114783959) (lf 17114783959))) (node (node (lf 7674638256168252833928) (lf 1080990361923141643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170899) (lf 1035927976699134006) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1103489671851704356) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440941) (lf 7969786166841337839658) (lf 3440941) (lf 3440941))) (node (node (lf 6862900449933387776138) (lf 8855301932278463594524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 1008911876090396736) (lf 1581121) (lf 1581121)) (node (lf 6778806307) (lf 7674476113383164837896) (lf 6778806307) (lf 6778806307)) (lf 3457383))) (node (node (node (lf 1204363) (lf 98965375320116) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1008900880974118956) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 1144042956669141076) (lf 15772278987) (lf 15772278987)) (node (lf 110621361578709332299202606) (lf 8559955859918876213260) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6346382602072256233604) (lf 112159515148364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 8265105214304626065460) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 1103464381473275916) (lf 5839167571) (lf 5839167571)) (node (lf 17114783967) (lf 7305649331493499338784) (lf 17114783967) (lf 17114783967))) (node (node (lf 46732801122309) (lf 7084324429206577840156) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 1008906380142968886) (lf 1499191) (lf 1499191)) (node (lf 794701) (lf 1103478677137915946) (lf 794701) (lf 794701)) (node (lf 3277113) (lf 972874283917967408) (lf 3277113) (lf 3277113))) (node (node (lf 1302559) (lf 85769960718364) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8634085138372831739968) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 5903651732698609958920) (lf 57731273482311) (lf 57731273482311)) (lf 3391859))) (node (node (node (lf 4630814725) (lf 98965375615028) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 1035922480349102124) (lf 11879637129) (lf 11879637129)) (node (lf 114912724033677) (lf 1144031961552978006) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506990543024) (lf 7231862344203410636812) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1695889) (lf 139647305891924) (lf 1695889) (lf 1695889)) (node (lf 1433767) (lf 98964100382772) (lf 1433767) (lf 1433767)) (node (lf 48934106587207) (lf 1103496267847827476) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244301) (lf 8560181050895361425440) (lf 3244301) (lf 3244301))) (node (node (lf 14429642899) (lf 8264952078723155656732) (lf 14429642899) (lf 14429642899)) (node (lf 171531867521076) (lf 864793388674187322) (lf 171531867521076) (lf 171531867521076)) (node (lf 123710025162959) (lf 1103492972534120516) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342663) (lf 8560262138778398425162) (lf 3342663) (lf 3342663))) (node (node (lf 1826975) (lf 1080949679992897564) (lf 1826975) (lf 1826975)) (node (lf 6912925767) (lf 963882476215369804) (lf 6912925767) (lf 6912925767)) (node (lf 9076843046387410583718) (lf 8560027915313891016712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473791))) (node (node (node (lf 581639) (lf 100064618807350) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9371765743541136310324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1144040757645852772) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1044912086746726412) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 1080987064931844192) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 7896071254737473241142) (lf 16174686381) (lf 16174686381)) (node (lf 119311441649815) (lf 1103469879971020826) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211553) (lf 7674737337554715590692) (lf 3211553) (lf 3211553))) (node (node (lf 14563942537) (lf 9371765730346996776988) (lf 14563942537) (lf 14563942537)) (node (lf 17114341559) (lf 1008908577824047162) (lf 17114341559) (lf 17114341559)) (node (lf 53332689952801) (lf 1103509466014089296) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)) (node (node (lf 106113677893777) (lf 8264952087519248678956) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047094343) (lf 112158239916108) (lf 7047094343) (lf 7047094343)) (node (lf 1925227) (lf 7674728314962298044424) (lf 1925227) (lf 1925227)) (lf 85771235917852)))) (node (node (node (node (lf 548883) (lf 94567060668460) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 864785693166534700) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 1144037459110920276) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1080994218401956012) (lf 5682263784414951669772) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 24740957888517) (lf 1053947874981527616) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055082509) (lf 8633995059783214399540) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 1103473177297993736) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577650871) (lf 8191246163922941165590) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1144040758250029158) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1144014369366638646) (lf 12550824099) (lf 12550824099)) (node (lf 8120901717) (lf 1103503965503078436) (lf 8120901717) (lf 8120901717)) (node (lf 3211569) (lf 7969885246033140170794) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 8265060165114212745244) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953452704) (lf 1080969471202066496) (lf 12953452704) (lf 12953452704)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331)) (lf 3457387))) (node (node (node (lf 1597587) (lf 1008905281906409524) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 1080958476085788716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1008923970986836054) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 8559964867118130970636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980775231620) (lf 9060515924) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 8855401024664405458996) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1103478675124649996) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 7305658338692754096160) (lf 3293443) (lf 3293443))) (node (node (lf 10537312389) (lf 774704904525938716) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 1080963973644058678) (lf 100617327796375) (lf 100617327796375)) (node (lf 630813) (lf 1103500667370799146) (lf 630813) (lf 630813)) (node (lf 3440955) (lf 8560181070686570725444) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 8486466129995403804700) (lf 2080595991) (lf 2080595991)) (node (lf 5704884293) (lf 1035933474257403968) (lf 5704884293) (lf 5704884293)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 918834388602028086) (lf 13221568645) (lf 13221568645)) (node (lf 15637815461) (lf 9372026947921477763116) (lf 15637815461) (lf 15637815461)) (node (lf 936861435992506508) (lf 123153356193888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 7231889365801174908940) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1035945568885194763) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1035926878395613236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 1103469879702585366) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 8560226086891635212320) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 8855247889082935050268) (lf 118209782145171) (lf 118209782145171)) (node (lf 172627285327898) (lf 864793391090106426) (lf 172627285327898) (lf 172627285327898)) (node (lf 140202833862815) (lf 1103509465208782916) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162443) (lf 1044953868188581976) (lf 3162443) (lf 3162443))) (node (node (lf 10625756967207516225564) (lf 8855473069064303984668) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127008023044291) (lf 1053954470104957004) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 7969741112153366380552) (lf 62129454243941) (lf 62129454243941)) (lf 774704907143184412))) (node (node (node (lf 1630343) (lf 864793392096739386) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8855274923874838855732) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 131949449314404) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 7969732111551181389844) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 123154631426144) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 8633941017687197483062) (lf 12953460881) (lf 12953460881)) (node (lf 135804653068439) (lf 1103509462390210586) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 8560262117887677497380) (lf 3195173) (lf 3195173))) (node (node (lf 118757323341960) (lf 837755299309240348) (lf 118757323341960) (lf 118757323341960)) (node (lf 12550856863) (lf 8855491099955487916090) (lf 12550856863) (lf 12550856863)) (node (lf 123710025179297) (lf 134704670818392) (lf 123710025179297) (lf 123710025179297)) (lf 3318163)) (node (node (lf 15100813457) (lf 8855247897879028072492) (lf 15100813457) (lf 15100813457)) (node (lf 7047012361) (lf 1053954471044661324) (lf 7047012361) (lf 7047012361)) (node (lf 1630363545428901930) (lf 7453376393276635529224) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1053928083772227612)))) (node (node (node (node (lf 1138821) (lf 819754091852234759) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 918828887621337132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455107) (lf 8053882964) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574799) (lf 6272559594774731063308) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000834017446539126980612) (lf 105561169854475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 963869282075836468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353681) (lf 1103490769484300296) (lf 132506252353681) (lf 132506252353681)) (node (lf 1693419988264484952) (lf 936831193247776790) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013723795) (lf 128650914381835) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 8634040096878999814198) (lf 3557187605) (lf 3557187605)) (node (lf 14967005339) (lf 1103478676869480486) (lf 14967005339) (lf 14967005339)) (node (lf 3375413) (lf 8560262121186212380714) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 8855355975473992138780) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 963875880085143616) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 7231799291609604079624) (lf 55531981545509) (lf 55531981545509)) (lf 3309935))) (node (node (node (lf 872488965) (lf 1035926879402246196) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 8855401020266358947884) (lf 12282355879) (lf 12282355879)) (node (lf 5167947789) (lf 117655798054998) (lf 5167947789) (lf 5167947789)) (node (lf 1657386792662138928) (lf 6125039685380314759180) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 253963) (lf 126453166162004) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 8486511179185817124916) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1103496267310956556) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 8560054950105794822176) (lf 3383707) (lf 3383707))) (node (node (lf 810733704834072708) (lf 774704905868115996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 8855473083357955145782) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364418639) (lf 1103489672657010736) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408193) (lf 8560262135479863541828) (lf 3408193) (lf 3408193))) (node (node (lf 10805829783) (lf 1008892085149630492) (lf 10805829783) (lf 10805829783)) (node (lf 13691822274) (lf 1144019866924908608) (lf 13691822274) (lf 13691822274)) (node (lf 128108608643271) (lf 7453205256490795139080) (lf 128108608643271) (lf 128108608643271)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 1008906381149601846) (lf 11074183301) (lf 11074183301)) (node (lf 127555161342116) (lf 819754093865517108) (lf 127555161342116) (lf 127555161342116)) (node (lf 1695823) (lf 1053965466160939104) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 7969786150348663422988) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 1144031962157006934) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 9371999930721760002100) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1103478675795738646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 1044923081863004192) (lf 3211543) (lf 3211543))) (node (node (lf 10134659209) (lf 7527091322972686172188) (lf 10134659209) (lf 10134659209)) (node (lf 12550758555) (lf 1008908577555513402) (lf 12550758555) (lf 12550758555)) (node (lf 17114587343) (lf 1103503967784779846) (lf 17114587343) (lf 17114587343)) (lf 3342673)) (node (node (lf 106113677910173) (lf 1053928082765594652) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035945575395639430) (lf 963882478497087564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161895) (lf 7453250292487068925960) (lf 7584161895) (lf 7584161895)) (lf 864776899690758172))) (node (node (node (lf 1187977) (lf 102262634921995) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 7896071253637961613364) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 1080990362460094566) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7305631311597431685142) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 131950455947364) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 918834385179476022) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076770979996205891734) (lf 1103489671583268896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260711) (lf 7674737338654227218470) (lf 3260711) (lf 3260711))) (node (node (lf 32437673631771) (lf 837755300651417628) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114259631) (lf 918839882737614912) (lf 17114259631) (lf 17114259631)) (node (lf 123709958062240) (lf 5460866824533992112136) (lf 123709958062240) (lf 123709958062240)) (lf 3391845)) (node (node (lf 1335331) (lf 819749695819005996) (lf 1335331) (lf 1335331)) (node (lf 7047159877) (lf 1008923970718318676) (lf 7047159877) (lf 7047159877)) (node (lf 129207851638955) (lf 891787500392595464) (lf 129207851638955) (lf 129207851638955)) (lf 85769960259595))))) (node (node (node (node (node (lf 155653) (lf 864785695783780396) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 819749698234925100) (lf 11476967587) (lf 11476967587)) (node (lf 7047094281) (lf 117655797940308) (lf 7047094281) (lf 7047094281)) (node (lf 129207784521898) (lf 8560226073697495678984) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 614411) (lf 963875882433953856) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 8855301945472603127860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965261) (lf 1144046255204139120) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 7674584207470803320854) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 139647037456484) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 963870381587464246) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 1103509462792863776) (lf 5973401685) (lf 5973401685)) (node (lf 3309867) (lf 8560226090190170095654) (lf 3309867) (lf 3309867))) (node (node (lf 10537361555) (lf 8265006121918684200988) (lf 10537361555) (lf 10537361555)) (node (lf 1144019870952046750) (lf 8855355995265201438784) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 6913040483) (lf 6272523563778688778248) (lf 6913040483) (lf 6913040483)) (lf 3359079))) (node (node (node (lf 1204359) (lf 864790093830291508) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 918828890037256236) (lf 11611185285) (lf 11611185285)) (node (lf 15772262603) (lf 1144040757645852756) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 7674512144379207122956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093893) (lf 112159246549068) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 1080962874132299828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 1103509461182251016) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 210015244697710) (lf 6272613645666841002010) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1220629) (lf 139646433427467) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 8486511180285328752694) (lf 134152566751380) (lf 134152566751380)) (node (lf 14094516378) (lf 1103503965637296166) (lf 14094516378) (lf 14094516378)) (node (lf 3178809) (lf 7969885249331675054128) (lf 3178809) (lf 3178809))) (node (node (lf 87971467575436) (lf 1035913683047972892) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624729795) (lf 9371909865326282195008) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 8191029983444245594120) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457393))) (node (node (node (lf 2483134469) (lf 1080962875944468532) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 9371954890327439704108) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 1053959968602800214) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 7674566187574735667212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187975) (lf 8053751819) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 1035926877187637300) (lf 1450159) (lf 1450159)) (node (lf 12544182333624451366932) (lf 1103478675661520916) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293449) (lf 882793495277371424) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291965446) (lf 7527082315773431414812) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 171528109342772) (lf 1080963974181027894) (lf 171528109342772) (lf 171528109342772)) (node (lf 15101321423) (lf 1103509463866605616) (lf 15101321423) (lf 15101321423)) (node (lf 3227975) (lf 8560226107782356140102) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 9371954881531346681884) (lf 14966579355) (lf 14966579355)) (node (lf 13691822212) (lf 9371999937318829768768) (lf 13691822212) (lf 13691822212)) (node (lf 1108013067185963206) (lf 7231862342004387381256) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3383707))) (node (node (node (lf 73735) (lf 1053942377423388726) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8633895980591412068404) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1053968763756265572) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7969885229540465754124) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1035951066443415563) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 9371783759039157452854) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653084887) (lf 1103503964563554326) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195163) (lf 7969786163542802956324) (lf 3195163) (lf 3195163))) (node (node (lf 10805747849) (lf 8633895967397272535068) (lf 10805747849) (lf 10805747849)) (node (lf 17114341563) (lf 963872581550260282) (lf 17114341563) (lf 17114341563)) (node (lf 1843297) (lf 1103509465611436106) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 10805813393) (lf 6715425585324827770924) (lf 10805813393) (lf 10805813393)) (node (lf 7047012421) (lf 9371954907919625748556) (lf 7047012421) (lf 7047012421)) (node (lf 8121098345) (lf 8560081958509419560968) (lf 8121098345) (lf 8121098345)) (lf 1008892087498440732)))) (node (node (node (node (lf 286731) (lf 1035922481624170540) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 864785692092792876) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593296392) (lf 1053965465221333076) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16175177933) (lf 972852293685411848) (lf 16175177933) (lf 16175177933))) (node (node (lf 1663115) (lf 105562176782400) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8265060178308352278580) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 1103466580228128776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783927) (lf 7969876227838769135638) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 126452897874022) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1053942375477051446) (lf 12550856883) (lf 12550856883)) (node (lf 8120901719) (lf 1103490771363348516) (lf 8120901719) (lf 8120901719)) (node (lf 3457325) (lf 7674728333653995716650) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 864776898415689756) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 105559827841088) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 8559919828922833928200) (lf 7181492323) (lf 7181492323)) (lf 3359083))) (node (node (node (lf 1335435) (lf 963869285364187188) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 94564711563308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772246211) (lf 131949449314388) (lf 15772246211) (lf 15772246211)) (node (lf 110621361574202983892762670) (lf 666609718046916620) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7526974222789667537028) (lf 117656804573268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 963869283015376948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761491) (lf 1103466580496564236) (lf 1761491) (lf 1761491)) (node (lf 17114775774) (lf 7674584212968361459744) (lf 17114775774) (lf 17114775774))) (node (node (lf 10537312403) (lf 7527046286976412385308) (lf 10537312403) (lf 10537312403)) (node (lf 3691307031) (lf 9371954895824997842998) (lf 3691307031) (lf 3691307031)) (node (lf 794653) (lf 1103489672254357546) (lf 794653) (lf 794653)) (node (lf 3309881) (lf 1044931877956026416) (lf 3309881) (lf 3309881))) (node (node (lf 2214846491) (lf 1144000075715477532) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8855446067257749012544) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 6272586614173472079880) (lf 61029942616135) (lf 61029942616135)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 1144013270459334708) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 8855491092258906521644) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323533) (lf 1035951066443448416) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506722107568) (lf 7305649320498383061004) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1302667) (lf 1008923973335646294) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1144013269855141940) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1103500665894404116) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 891800694532128800) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 810733701544968220) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 8265006138411358617658) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 1103496271069052996) (lf 140202833862871) (lf 140202833862871)) (node (lf 3408201) (lf 8560289160376162697290) (lf 3408201) (lf 3408201))) (node (node (lf 1318945) (lf 85769960849436) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1008918473160163404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108013067185733798) (lf 7231871349203642138632) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3506559))) (node (node (node (lf 1122439) (lf 100063611633675) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 837768492375031860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1080992560946430052) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 6272586620770541846548) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 123153356161031) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 8265006136212335362102) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 1103489671180615706) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244321) (lf 7969885242734605287460) (lf 3244321) (lf 3244321))) (node (node (lf 87970997764232) (lf 7084387479601361141788) (lf 87970997764232) (lf 87970997764232)) (node (lf 17114341551) (lf 1008908579166224442) (lf 17114341551) (lf 17114341551)) (node (lf 6510223393) (lf 134704133947472) (lf 6510223393) (lf 6510223393)) (lf 3195229)) (node (node (lf 123705863938193) (lf 810742497637990444) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399625) (lf 8634112166567665778764) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 7969876220142187741192) (lf 61030076604459) (lf 61030076604459)) (lf 1035913685262712860)))) (node (node (node (node (lf 548899) (lf 94566053412875) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8633941012189639344172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 126450683117652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 5903624713299868942348) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 42334217805837) (lf 1080969472745799744) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 8855355988668131672116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353741) (lf 1103475376321282056) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144050110474928310) (lf 8560181045397803286550) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10403094675) (lf 1144040757645852683) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 8265105215404137693238) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 1103509463061299236) (lf 8120967257) (lf 8120967257)) (node (lf 3244337) (lf 8191246174918057443370) (lf 3244337) (lf 3244337))) (node (node (lf 1946378261) (lf 918820092602056732) (lf 1946378261) (lf 1946378261)) (node (lf 1597507) (lf 105561170018368) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 6051207670890045292552) (lf 15772442819) (lf 15772442819)) (lf 3539307))) (node (node (node (lf 1597603) (lf 98965107015732) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 94566053740588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1008923972329013334) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 6272586616372495335436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 9328951380) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 963869284357554228) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 1103489670241091596) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 7674593220167616217120) (lf 3318163) (lf 3318163))) (node (node (lf 12147990677) (lf 8486276978811053899804) (lf 12147990677) (lf 12147990677)) (node (lf 12282290327) (lf 100063612010550) (lf 12282290327) (lf 12282290327)) (node (lf 1567305452520833052) (lf 1103503965905731626) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 3473723) (lf 8560199085085080240196) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 8855401011470265925660) (lf 6375596059) (lf 6375596059)) (node (lf 6778626117) (lf 1053947873035321408) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798918) (lf 6272613635771236352008) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 100064618512438) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 1144008871808794668) (lf 15637717129) (lf 15637717129)) (node (lf 1062963875027697804) (lf 1144037459110953056) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811091) (lf 7674611223571009454092) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 1080981567373705302) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678124) (lf 9371981916323250487348) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232641470487) (lf 1103472078725873686) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 936836690805915680) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 810733702887145500) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414162721943142426) (lf 918836584202731578) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967038159) (lf 134703328641092) (lf 14967038159) (lf 14967038159)) (node (lf 3195211) (lf 1044957166723465310) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516225552) (lf 1035913684256079900) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023109831) (lf 1080976068271833164) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 8191102041038283653128) (lf 66527500755045) (lf 66527500755045)) (lf 810733704162213916))) (node (node (node (lf 1122313) (lf 102263641767994) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 837768494790950964) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 1144046255204073572) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 8560027921910960783380) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 1144037459715145824) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 8855301946572114755638) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002144061571270) (lf 1103472079396962336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 118757994446984) (lf 8486340029205837201436) (lf 118757994446984) (lf 118757994446984)) (node (lf 17114292407) (lf 1053944575440011322) (lf 17114292407) (lf 17114292407)) (node (lf 123710025113761) (lf 1103509466953613406) (lf 123710025113761) (lf 123710025113761)) (lf 3342687)) (node (node (lf 15101075617) (lf 810742498980167724) (lf 15101075617) (lf 15101075617)) (node (lf 5973352517) (lf 1080976068808933452) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 7674737322161552801800) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1080949681804935196)))) (node (node (node (node (lf 1204357) (lf 819754097288069172) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 7896125292435443646508) (lf 11611185315) (lf 11611185315)) (node (lf 13893214411) (lf 139646433263700) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574767) (lf 6493920523659648335884) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293082253) (lf 105562445381696) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1008905279020630068) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670284) (lf 1103492968507588616) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007277) (lf 8560262110191096102934) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 131950456012912) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 8855401025763917086774) (lf 3557072917) (lf 3557072917)) (node (lf 14966939803) (lf 1103489671985922086) (lf 14966939803) (lf 14966939803)) (node (lf 3391797) (lf 8560289142783976652842) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 918820093944234012) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 8486466149786613104704) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 7305586267904576503816) (lf 57731139018789) (lf 57731139018789)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 1035926879670681652) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 963864886311043116) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 1144031961552814166) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792661942320) (lf 6272613637970259607564) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385055) (lf 128651921014868) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 8634085131775761973300) (lf 7449468971) (lf 7449468971)) (node (lf 5973385285) (lf 1103500665357533196) (lf 5973385285) (lf 5973385285)) (node (lf 3178761) (lf 8560081971703559094304) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 9371720694350722990108) (lf 1237015) (lf 1237015)) (node (lf 4362526773) (lf 1035927977907241014) (lf 4362526773) (lf 4362526773)) (node (lf 69825364418591) (lf 1103490772168654896) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522881) (lf 8560289157077627813956) (lf 3522881) (lf 3522881))) (node (node (lf 1319071) (lf 8486511165991677591580) (lf 1319071) (lf 1319071)) (node (lf 112163408068740) (lf 8634112159970596012096) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805324288199) (lf 7674566185375712411656) (lf 135805324288199) (lf 135805324288199)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1008906381418037302) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881714614408) (lf 7896026217641687826484) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 9371999954911015813216) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 7674728317161321299980) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 1144031962425442390) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 1080962874669400116) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 1103489670912180246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 7231871364596804927524) (lf 3227927) (lf 3227927))) (node (node (lf 14563860629) (lf 819740899725983772) (lf 14563860629) (lf 14563860629)) (node (lf 102816283967642) (lf 102261292957754) (lf 102816283967642) (lf 102816283967642)) (node (lf 17114587295) (lf 1103509465343000646) (lf 17114587295) (lf 17114587295)) (lf 3375445)) (node (node (lf 123705863954589) (lf 9371999917527620468764) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035945575865442438) (lf 1008918473428697164) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121032807) (lf 7674611221371986198536) (lf 8121032807) (lf 8121032807)) (lf 918820095219302428))) (node (node (node (lf 1138699) (lf 1144016568994218042) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 8265006135112823734324) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 1144040757646000230) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 7674566193072293806102) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 131950724382820) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8265060179407863906358) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1103490771094913056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309863) (lf 7969885243834116915238) (lf 3309863) (lf 3309863))) (node (node (lf 10404224882845061103626) (lf 9371783744745506291740) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17114259615) (lf 8265060184905422045248) (lf 17114259615) (lf 17114259615)) (node (lf 123709957996704) (lf 5534653800828964536328) (lf 123709957996704) (lf 123709957996704)) (lf 3424613)) (node (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 5973254153) (lf 117654455763028) (lf 5973254153) (lf 5973254153)) (node (lf 129758144512202) (lf 7674755336560062316552) (lf 129758144512202) (lf 129758144512202)) (lf 85771236081692))))) (node (node (node (node (node (lf 286725) (lf 94567060373548) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 9371765739143089799212) (lf 12013838499) (lf 12013838499)) (node (lf 7047159817) (lf 1144031961552699476) (lf 7047159817) (lf 7047159817)) (node (lf 16175177963) (lf 936823496666382344) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155211) (lf 963875882702389312) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 864790092555223092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192781) (lf 1103458883646619656) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 7674593214670058078230) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 1053968763756265483) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 1008906378532257846) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 1103473179177041956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375405) (lf 8560262118987189125158) (lf 3375405) (lf 3375405))) (node (node (lf 12550643867) (lf 864776897073512476) (lf 12550643867) (lf 12550643867)) (node (lf 1144019870683611294) (lf 918839885153534016) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 7181475939) (lf 7231754255613330292744) (lf 7181475939) (lf 7181475939)) (lf 3408231))) (node (node (node (lf 1335431) (lf 918833289090400308) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 9371864818334892130348) (lf 12148056197) (lf 12148056197)) (node (lf 13893198019) (lf 1080992560946430036) (lf 13893198019) (lf 13893198019)) (node (lf 110620845065368920025317422) (lf 7969660049559096819724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552835717) (lf 1035940071326973963) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 98964100251700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898653840) (lf 134699302109192) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 210015244697694) (lf 8560262112390119358490) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 46732801122323) (lf 6715389547731715719196) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098977826827436180) (lf 8634085132875273601078) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122059885199514) (lf 1103509463195516966) (lf 122059885199514) (lf 122059885199514)) (node (lf 3211577) (lf 7969930285327948841008) (lf 3211577) (lf 3211577))) (node (node (lf 86321998758028) (lf 1053928081825890332) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 1008911876358930496) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 8559964864919107715080) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 98965107179572) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 1035922479141126188) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 1080981566367072342) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506990739664) (lf 7969714092754625363980) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1302673) (lf 9329115220) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1053941275965554740) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 7674737335355692335136) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 810733700471226396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 171531867439156) (lf 9372026953419035902006) (lf 171531867439156) (lf 171531867439156)) (node (lf 17114603743) (lf 134701986463792) (lf 17114603743) (lf 17114603743)) (node (lf 3260743) (lf 8560262136579375169606) (lf 3260743) (lf 3260743))) (node (node (lf 1302679) (lf 1035913683048103964) (lf 1302679) (lf 1302679)) (node (lf 1630279) (lf 1080969471739166784) (lf 1630279) (lf 1630279)) (node (lf 1108013067185963174) (lf 7305649318299359805448) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3408255))) (node (node (node (lf 188423) (lf 1053942377691824182) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 8855256909476329340980) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1080990361923141732) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 8560226075896518934540) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1035951068926492768) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 7527136373262611120182) (lf 12953460909) (lf 12953460909)) (node (lf 122610110881943) (lf 1103509462121775126) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083))) (node (node (lf 14563942549) (lf 8855256896282189807644) (lf 14563942549) (lf 14563942549)) (node (lf 12953510063) (lf 8855401027962940342330) (lf 12953510063) (lf 12953510063)) (node (lf 53332690018385) (lf 1103500669920936016) (lf 53332690018385) (lf 53332690018385)) (lf 3408215)) (node (node (lf 12953329821) (lf 810742496564248620) (lf 12953329821) (lf 12953329821)) (node (lf 4765294601) (lf 1035940071327170636) (lf 4765294601) (lf 4765294601)) (node (lf 16175145191) (lf 7305793433487435923464) (lf 16175145191) (lf 16175145191)) (lf 1008892087766876188)))) (node (node (node (node (lf 548875) (lf 1053936880133685292) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 7896071249239915102252) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098593280008) (lf 1080987063388209236) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175177901) (lf 1044909887723470856) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155085) (lf 105562445217856) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 918833286741590068) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 1103469878763061256) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 8560172038198548529174) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 126451891093515) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1080963973643927606) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 1103496268921569316) (lf 6510288981) (lf 6510288981)) (node (lf 3522861) (lf 8560172049193664806954) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 9371810766343270563868) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 1035933474257272896) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 630578722004631560) (lf 15772475619) (lf 15772475619)) (lf 3391851))) (node (node (node (lf 1597579) (lf 963869285632622644) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1035922479140995116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634004080183119200394) (lf 1144046255204073556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 5903633720499123699724) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 123154362794068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 8486466143189543338036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1103469879031496716) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 7969732118148251156512) (lf 3195139) (lf 3195139))) (node (node (lf 12147925139) (lf 774704903452196892) (lf 12147925139) (lf 12147925139)) (node (lf 12282388647) (lf 1035927976699265078) (lf 12282388647) (lf 12282388647)) (node (lf 696397) (lf 1103490771766001706) (lf 696397) (lf 696397)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 8265105201110486532124) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1008911877701107776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 7674539163777948139528) (lf 61029942616103) (lf 61029942616103)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 864791193073483830) (lf 10000343173) (lf 10000343173)) (node (lf 15637733513) (lf 1053936878858616876) (lf 15637733513) (lf 15637733513)) (node (lf 130305886822541) (lf 1053965465221365856) (lf 130305886822541) (lf 130305886822541)) (node (lf 1085497268139327664) (lf 7969732107153134878732) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1433739) (lf 117656804687958) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 8634112153373526245428) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1103509461987557396) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 8560199065293870940192) (lf 3211535) (lf 3211535))) (node (node (lf 14429708439) (lf 8486313007608072929308) (lf 14429708439) (lf 14429708439)) (node (lf 172627285393450) (lf 864793389747929146) (lf 172627285393450) (lf 172627285393450)) (node (lf 123710025162911) (lf 1103500669115629636) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457353) (lf 8560262142076933308496) (lf 3457353) (lf 3457353))) (node (node (lf 10625612834976808796176) (lf 1144000075715608604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 118211393151171) (lf 112156897607756) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108012517094375590) (lf 7305658325498614562824) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539327))) (node (node (node (lf 1237127) (lf 100064887242806) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 8264979113515059462196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 128650914381924) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 6272613642368306118676) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 123154362990688) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 864791190724673590) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068487) (lf 1103490770692259866) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 8560181053094384680996) (lf 3277089) (lf 3277089))) (node (node (lf 972865490509791368) (lf 837755298235498524) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 17114341535) (lf 102262635266106) (lf 17114341535) (lf 17114341535)) (node (lf 53332287299617) (lf 1103503968992739416) (lf 53332287299617) (lf 53332287299617)) (lf 3162463)) (node (node (lf 123708011454621) (lf 8486313016404165951532) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047159879) (lf 1035940072535146572) (lf 7047159879) (lf 7047159879)) (node (lf 1630363545429098570) (lf 8560172030501967134728) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035913683047514123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567329103916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864785694508711980) (lf 1351717) (lf 1351717)) (node (lf 12175328513094859710474) (lf 128649974808660) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 69826572574827) (lf 6051198665889813790732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 80999653353768227677749252) (lf 105561169854471) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 918833288083767348) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085556881) (lf 1103478674856214536) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147497) (lf 7969930271034297679894) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161191059) (lf 1080992562758418538) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 963870382527004726) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 134701181157412) (lf 15101272279) (lf 15101272279)) (node (lf 3260721) (lf 8560181056392919564330) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 8486421093999130017820) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1144019866924777536) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 6124994647185017716744) (lf 15772442787) (lf 15772442787)) (lf 3162479))) (node (node (node (lf 7158066364012550996100) (lf 98962757812235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 1144008871808499756) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 9371954913417183887446) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 8559982881516640485388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385041) (lf 126452897726548) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 9371909858729212428340) (lf 3288719399) (lf 3288719399)) (node (lf 5704933445) (lf 1103490769752735756) (lf 5704933445) (lf 5704933445)) (node (lf 3350935) (lf 8560036935707285307424) (lf 3350935) (lf 3350935))) (node (node (lf 12147925125) (lf 8633850931400998748188) (lf 12147925125) (lf 12147925125)) (node (lf 16577388711) (lf 1144014369366769718) (lf 16577388711) (lf 16577388711)) (node (lf 1826911) (lf 1103509463463952426) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 7969930296323065118788) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 963856090218020892) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 1080969471202197568) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563847118798886) (lf 7231844327605877866504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 963870384875814966) (lf 11074117765) (lf 11074117765)) (node (lf 15637815433) (lf 7084369478396991160372) (lf 15637815433) (lf 15637815433)) (node (lf 1062962225558880396) (lf 8855473106447699329120) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 7969759128750899150860) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 117656804851798) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 8855491096656953032756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 47834326425623) (lf 1103473178237517846) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 8560262115688654241824) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 9371756723147742019612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824107) (lf 918836586618650682) (lf 12550824107) (lf 12550824107)) (node (lf 17114587351) (lf 1103496271203270726) (lf 17114587351) (lf 17114587351)) (lf 3244363)) (node (node (lf 10625756967207516209168) (lf 9371981903129110954012) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 963883583311200390) (lf 112158239785036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274597) (lf 8560036922513145774088) (lf 7047274597) (lf 7047274597)) (lf 819740903148535836))) (node (node (node (lf 1188959098322862084) (lf 1035930175722176523) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102815948431523) (lf 7527136372163099492404) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 139646433427556) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 8560172037099036901396) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 126450683117579) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 864791192066850870) (lf 16174686353) (lf 16174686353)) (node (lf 8191327264458147414166) (lf 1103473178908606496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559))) (node (node (lf 118757994430600) (lf 8633913981795782049820) (lf 118757994430600) (lf 118757994430600)) (node (lf 17114292399) (lf 1080966173204283450) (lf 17114292399) (lf 17114292399)) (node (lf 123709622460577) (lf 134705073471582) (lf 123709622460577) (lf 123709622460577)) (lf 3514795)) (node (node (lf 123708011454609) (lf 9371756731943835041836) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047094341) (lf 9372026965513663807564) (lf 7047094341) (lf 7047094341)) (node (lf 130307900334283) (lf 7969885227341442498568) (lf 130307900334283) (lf 130307900334283)) (lf 85769960259591)))) (node (node (node (node (lf 1335429) (lf 819754091852234763) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 8265060173910305767468) (lf 12148056227) (lf 12148056227)) (node (lf 129206509478091) (lf 1053968763756265556) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324327) (lf 7231790286609372577804) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479126669) (lf 1144019867529101376) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 98962758074420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 1103496267042521096) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1999084) (lf 972859990266806294) (lf 1999084) (lf 1999084))) (node (node (lf 12013756563) (lf 131949449314315) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 963870383869182006) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14899888330) (lf 1103490771497566246) (lf 14899888330) (lf 14899888330)) (node (lf 3424565) (lf 7305793455477668479024) (lf 3424565) (lf 3424565))) (node (node (lf 88521223348365) (lf 9371864809538799108124) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 8634040102376557953088) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 7453160220494521352200) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375473))) (node (node (node (lf 2483101701) (lf 1053941277911760948) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 1008900881242652716) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323595) (lf 8634112172065223917654) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792259289136) (lf 7231844329804901122060) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 647199) (lf 131950455947348) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 8855446060660679245876) (lf 7449468967) (lf 7449468967)) (node (lf 5973385237) (lf 1103503963892465676) (lf 5973385237) (lf 5973385237)) (node (lf 3211529) (lf 7305793446681575456800) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 6715425576528734748700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120623157) (lf 8855491097756464660534) (lf 8120623157) (lf 8120623157)) (node (lf 12913153249393488019486) (lf 1103496269726875696) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 1044942873072304196) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 8634085118581622439964) (lf 14966595743) (lf 14966595743)) (node (lf 112163408068740) (lf 1035933475465379904) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608413863) (lf 8560009900915381501960) (lf 128108608413863) (lf 128108608413863)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 100064618643510) (lf 13221798021) (lf 13221798021)) (node (lf 127554490237064) (lf 8264961099116549947444) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436465223) (lf 1080987063925211232) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 7969876222341210996748) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 123154362826848) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 9372026952319524274228) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511405016791359471638) (lf 1103490770423824406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 10805764233) (lf 7896026204447548293148) (lf 10805764233) (lf 10805764233)) (node (lf 12953542839) (lf 1053944574500307002) (lf 12953542839) (lf 12953542839)) (node (lf 140202699579599) (lf 134703462858822) (lf 140202699579599) (lf 140202699579599)) (lf 3391829)) (node (node (lf 12953329823) (lf 1080949680529866780) (lf 12953329823) (lf 12953329823)) (node (lf 8486466157489704943750) (lf 8486511192379956658252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 7969759126551875895304) (lf 66528037642341) (lf 66528037642341)) (lf 85770967351324))) (node (node (node (lf 106507) (lf 918839886160166976) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 864790091213045812) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965263) (lf 1080992561483350122) (lf 7583965263) (lf 7583965263)) (node (lf 8523800663) (lf 8560009908611962896406) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 9060679780) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 918834386253217846) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1103496268653133856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326247) (lf 8191246172719034187814) (lf 3326247) (lf 3326247))) (node (node (lf 102815008792731) (lf 7527136358968959959068) (lf 102815008792731) (lf 102815008792731)) (node (lf 864793395251757214) (lf 918839883811356736) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1013431976446263456) (lf 5682227753418909384712) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457381)) (node (node (lf 2885984291) (lf 819749696892747820) (lf 2885984291) (lf 2885984291)) (node (lf 7046995977) (lf 1035945568885194836) (lf 7046995977) (lf 7046995977)) (node (lf 129758144512170) (lf 7969903241739952013320) (lf 129758144512170) (lf 129758144512170)) (lf 810742500255236140))))) (node (node (node (node (node (lf 548869) (lf 94567328809004) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 837764094328520748) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098593296452) (lf 123152013983828) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906726093) (lf 8191327221019652587528) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269899) (lf 1008911878707740736) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 9371810779537410097204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096337) (lf 1103463281693196296) (lf 7584096337) (lf 7584096337)) (node (lf 17114783975) (lf 7305793441184017317910) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027202705) (lf 1080990363466727526) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 100062269702198) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 1103478676735262756) (lf 6510288983) (lf 6510288983)) (node (lf 3391789) (lf 972868786359828518) (lf 3391789) (lf 3391789))) (node (node (lf 12550660251) (lf 8633941003393546321948) (lf 12550660251) (lf 12550660251)) (node (lf 1144016572148727966) (lf 963875879145603136) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 6778806339) (lf 7453115184498247565320) (lf 6778806339) (lf 6778806339)) (lf 3424615))) (node (node (node (lf 1597575) (lf 98965106884660) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 963864884029325356) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206509461699) (lf 128650914381908) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361578709332567638062) (lf 8191020978444014092300) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 112711552966797) (lf 112158239719435) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 1144013269855010868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 210015244632158) (lf 1044919783328120858) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 46732801187861) (lf 6862963500321660567580) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566636692) (lf 8855446061760190873654) (lf 134152566636692) (lf 134152566636692)) (node (lf 794709) (lf 134701315375142) (lf 794709) (lf 794709)) (node (lf 3227961) (lf 8560262124484747264048) (lf 3227961) (lf 3227961))) (node (node (lf 87971467526284) (lf 1080949679992766492) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235342531) (lf 8486511185782886891584) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 675614718278418440) (lf 1892455) (lf 1892455)) (lf 3359091))) (node (node (node (lf 4630683653) (lf 98964099989515) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 94566053871660) (lf 15637733541) (lf 15637733541)) (node (lf 130306155323589) (lf 9372026971011221946454) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506990739632) (lf 8560009903114404757516) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1433745) (lf 139647037456468) (lf 1433745) (lf 1433745)) (node (lf 1433771) (lf 1080962874132430900) (lf 1433771) (lf 1433771)) (node (lf 52232775721043) (lf 1103490770289606676) (lf 52232775721043) (lf 52232775721043)) (node (lf 3195149) (lf 7969885240535582031904) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 7896017197248293535772) (lf 12282159251) (lf 12282159251)) (node (lf 171531867521078) (lf 1144014369366933558) (lf 171531867521078) (lf 171531867521078)) (node (lf 15101321375) (lf 1103490773510832196) (lf 15101321375) (lf 15101321375)) (node (lf 3293511) (lf 1044943972583931974) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 1053928081826021404) (lf 14966579351) (lf 14966579351)) (node (lf 6912860231) (lf 1144019866925072448) (lf 6912860231) (lf 6912860231)) (node (lf 1044962122311188646) (lf 7674584199774221926408) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3441023))) (node (node (node (lf 319495) (lf 1080963975187660854) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 819754096281436212) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 126451891093604) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 8560262104693537964044) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1053965467167572064) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 864791189650931766) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 134700241633302) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178785) (lf 7674728330355460833316) (lf 3178785) (lf 3178785))) (node (node (lf 14563844233) (lf 819740902141902876) (lf 14563844233) (lf 14563844233)) (node (lf 12953510047) (lf 963872582892437562) (lf 12953510047) (lf 12953510047)) (node (lf 53332690018337) (lf 1103503968455868496) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)) (node (node (lf 15100813469) (lf 7896017206044386557996) (lf 15100813469) (lf 15100813469)) (node (lf 5973352519) (lf 1080976068271964236) (lf 5973352519) (lf 5973352519)) (node (lf 16108036326) (lf 7453367386077380771848) (lf 16108036326) (lf 16108036326)) (lf 85770967482396)))) (node (node (node (node (lf 286739) (lf 1080958477897957420) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 8265006130714777223212) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 123153356161108) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 5534689831825006821388) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740957921293) (lf 1035933476472012864) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 8486421107193269551156) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 1103472077786349576) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 7674737329858134196246) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 126453166309478) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 100063611879478) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1103500666968145956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 7674737340853250474026) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 918820091528314908) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953460897) (lf 1053947873035190336) (lf 12953460897) (lf 12953460897)) (node (lf 15504007363) (lf 5682272789415183171592) (lf 15504007363) (lf 15504007363)) (lf 3441003))) (node (node (node (lf 1335443) (lf 1008905281637974068) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1053936877918912556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 139646433427540) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 7305586270103599759372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582794) (lf 123154631229524) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 8634040095779488186420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 1103473177566429196) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 8560027928508030550048) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626131) (lf 8264916049926136627228) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388631) (lf 1053942375477182518) (lf 12282388631) (lf 12282388631)) (node (lf 696349) (lf 1103496269324222506) (lf 696349) (lf 696349)) (node (lf 3391803) (lf 7969885260326791331908) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 963856088875843612) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 6051252706886319079432) (lf 57731273252903) (lf 57731273252903)) (lf 3375481))) (node (node (node (lf 11074084997) (lf 864791188308672523) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 1080958476622889004) (lf 11879620745) (lf 11879620745)) (node (lf 1062963875027697860) (lf 1080987063388242016) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974947) (lf 8560036924712169029644) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 1035945571099918422) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 8855473082258443518004) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 134700107415572) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 7969930276531855818784) (lf 3244303) (lf 3244303))) (node (node (lf 14429905047) (lf 8633886960198017777692) (lf 14429905047) (lf 14429905047)) (node (lf 172627285393434) (lf 8633941019886220738618) (lf 172627285393434) (lf 172627285393434)) (node (lf 140202833862863) (lf 1103503967650562116) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490121) (lf 972891876104011856) (lf 3490121) (lf 3490121))) (node (node (lf 10625756950164884652048) (lf 8634112140179386712092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007486173379) (lf 1035940071327039564) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841)) (lf 9060384779))) (node (node (node (lf 1368199) (lf 1144014369970962486) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 837768493448773684) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448523) (lf 1144042956669141092) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 7231862348601457147924) (lf 2007221) (lf 2007221))) (node (node (lf 3288604689) (lf 123153356161035) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 8486367065097252634678) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 1103500666297057306) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293473) (lf 8560226089090658467876) (lf 3293473) (lf 3293473))) (node (node (lf 118757994446996) (lf 8264979100320919928860) (lf 118757994446996) (lf 118757994446996)) (node (lf 12550856879) (lf 1035930176930496570) (lf 12550856879) (lf 12550856879)) (node (lf 123710025179345) (lf 1103509466550960216) (lf 123710025179345) (lf 123710025179345)) (lf 3244383)) (node (node (lf 12953329809) (lf 8633886968994110799916) (lf 12953329809) (lf 12953329809)) (node (lf 5973270537) (lf 9371981929517390020684) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098538) (lf 882780301137838088) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1035913685531148316)))) (node (node (node (node (lf 1106053) (lf 1144008872681259052) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 9371810775139363586092) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328513094792527882) (lf 131948912345172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826572574823) (lf 6124985642184786214924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000833945388945089052676) (lf 105562176946240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 9371864822732938641460) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178579089) (lf 1103489669972656136) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121032793) (lf 8560226081394077073430) (lf 8121032793) (lf 8121032793))) (node (node (lf 10403111059) (lf 128651921129578) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 8486466144289054965814) (lf 3557187621) (lf 3557187621)) (node (lf 15034163414) (lf 1103475378334548006) (lf 15034163414) (lf 15034163414)) (node (lf 3309873) (lf 8560226092389193351210) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 8633995046589074866204) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 1053968771877191842) (lf 6272568599774962565128) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3285391))) (node (node (node (lf 1089541) (lf 98965375451188) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 8265105209906579554348) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 1035945568885309526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138960) (lf 6051252709085342334988) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647185) (lf 126450682986507) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1008905279289163828) (lf 7449485359) (lf 7449485359)) (node (lf 5704933397) (lf 1103492968776024076) (lf 5704933397) (lf 5704933397)) (node (lf 3482023) (lf 747685506456010784) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626117) (lf 8855211860285916020764) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577388695) (lf 8634112154473037873206) (lf 16577388695) (lf 16577388695)) (node (lf 69825498701911) (lf 134701583810602) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 9371909845535072895004) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 105561170149440) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 7305631303900850290696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 963870385144250422) (lf 13221601413) (lf 13221601413)) (node (lf 96768164659336) (lf 7527091336166825705524) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062963875027648652) (lf 1035951067651424352) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1666396739890462770) (lf 8560054939110678544396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 117657073287254) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 1053941276905127988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1103475377260806166) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 972865487824945184) (lf 3162391) (lf 3162391))) (node (node (lf 10805764245) (lf 7084369465202851627036) (lf 10805764245) (lf 10805764245)) (node (lf 12550824091) (lf 963872580610719802) (lf 12550824091) (lf 12550824091)) (node (lf 14967038111) (lf 1103500669249847366) (lf 14967038111) (lf 14967038111)) (lf 3342667)) (node (node (lf 10805829789) (lf 8855491083462813499420) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 1144026463994544204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 7305676339897124077576) (lf 66528037642343) (lf 66528037642343)) (lf 864776899422322716))) (node (node (node (lf 1122437) (lf 1080966174479351866) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 864790090139303988) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1053968764695822438) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 7305604289999667413014) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 128651921014884) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 9371810780636921724982) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571222) (lf 1103475377931894816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227943) (lf 7969876236634862157862) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 8855274910680699322396) (lf 1269787) (lf 1269787)) (node (lf 17114292383) (lf 1144016568390189114) (lf 17114292383) (lf 17114292383)) (node (lf 123709958062288) (lf 134705744560232) (lf 123709958062288) (lf 123709958062288)) (lf 3375461)) (node (node (lf 8265006124671624773776) (lf 7084369473998944649260) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436383241) (lf 1144026463994839116) (lf 5436383241) (lf 5436383241)) (node (lf 130307900137643) (lf 8560181037701221892104) (lf 130307900137643) (lf 130307900137643)) (lf 85770967646236)))) (node (node (node (node (lf 1597573) (lf 864790093561856052) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 918828888695078956) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980291) (lf 1080990361923141716) (lf 13758980291) (lf 13758980291)) (node (lf 69826438324303) (lf 7305577262904345001996) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552868493) (lf 112159246417996) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1035926877187506228) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 1103500665089097736) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2089087) (lf 999881588031078422) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 1144046255808168048) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 9371909859828724056118) (lf 99517816152213) (lf 99517816152213)) (node (lf 14899888282) (lf 1103496269055787046) (lf 14899888282) (lf 14899888282)) (node (lf 3473717) (lf 7969876242132420296752) (lf 3473717) (lf 3473717))) (node (node (lf 720662262378037388) (lf 1008892084881096732) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 8855401031261475225664) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 7674521149379438624776) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408241))) (node (node (node (lf 4630585349) (lf 1053941278180196404) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8855446056262632734764) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1035945570093285462) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 7305631306099873546252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81605370723245044590002182) (lf 131950724382804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1008905280631341108) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 1103509461450686476) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 7674728328156437577760) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044682629126) (lf 6862999529118679597084) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705079) (lf 1053942376416755766) (lf 8120705079) (lf 8120705079)) (node (lf 105785658228184424395685918) (lf 1103500667773452336) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162439) (lf 8560199086184591867974) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 8855446047466539712540) (lf 10671579287) (lf 10671579287)) (node (lf 13222035588) (lf 9371981922920320254016) (lf 13222035588) (lf 13222035588)) (node (lf 127008828350631) (lf 720650714552205320) (lf 127008828350631) (lf 127008828350631)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 100062269456395) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127555161342088) (lf 819754094939258932) (lf 127555161342088) (lf 127555161342088)) (node (lf 6376005711) (lf 9372026976508780085344) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 8560172032700990390284) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 123154631262304) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 1144013269855305780) (lf 12953460911) (lf 12953460911)) (node (lf 119311441748167) (lf 1103496267982045206) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293463) (lf 7674593222366639472676) (lf 3293463) (lf 3293463))) (node (node (lf 14563942551) (lf 8264961085922410414108) (lf 14563942551) (lf 14563942551)) (node (lf 12953542831) (lf 1080966172667183162) (lf 12953542831) (lf 12953542831)) (node (lf 140202699579551) (lf 1103496271471706186) (lf 140202699579551) (lf 140202699579551)) (lf 3424597)) (node (node (lf 15100813471) (lf 9372026939125384740892) (lf 15100813471) (lf 15100813471)) (node (lf 5436399685) (lf 8855446073854818779212) (lf 5436399685) (lf 5436399685)) (node (lf 7584161893) (lf 8560054936911655288840) (lf 7584161893) (lf 7584161893)) (lf 85771235786780))) (node (node (node (lf 221195) (lf 105562176651328) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 8486367063997741006900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 9372026982006338224234) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800631) (lf 7231862349700968775702) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 8053882891) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8633995060882726027318) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1103500666699710496) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 8560181054193896308774) (lf 3162411) (lf 3162411))) (node (node (lf 10671595675) (lf 864776895999770652) (lf 10671595675) (lf 10671595675)) (node (lf 1144019870952112302) (lf 8486421113790339317824) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 123709555343520) (lf 5903588682303826657288) (lf 123709555343520) (lf 123709555343520)) (lf 3506533)) (node (node (lf 2886000675) (lf 8633895976193365557292) (lf 2886000675) (lf 2886000675)) (node (lf 7047159889) (lf 1053959967663112276) (lf 7047159889) (lf 7047159889)) (node (lf 129758144315562) (lf 8560199052099731406856) (lf 129758144315562) (lf 129758144315562)) (lf 819749699241558060))))))
set_option maxRecDepth 524288 in
private def p36033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cde39b879a8ed71cdc3b9472b8ee21e62394c7710e551bc63cb87288ddb1e5c37645338f7a14ca356c7bd0d591ac63de86f08caf1e9c32b45338ed614ca00ac6b100291abe35780148d5b1ab400a505b81d2018c82d506b80ce41aa800c10f00ca4002828c47120a13e8e0448fa29f4b02247d24f7780e23dda7bdc1011ef53e160828f848163021405840ad810a02b2192c66f064910b6045842c848301bc120428781120a1a13fc08904fd0a060448280850702241414f7381123dca142c08905090f5e03883d682ab01b40aa40ab810a02aa054c085015102be04280ae864719bc19143278cde0c9a0c4c08703110f6603883d887b701c41ed43d580e20f527c5c66f1f153e261d18f889ebb01bc7ae505ba0b601d2845c59300694226303869c8e171e943854fff81d63ffa843c44b0d39404630782a88e03404438050858aea128a1eec07107b9420e2b090818956148a83fc1b11fb70cac37d47578e6e1d5a7cacfdb04ca3e5283ec03100360efa803c10d200d41ee0dc80dc8da311e42e640bf8da202fa83cc10720ef11c406e5075820e41ce23980dca0e30584279506f80c63f52836c0dd01f2040c0d3505180de4142829d05303a541861cc9060a013402405f506b85723f6a834c10720cd1d063a087538f7a1d4a833c089057e0372177c2ef01b9402e05f900b027d419628a857ea0c700e404c46d58daa02fa830c5eb082d1b2e36580be9fbf3f7c11647a98f7e1ea432b505f81d61bea82ec063007a01d27f9c6bf0e251bee03190150ee21bec115800f000a3fca80ac0630d861b7c80a5009a01208c27fbc0bf1fee074a381c7710e051d2639b87488d9b1b3405f505ba072073282cc6bf0d91415e161838284d3020413450558f8a1cbe3df872e827b018c07481ad039a04f4829c6db0dd541462de83daa053021407c82a32051413e0f281a08eb307cc2bf46b58d6a1d623e5c4fd02be13ca3d9c7b50f651b4e36980be8ed31da43ba87ca8ebb1efc3ae504d85fe0d3a825cb0b0a4e2c92824c4930c91411e33e85370d49411633e86a4a08707041c3504182b20ce281fc301069d3f4e07b8fd28f831f0c3e08fc4a07b057412f494d81ea253237fc7bb0dfd40ee0e480dc8def1eb437b50398dd61afe3d686be9fff019c7ff503780ca02fc8058144a06b1c3c16b472d8f861cb2819c0d9070d40c6380901105a91b1e3de86c6a05f3f5c16a46b98eee1ae43e086a4a05b3d943bb502b8b3e3fb632b8fed0eed40a602a80a8a037020403381ff203609ac37a90278f7a1c02804d0090ded40960f68390a047019c80d502182ba0e4280fc0e505220b524a6c085009602a2499c933129a085c4e2501d809601340d246b5817e1ad436a46cf8d9e02fa3a1c7ad0e85406e0ff822ca0330e6426b83caa02f00e40708fd48e2f019438b501580ea000c09e50138d8e40463de8710a01f022c806c46f01b91c5e38b80be8db71eb436d500b8db640263d686ce8e2f1b447c7813c8d671acc38b4fd3810a06747e9500780ca0c6c1a1813d0e461b5e3dd86d6a00b019401e80e91fab01d405f8fd50d751b963cb86e4a00707941c84fef870e06ec1c84f959f2a0b42379cfef0de540060d8813c9fff00ec03a4ffd87160b427fdc7bb0de51b8e3de86e28e7f1eec39f4ff98dce073a7fbcfd50dcd3fd60ac81a08dbb1b743cb86f89fe704f403a8ff18dae3fbe3dd86ba9fdb1f0c3d34fdd81123f727f5c06502793fa618d804504313f9e35986fa9fcb07b42bd4fe38f8a1e363df878c9fc303c40e64fdf8df602fc35986d29fbb0b1c1414fdb83fe08aa7ecc2d11faf02fc3878fd58f761b2a7e9c05301513f4606280c7070d3e767ce86a28f471f2431c86b78d6e1e8a7e7c16907213d9e33986a307033d9c34c437f8702035c1bf4fcd83e60e427dbcfb70e593ece7d98a3c9f9701e40b94fc9829e0ce27e3c6750bb61a627e2c6730d493ebe7d7872c8e371efc38d4fc382663efe3378fbe9f831a041e484d89f7f0c0c1914fbd868227aa7ddc20500693ee633f86a49f6f1f0c38c4fb5867a27aa7d9c52714551eae3d586569f63125c324475f8f6a1d7a7d7c7c30f5d1d8e3e187628e3b1ed438e42e385ee0b8c06e4fad805e00c42cb4fab813a07ac0d14fa983d202740d14fa78cb61a727d2c2c704fd3e8e16282809f43181c211844e9f3f1a847cec637094b1f043e1879c8937126c06484a49f370d6c767c08904060b1c14044eb89de13ac09043218cde0c82763cf9b1d8e0fa47674f9b87fe0fb47624f999f3238041f48df49f333e4c70183ed1be53e5e16a8f958de61eec3874f9387fe0f9c6fb4f9180e20f5c34683d48e8b1d147c7c7970db93e361eb85b98b7216ec3364f8b860a0c82103c0cf01aa00d2102c205040e19b227ac68d09ea01c423a83d69f1301c423a83d48edb1eec3b64f87818603440fb4f858ae63e0e23984a29f03035c0fb421f825a087c01a44fb89f6198c27a4f7f88e23df6038839b07ad3dee23884a29ef301ac23883d69eef11c41ea4f758cba1a727b9c20904fd3dc63d887798f7e1de27b7c65d1edb183c34e4f6b8cd6198c11e83389ed3045408f81a09ecf1ebc7b2c7c30f813d8e33386630b853d86166863c9ebf0c041a64f5d84120b141204f5b8a16144c5cb4f59859a0a4a7abc483090e2f827aac3c9080d) (ReplayFast.packedGroup 6 0x68a8d1c20f042219b23a0c46307320f2c3a08416a34315c42b0519f88ce0e642d883caa33b043c805446581061194365519b826a0c9a8ccc5650a7d465e07c829d015946560e083590311464e33d86a2a323040c0dd80dca31f06f406e518d8c86462e238849ea3130afc14d9187840609fa3e0c7c10f5d45e60369178a30b12ac89451838b0a168a8c0d17101ba021c1ad48a387620ed4451517f8c7245f635b87b6a2f7160c2c58b2ea2f301c427d5177820a03dc7114e8b88020fdc74551758bd6104a8b9c2c306f9025682c8094a2e3022416380dca2df181c2fe516d821a043c708500b80ca402a8b5c58f0d1e19b2380c2b305a21c041345169856607f4145826aa2cf18cc16b516589d206fe0df811702a9458e270916188f20f6a489c4751225457e0e08359058e0df28aec3591f49431e1c18357218d456e07c80aca2b3029c0d35157893e15ea8aac2c3070d454e1c890c30afd45462c1859ea29f1dc43bb502b8b0640aa8a6c133064544f6255851ea277044c0c4490d8c2a1a8a3f6c7ed121944861638384a207181434e491387460f5a484c59d11eb1dd43c743c3842a0c821dcc3b9003e0f0a468c0fb01590eee02b8443073a0eea45bc3b50b391fb645b851111ea1fb43d888d112262296339913c90eb108c87347ed91ea1e3489d89090f1a440c47a887522421fb243ac69d0cba21d4452510f860a0d6a484c8a5121222dc47a878d221e108c1da88f50bba1de42ce85810bf5452e1828324a2930c141915147830a06928a2c14f22871a4427e512f85e6191a482c303064921d6397878d225e442c43a89052283061489fc4230a4544f62f08698a277442c48251398cde1a7289bc27706b544d629a851ea26718542f851318cbe1a72897c07f01020d42896c4230a3944ae20f851ca253061428f51278cde410a892c2f30721448e163838285df088486a42dd85ba0bba884d08b0d55238e0f5857a91a34424471854511a2198c35548d1a2421fb488488e30a8a01fc040851f030a21d4355865911a20d42890c52f116d07ae0f581db01b9234646887330f12440c34e48d1a212238c2a288d122322296452852d116d446621191190a39447e3858732a23b1aac886c6630a39234648286ab121219c434488d1121a22dc282911b0f621e34886511b8bc61a6288cc65d2111445e1768390a22b09dc2fe511385da1922888c2ff06a5443e3038905221b23d4885c08301024402884c527116d441e3d9878ea20b11cc24c80dca207020c040860511ea2414880c5850be5410e304869c8e8f0b1c1ac90428e87019c3a387431fce1b3c87fc00b045943f604184670d9543ee04280f701b943e67d480dd010a068a87bc1cd21720252865c105219543d60de810520e51d1603284d70f361d140a24f1f8b1a17ea78ecf1f1e460fec78e4f1f87ca0fbc78f4e41a1ea36e40708e40a1eb03a40718d86a1e7012c05550f18aa643be255851ca1db06fc08b8188a1d7183c22a50e9823a0c140c450e78956150428e50e582aa13940ba50e3822606dc0cb8188a1c3062408f851ca0630a2c0fe9030a117196434e45958b2a422a86fc2c305f1437634586aaa1b70e9c1d2866ca1b311c41eb50d783f64174379822aa1ab0c0c19050d380da071406e50d18c0e1802867c32b20d51c0e30285fe84db0ae40ff808100ce1b3c36986f70e0609b283dc06d20f51906320869ca19b003c0bd50cb8ae607da864c1c906f9431e1c1838506160d6a862c36101b9430e16181c920e94306305869ca17f04440aa50bd807601d285dc5a707ad073e0e7809721731b1c37450b79fbe0efa85ac039031e416a859c39b07a942c615a85ad0c621892855c479215540061959001215f1b7411850ad8c0a1802855c4ef07b542a681c81cea14f11e41ea508da11a41aa852c32b2001428e17f834ca14313bc1ea509f827e1abe7c786aea13b11c424e463f8c7e1a7284dc39b09c20f5284cc03307793e5e15a85ad0c623e5c116509789ae05127fcc6cb1ff142563008595044d09b6115826d06520d2c1be5093840a089a848c6890d55423e30482a8a11b1be43788342a0630acc818826aa0f30cac83586dd2001418e36b9000a0c30d2c1c4837ca0371afc03a501981f61124056500987360efa802cff100e93f7e1d0839f0cd90a9602a82a5089a02b27ccc44d0d393e56152869c9f270dfc7c6c6890f87152c35547bf9fce1b0c03a47bd820a12723ddc0671f291ed60338fde8f5b019c80447ab80e23e323d3c1ad200913d627a84f6843f04d410f47a5810641823cdc46520311e662e78f988f2f01c483c479580fa418a3c8c2b920351e2e2008f9280eb018c03a422b80ce08aa04cc07d013109ae040826a82f701fc0bd409580fa0252209c08308250f2e03483ca845f019c117423380ce08ca116c067045908c60338230828b01940a2413f80ca04fa0a0c0650281050e03281428823020c20844158106105204bc07d012d09b6040826c882f020c20b47878f6a1eaa3bdc7b50f0d1d9e3da87668eeb1ed43bd47078f7e1c1a393c7ad0e4d1b2e3dd86ca8ea31eec3ca473d8f761d4239dc73d0e751cd639e87348e431cf4390470d8e7a1c323b0c7750ec11d3e3ba874e8f131e943c847838f4a1e223a6c7a50e991df63d2877c8caf1f0c32b47738f861e2a3b8c7c30f05)) (q (ReplayFast.packedGroup 6 0xcfc49e52eb84120b1414352e9867a2c2a973c11302714b9619f8a62a5c72a0c532833f15b54b860db81f6a5bf26a419e895aa5bb340c6b985691ad14b6e460833d10a54b664d492cf868225fa680d0550d45159696785650ada340296bc33d15e14b5640f884525a70cfc40d52d1867e29a2967ccff0ad235b235ac0e90d690b3e15982cea4c301741de50e5838e43920e7c0e3039d496e33d9260a2cf03cc8b3519988be46627fec0ef1ff91d160da8744a0bf0ad482f524788f6491a04cc04301311ab603386aca48b0fc49225259a4b2496a946c1b302f54636083918ca3230b0c8c851a1837a46823d2c4630f491e6e034879aa4d3116c9464041808249a2966c5d122a1432e0de90ca8f2b03843ca4f73858a3dca95ad2b5258a02b2965c055044d4b262f283d6a58f10b401983a922520a12962c01d003e4b0e14080db08594b063558663257f0d6428f52bd830a148295dc1852573147c335835aa56f01fc0409110a56b031c0648281006610b284dc47921354ace10b8296a5630b2c1c852af8cee1a6214ac7930e1a0a52956c32b25494aae33485c89e17005c0138f0a9e1f0cac086803b1e1e3fac05d80b30f7f1efc1184f0f80761b7c7c78fe70d8208c405a80749e1701c4787806b1bb60f941df8f0aa55319ac19c52a7a17e05d2952c1fb04554a8e34484ab0aaa13ca950c55522794a7e02c81389153212448087fb1152049c1db8cc4a53b1a0433b867d18f54a6e2ef85d90bc6319a92ac0f905460be2923c3eb24d91e6692387988f17491c701878b1c11491e92a924697d70ecc5f552999cbe37b404ac03901294a5e2d291db0c7143ce07a90f2a52b070c89d52938cda3f7c948c59100690e0633983810d414a3e1cd8f76a51b0e5c2188410a5170d6c1c34fa384123e8a04ac0e1012a01d2944c0e900e943761c190dd06f94a1e3038593084217ea942c03b01d601d2941c1c507094a061008240a4ff015c054527da4fa22b428488aaa4fb143c28288caa43316c490c527b8cba196427e41cf8082073a93cc1fb243d49de37a822ca4eb06b4077900aa4e70ca48af50f781c643da938c82b079220e2937c1b509ae04fa936d26d07ee0ff47a1526d9e5a100c798526b87fa351a934c19524d11ab604081ff0d5949a60718096839f06540e74db59b6a36ec1ef8db6a4cf01c4037868d0b9149961ef8d9ea48b0fa492250a9a2fa18da35ad0a900e90266148809889171ad4245526384ca3d7a930c6170b65497e370876b0a7d497607582b50d96402c35d800300e9496e92d8f2f080a3cc292dc3fb07fa3d1292cc3e507e20fbc79c52579aaa0fdc6a3525587de0fac1f88f4ca4a707fc3da50238572408a928c291205d493e00883caa49b183434e524b8dee08b275fc1ad03a5228e6fd84351b11227e451889f076622c275ecebd07d63afa924d0a920b9491e923840108063d12923cf41080a3d0a922c3e31bd1490e333866109f1172e2c1859c8b8f172c33085c6a48319cc350523f884617ea91ec60f014e115a91dc027002e182c1de52258d0e489291cc0d5004e241a91bc399082146760d8919c90232044422821711f948d610b85a4920f182c302842c8ecb160c7e0859d0ef21d9245ec027002e0efc038806f00da22f447c890711a60ed41e48e8706563bca919c027002e0efa918c17302e204cc7c3522f81aa0344038806d0ac212ac27c522d84661b740a2522b81aa030c251860b093948a6038806f00da3a441958efca44f06140d0522580e201bc2e5522380de01b41818338a443149c429521f856a1ed290ec6670cd6084a90dc1fb24330af41165217840e0f5a90ac58d0c05484e2aa8386821f06c40878144a42301940da86d2a41f03dc0cc80a8a41b12b4905c3ab0cd94826160829d04120a02903c41b21e10b3e2d880830bd607fc3da822d0f221bf416787370c4948163378f6ca3f707d48fd52038ce248062a286aaa3ff05dc2078520a3fb0d0455851fb892a15ea8fcc6870d5547de33a8698a3eb1a4433651f3876a47c62c2859ca3df053c34891ed8956147448984fca3d70ecc2f0859ca3d306ec8b851e78bda3f8c35051e58ce61a628f1c1a30342014c05651e188461152484c6150b0a24242f651df8c26162c2f651dd8c1e029c15551db8eea1e828ecc32723af058c1c851d5811602140168019077e11428e9c8f10a4e231276dc849024e1fea73fce7f06563b6a8e8c5350a41473604580870a4142d60d590b4802b1ca400a51cb85e63f328e4d1c9238e473406680cb0a5e472c45751cf9eca1a8a8e2c08b010a00b400c91c4a39b47343f251c58c0e47128e6c0cd0196472e71d8386a36f18148db51c98a56471c29387dea38f021404391a88fa314bc3e851c18c1647028e2c3bf08a9470e3be871e9d47021404482ed1d4546fe0428087237d1f4e71987d2a383022c042849308a539b62c2859e9c77022c04385450a4138ce0448e331c76063c0c88e6c9c7738cc04280891c32063471d51bf83da068a8dec03900e946ee042808905ca0aaa751c60d055539ae3c487329c67021404480871c663a8c0ca8e6aa373022c04384ab0aaa14928dbc08b011217fa8dac0cb005246ac0aa51b3849e0e428d8c54b0af146be2518452a35b00a400c866f027146ae0458087210146a60f281a2a34f021404391a583ce) (q (ReplayFast.packedGroup 6 0x5026249857b11624fb45c55407892615ec40293ed14155016249857b104e4fb453b54038926022c46393ed17291dcea02940725ea500c1a08c19042e4b143bb8773260e30842f28644a80f50145508aa50c8a173c8f287b10f1a4c1c2f28a9ea80b2a9c1a08c2ea67b1fc499e94050a56303c5c4835d067a2c12a02c7f128014cf6a00852b2679500e1a08a32a80314ac54d53f98a5630429fbc30b27171a3c19c47f18a5e4afc95c87f127164e4420789cb13b2124c4a9893913c2085c96287770c8a1dcc98385e513a54e2e3f8852f27224d6629389c09253149c62c47f18a5e4afc20d808b27ee24a49ac84930af64e443f8834127da261a9acd3910a4e26f2494d3f70a5e4afc20d92b901164fe4a0084930aee4e4427f9403092624a49c58217258a1df43db86450b9e479419e8968925324a410b92c50efa1edc1ae864526b22632494c35d1251500e249857b130a1f9c9f65401a7f24fdc29793912802149c19e895ea803149c1ae8982a7fb0bd406e53f986824fde29793f72722253a9fbc52f257e4ff4249857709fe4fe420793f6a7ff078417153fda7224fee2938948a7ef4fdc9f053f9a722252a962c585258a167a9fbc7770efa1dcc3db910104c64aec322935912a94fd604e81e303454fce25593f18d22053c27b53ef85e619229f6c1e105c619229f5c4930af54fa6171839093ef0d044fb53e7892615da9f2c4930c894f8e17a82e101b94f862f091f2a7bf2b0430e8ab8a7bb14c45e653db8a622a2295fd109257d4f5e2968992a79b14b44be52d9867e29f295fd2bf25764f5c9e6894525b24f661ae92dea5b34afc95d93cd25b24f5e95f93cd0a622a2495d8bd506824f149e9c35d27a54f3695d852d0a5e250c95d852f0a5a266c297852d273e4f32058c05501614f5619e8b06a7a70cf457c53d186822de29e7c1f30af14f0e1a08984a7430cf44ff520b8752482a9c6c1770a3d4c6e282850f18614c1e2c5861d0bd94b162e78644a57f4ae42078263260e4e849c692b52786269295ad2bf258a4ad47d192c7030a068c06d80d9084a081c28f81a5041e198c0ab81e526354f0e496898f1342085c880878f0f261dd4386918308720a5a9d0c18b0a624f0c50c8a89179a2f542c29101042e1e3c3ba85e10b3d4c1e296852f260e4e444cd5307a5724ad429685270a5e4c1c9e7939127414f3e95a92c5257e14b4293852f260e3e8c9e692c7030a068c06d80d9084a081c28f81a5041e198c0ab931aa79b14bc9d3c52d27494c1e4a1930715154e36131840f15122a8454e858522021e3c552877523d54e2e19e8924a60f06148d252c38cc6147a95fc02f00624b0a95cd109274e106c04592bf2572061c0c2938b271a4c1c982852b25b14c169828a9aa60f149c297808b271a4c1c4a452bfa74e3dbc95f53c1a75e4f044c78529133d4f06295853117954ebe29685270a5e26429d3d39127824ebc9d353cb80aa02aa9e0c69d0cba4afa9d3d3a7278a4f049e4c9a9278f14c45ea53c596f214c44bf53c397a214c44d253c1a7820d044a253c18a624efe1a08a88a74f14b429793a712854ef69bc8aa5271e2e4a9bcd37926d14b6696c8944a77716148f553b9a3860c729dbc33b16514ed62e991f6a76711bc2bd53b18c3a315a9d7c2ed05520aac02a80ab01f6444a9d6c59d1ee247925d1c6771745165e1d5859696030cec58052eda5da25029d5ca75067e295a9d4c26121e60aba9d3c97d0682266a9d2c34112f92dfe1a08b7ea74711bc32453a193364e7e1ae833d12b14e76237842ca73718748c9539986822df29cbc68d0b854e56185916aa7270e8c23a842ca7230614992538f86762c3a981d303110d4e36249869d0cbe196416e806d00de034c98d538b85da0aac21f9112a7131a342e6538785d219228efc46f0aed441e8ef910726b54e169779320a7070cf459853818f1e1dd48f85335a5ca2a0296ad2d5266a4dfe44b833d10994df60a684faa6f707041c1537986824dde19e8ae6a5df0d049775375976a0cfc598537385ca0aba9b8c4ad00694dbe1a08bb8a6db0cfc53f536b954a4da653b833f14b14c5698a8a7ca6cf4d3c53d536583ae037216ec2dd0c914d8e2888698a6c311ec2bd535f8d0e17329aec51509e54d6e2eb91f6a6b3173c8f253578c2e175c7b3535586822e329a9c33b16854d4608284a2a69f0cfc52e534d8bba18e29a5c34117694d263c693478f3e18da9a2c67b0c2e1a829a0d34118494d0e12f829b04b94d0630b8c1ca67f185430e8c1e91eb12bc33647998b0a23d48f9478b8f321e2a99ec341181d4cee30e8f66a67301741df5337876a3532953d2a702e54cd61a09333867621a2969d2d3103d23d647a85f2a6633dbc28f532f8c26308a996c3c90b654cae30a85dd07014ca68f286990cee2ad2993c3d50b994c967ba851ea64718547b35321976e0cec59952d786824b5a98fc33b167d4c761a08b98a6234c445dc531b86720e1298cc7c9208d44ce8998615262f1e243e486a2a62b0cfc52f5313868231c2988c34118e94c3e4ee812718554c36249930b83e615ea984c61723254c1e4e0834113054c16607834117114c0e1a088eca60331641a08ba8a5ff0d045d252fd8bb6312a97dc33d16414be662c833d16494bde2d78380a5eb0d0461352f3a20e47da978c5df23e54bbe19e8aeca5db) (ReplayFast.packedGroup 6 0xd848c284ab0aa6148ca1f8fa908592d1e56f8bc706762d1a580cb01170952260c293050cd6199418594372252148c8d585530aae0e1406980c7290a10b49c9801f28a602b40d18165291152ce3488fc8a95f182c22b54ab8a4e525e9828c0f295651ac552949706ba2c3aa4bcc27185e16140c288c1118a0d841af852917aa3ea406e841b240e148c60184a7292e1f1c8234fe38c2a51847f185eea9574c146178c0f28d62a945c98c27118206142948bd506762c3c185835b27fe0dc41318fa304224fd48b8841b0a464af4331853508f21a9c2e6861d18414c1698294ab295e51c455b94b3067a0d7459054b3a60a52bca55947129634bfc55b54af86c652ac9828527171651c4a56c341153952ae98294a998a2149c60c5305a8a24c12a43cfed22a14f46a438f58a76f4edc55f4a15942a4f444f95353a6a62b6aa53d1f90c8e430c3224b0196022a52a52c73d0d89528e2ae86aaa9430894192549f867e2e3a9c7c34114154e069c0948ca6d303cc31982b7205d4d3e3058454a60b0d8ca389369260a4e3ca4f834106e651c49b49305271e4d3ca4fcc59148230cc55f8217293e0dcc594549f85fa1a14a4d538fa60a2eb45078ba9172e29ec10b867706e62bac17e949aa6ef0efc22753698a4e51c49bb938f06e60d049b4538f954a0dcc9c75377972629dc1b99376a93b1a647b88e6ca9070be407c81030345473e2079100989706141b18c531f52313446e8c31290612a433186670cd60d6c1b08fa322e21a8c20d87c5257a1ea423c858b0b9a312a3ced1cf0f39526e2c284a90cae1ddc38c918309820c72a4cc0a3034d52160c2841f2909525e17e86850f0d52562938c28a927149c5535491a05a39b2353d48d1fc61a9aa47c5df252d4c5e98b948d8b0a17baa45c217052e521ea438e6ca913055c27c5485a90a50aa95ac185256a1482a1bc1852252148c0e49436a90f1c343c054858262028c0d25483830a148c894841b03921582a40c445034551fe8ed863ca8d30614a34547d8ab2106c290547b842e51e62ea9150a8ef234487a81a2a8d70614a355475910e0cfc42c5473867e2c9aa38c305229924a64948c26a8df12b4336546d881e0ebc227546b860a51a67cd8f8aa8cf14dc9a25121a2420d6aa32c2cd0c712f8e608852d17c52f7e2968bdea8c72a542968aa4a8bf149c2948a8895172a6c2968a8aa8bb517ca2e54618c2a19fc350545f8a4e14a45ea545d981e14b45f0545b88ee10b2a2cc33d160545f6a0f917d26b5515e19d8ba0a8ab079489254538342069407b80aca133007484c54518aaa4612a27c6790cea2c22a26c5131821512e2868b28a893144c5c45447a88e2afc2868aa4a88f144ca22c5111535510e2888b04a86f11dc2b051af810a022c06080cf235d50cea1b850d0a2650caa1fc025042609e406e5437a87e1444a1b544183ca06840df816ea87f2fe42858c0ea87b0f542e3543b80da01ac0b85439810e00ac9ff54378a0630caa1ac33d10b150ce2838c02a863162c30985eea85f06ec0d0542d8bc62b521c0c615070150ae1888313006950a604380850349509e2438f60a84b0afc1405423867a21baa10c39d0859490630a9240a15342a48f2541f8c2e175c31b541da76e0cf41a08aeaa8370cf45955419a832302aa0bd4170a4e506629589a4a82f302c29789bca82b48d48ed8f60a827184434e54118792496a3b8c583259a1ddc3be8f650ee21edc9a2925b09964d6aa07c5e30bc231aaa06c7070f61502e1708256a8130d0456c54078caa0c72a02c68f0b2219b29dbd3b71759500e02980f9015108fe3338663047d4e969ff866527494ffe1ad82c705014b469688a86a7db1784289859f27b33dc434c423f847e17329e9c3ff07f20fb479653d18676280a9e3c2370b22084a4c9d3c70a5214ac4c9497d92fa2dec298898292fb14a4295897ca78f2f6c29889b8a7570bcc12c53078c3a4c1c7f19192a227183488953a785d20aba979d3070ba64bca9d2c5e50b854e7e19e8b34a6d70e7499c52f5867a27ea96fc33d14094b3e1a08baea58b03dc05452bf8cb2196c2e147738ee6182c96292bf06e64b041b192cf25be2512967d36b278e14c49e852bfa5ea1dcc306860b257e4b149cf89a927b24b3a9cfd39f0ee64b14298860b17a94e7e97a92c50ee6182c29893d327a14c662988a18a5eb1dcc306860b257e4b14544853112894b163b992c525820d8c29792f50c164c6499ec52d13354c6630593a6a5834b0495d52f586c6182c1b992f50a5a2a5297ac52d2755265e2968996a58b14b496287730c1a182c95f852f0c16266c305939f274924ae297892aa58b1dcc306860b257e14b4305852f12854afe95a92baa573149c4af51098682259a3f8c7b70f0616ca3b9d1090ee61fc495f92b925ea124c2bb939109fe26ac49689a5128a268410b92c50efa1edc32285cf23ca26a297ac40f0fe21dcc99e92f5272226a44bf833d06ba256a97ac40f0fe21dcc99e92f5081e1fc43b9933d068226a46178c19181e461495d85851806098c98c85f2a67b2a844a28aa7153a2a6c8c292bb1532098c88093198f124c6245dc58b0c3a4cb23b9c7f1257e106c95c933d092615dc27f857b0116103c3b99403280a501ca04821727fe22ec9f68b8ea7ff124c04592c50efa1edc32286490b9e479446093ff1725)))) (q (q (ReplayFast.packedGroup 6 0x284c959940d23c92b761a08adc942f17749918a872916285a98dd31b26564c7c98a532b86822a8298fc5dd26462a9ca458a34a63729dc5c88b8f14161774a45531586822a8a982d2df064145fe30a917f23c94bfe5c8833f16191d7e11f875f0cd6197c97f869d25d24bd60c28523247246fc0f691290a8e150c9f452e98cbe430433592e925e94bfe3af865f2826197c335823f25f207b434e92fb830a520429152f98cd64ba4185866b047e061489485230a8e022c1c280d329094ba6974823ea5eb0c2c335823f030a44a42a38385018e079c8f152ef8a5a2a82974c54522514b46309932ca30b15048c24a4f949e085c56d52c78ef24d1a960c3b5291d4a468d2823e964f2c9c422475f89b61d7c9488185232f08fc0f693ff06b6068c00e919707214a460c2910186b64404890823f030a4ffc00e945306b60b1c7d18033004a50e495a81e70a8651dc2bf842d02b6148c3318338a20308fc06c8547258e4af23afcfa90ebe2f040c293ff06b609e46258371263e453456b475f8ebe3eae305823f030a3eac01293fe8ebf4a4411f818506b6098c1638c4b0a8e076c89492bd0342129c207812322021e3c3af92b1876a130a948ca3317264a446154fab830a4e441ad8fab0a86151c8b85291859a0a5611f818506b6098c1638c4b0a8e076c95e81a3081e023414a9100a3cf4ac431c4fa986be0d84625d439047e06149ff8fab004a037420d854325792e167f692cc964f4ccc44b46a7892a123406e44db847e15149604445867a2ada11fc6a7047e314426d86a7047e4c146289469156e2c9c2228b8525a12c9e1ae92fe888b1a9c11f8c07260a50dc32e8ab70a5a2f6c6288c530ce63134590844505fa43046258615189d136e182830b25f62ada11fc6a7047e149c60a423f8a4e136c1858305047e1a9c59344dba872136c11f86a7260a149c2948c1b179a06145c294371f364ffc1ad8fa923ce2fec32e86630cce0d847d1943f0a6e430420d8c17257a0e042eb84790b9e170c6094b27a7aa2a7226dc23f0d4e2c9c98292d1260a08fc9d885270d4e479c60d8bfb030a50dc339853706b6129c3318fa30d4a1f1c3b384db02760ce28f3d31b0a122fea595c52717152c9e185830511e34bbc98a46a78d4e0c14185929111e24be455d48f1964e23c411f92910d4e0c2c17d8b2b067a2c1425d84bd27412cae3538b27047e4a4418592f4964f4a443538305047e0c2c52e8679260a2b042c2866b030a5224894852303ca14d4207912523ce185455e48f191e208fc98292910d4e0c2c32f866b225214d419e8b05165614b49958afb21822c9a478c23f25221a9c182830b14ba19e49828ac10b0a0c44334865f0cd6061489485230a6a103c99591e7157a23c49ef52918d4e0c2c948823f2756149c97453ab8d4e4a4418293a58a4e2a829d0c2172772460a948c6a7252246ac11f93a1030a19ac291830b067a149c2948853290a2be29d0d291235651440c286a70cd6148c8c283050cca4e8427f922f290a517a9d0c6a72522461429a9451047e0c1432f852728be2a9c860932b15454e3e35b9426a5231a9c335929129121a9a948c363286d2c962ef8c5c94031a3433688a58b1e4a42353ca010d4e08fc452938f067a0d74592538f94021a9c4529300a59f40b492048a5a59e22945c29432a59f4c14452823f0d4e06141ae835b04c63e6c500833d16564fd48f285cf0bba4e9459348a5a60a08fc50086a7030a4b441ad826328664b3c9fa88a49fc7501401a4a018d4e28048a68aba940308fc353914d15363f8c5008505170a2aa2500c6a7047e28040f29125157a17749914fe38d4e453411f94451fc54b469c793aa9fc74534353823f26ce1a9c8a6823f14021a7c0c2938f27fe0d6ca1b823504c6084433193f5276a479455c85cf0b892806353930528d22b023b4c76909b51a9e3538b850d4e08fc968914d030a0d747cd835b1fc62804284850f28b128061ae946b2742098c0c2835d27ea0cf48f285cf0bba4e94500546b86ba19cc10b852725d20d74a4e833d0b9e17749d28b0c9fc70d7498294370cba098c293945f14b22a6455090c10a6e16147f18aa2a7eb1ec43d7878d1eca44047e2840f23a11a9e35393b1271f0614255918527fe148c2ab855306de0094019842d27ea4602353d2d10d4e08fca358527271d51ae33982170a4e0d045c7858527d91a9e96893b10d3e4534a1b86630cce0dbc1b8818506b63e8c13193ff004a149ca2f8aa115324fd429b91810d4e106c30e85210da22a7a9d8d2d10d3e4ec49d5c185275646129d8d2d10d3e11160c2943706b6448432e81c90376148495a81a3088a1a725c2d439030a3e6c9ff835b1f462e129d5c55722414b7e10e822500694b4629392d093eb4b7c4fa53a59f464eaa968d305274a08fc0c2835d1f362c4419e8f8b154d2bde968833d06822bda9d2c23f260a149c0c28f9b172a3e2c5f0c341154d08fe11f94a891e343049c993a4847f525ca55823f0cd623c447681850a4614b4a428be0847f08fca55946b157e4c1463094971482085c4788c59030a0d741ad8f9b27fe2ca47d182fd0cfe2e14a4d8c32847f52ac5d6930518b251ac55f88f118c2525c0c2833b06b63e6c9ff8b2906e2098c7d182110a5a2f849fa943f0836148c95e853508f21a9c11f93b0970b06141ad82110066) (ReplayFast.packedGroup 6 0x239e47687e3119601c4037806d00d6499c12e858d2486551446e821511ce13fc42c85dd0cf25272981d303105d5516037806d2a8719a43308338aa830bfc32b553f84ba0b9411347e38fc6131428b553d91da1a642ee88dc8fc701b4035817302e222b4a9e81330fc554f64768023002e20bc09c834103ca221aa9dc60d05da191aa9cc0ab055d54de3479222aa6b10c450b5533a29a547e45687e38a5e1f8a88ac6092229542e34785cc8a03131493e88c10a0223b28b3c2b722cd417e195905ea98718142fe51e18bca542a875c0a721d5026607280988f77181c8f0426784ce1eea924c0e924914b5e3489483067251bca61519d835a532a7ddc6f90d8201d4002822c95e301fc8ce49ff809e3eea175c2eb05b60372432c52d1615218e11083208f7327fca8f8b0b0f7212342968afe8f731ee443288632a46041c1c849ff967e54cc59e8f8d16322bc4a8f847b25ae298c33b85e30a161a643db86b71ec227fc110940912c554ce7c68b192a3e11ec2498aff0a8a47e459f8b370a16176c7e387b70e9a3d541d88b0aaa6305541848322aa5b13fc2bf552b80f20372a8fd5210f731ee4900517b83ea548a3dccb3f2a562bc43438b370d1219c432c81cb0d3a1ee4a968b3c8f73175c3dc951f0d311ee63d887b90ef21ceca9789ff0c1e2cbc8bd91eb15fd54be166838caa5b182c597917b15fe547c9da87b10ef247aaa95c1ed12c7258c2978b0aaa5308847c5552788361472a92d0e10a41548e1b6836b01b954862a2857aaa3f2c2c2828b18aa3b4ba42a0951b8a22144c60547c18f824792a8cc05700b6067aa8bc5fd1ee61732a8ac08501161152a5ac0870116148a92cd2591bd652d4704415182a213e4a5e84f6a8d35124a345513810e022c06590832399544628b816eaa1f051c19c550d848a0ce29cbc3d3272d542e170864aaa130b8432355078cc6199409054e7a85600d40958181095e539aa82c68f047a1712a81c0f5015954060b481a6a9ff07b489254e1a9c22e4aa7ed41d26cd53ee19f834114d153e60f3819f02ea05ac28a81be9f5719cc7d554f783da069aa7ac16704bd53ce0e48382a9e3147429190f103860372a77c68f0b9153b60f48390a88705340b953f5a8864fd2a75c1c1034553a625683aca9cf052409054e5861652caa37c69128dd310694e8c40a9c706ec89054e18a062e82a67c30322d50d4613283508527099414952b58a224ad2a1fc54122793c260c281a291eb1a3447a4ee39ee65362770c08701120d6a02fc13100bd2f8ea1f8be29cb3022ca674e559caa3c2472c828f1dc53956770828b05223952770ce4d051a3b82a6fca0b0a4e283aa6ec4730ac1536e33185c4a9b3171c7438f88a65b060c99654d7857e0a0aa6ace872879534e8418520a9a30afc13f54cf873a00d2a66c5130a222d62a65c10d027d53261e683aca98f0b1c14354c58bd609aaa21c5132885530e03680349f574a747d554c189262342917d22f22f152fe460852711d952f623c83d6a977135c8ce51f5860647d2a5cc133034152de07c8648a96b0f8c6fa54ab82fe147aa4bc68f289219b2a47c2c10b895226a448b92a9170e6ca2c54898a4e2eb2a42d0e502d5520e19c9481823619b2a3bc0c7018a0e0aa35ca7304ca2b5aa34c69111e904be0978034a8b30c1c1848034a8930c34a24545181a64e4280cc057203151360e38172a897051c0b65449861e00d2a22c47309394976033925ca87f149c2948bd6a85f05fca1754398d2212bc187866ca86f511c1a093dea7734ee4288944ca827053c9f884fb095a0f5aa06c0a708a550260998326a80b451428b53fda88e4f7c1a0833b27eb512c58753dfa7aa2e4c2868baca7ab1444a2453b9985e143463053b183ce15f29d5c17f0a454d960f19364a74306ec1c14bf598be30b45fa932b89024caa9c8c0d107054d1e04d81a2a65b12cc28f4c418cea3102995c3b10a1a3cd25f0cbe117294c7ea11884aa18b0d7c8624a9789262a5a98ad31517214bee14a84ff047e079c0c281a325f6112c21f931b9eea440297dc57f047d4be63e2877923e14bd6288850b144d4ba6288850b17fd4ad62858b869d1310f434e4e878d1a17126ccce891b320fac74352b1a3ca1a641a08ba2988f19cc33b8c46968b19cc33c8b44a52306fc0d051978ba617745674fa984c63ea2880c1850a453eae33d8c3e9f53103c2f94add9492085c5684a9783ce15fa525c39b07b1289624884992301285e2c285ec89b7175463c4295847e0a5426d866b0cbe1a7497a823f052a136c32f869d0cd607b497d861089b70a540c28fa9232d0a5614a92e9052a197c97c9412852b136c14a81851f564402509c2c3070927d64fa833f0682298a4fad2d715011d7e8fc85e50ebe0dd4882475fa3f2153c325837527f90a568a6875f030a136c7cd93ff06b64a4413c82631f460234a41931b0a5a0a544fa8add14261ec49fa870715aa4acc5254a13a3ca173c12c49f5830a0d6c9ff827915062e0c625833d06e22bca14ac23f0ebe45340c284db06b6098c948808d26364ffc2968279004a50e42ee8a13052a50248f287b10f5e1d747b28fc50a6a44a495e92b5094e106c0f581a102464ac214ac5dd030a0d6c9ff827909b64c8c14a8a2518960dc44fa4295830a0d6c13184db059a522c14a8a969427177450b8a811786)) (q (ReplayFast.packedGroup 6 0x25241ae892f137e10e43cf86390c2e18544dd89bd047a1a3c2fe8f1f2a2e09fc10794b31f1110e610b87790e0e48d47368299075e26f404684391322115c251841d08a93a464e086730fca008419e894906420c9c7c58307061219ac09a896f04fe00d44cf8e910e5e40fc9d78177083e148a748c7c5121a17f44de4bbd930626e44e084c9122226fc5de8e9104ae3a7c4af833d23b2252274fc9b912220d744b78efd137227044df85dd0ce623a434c93230f6226f439785fd04c6428a748c9c10bba19cc4c182291d3e08f44dd85831d213bf686a89489d3f270434f895f067a25247c58fee977b270448889bf0bba27044cf82c70a2217f499189bc92231a7c488894921aa0c9c7c5912503760e1c16481632815244617989c10ce61f94010833d12be44bc2f289bb06ce244412b807906ba0d944b780dd11da26f430e931704c60994154892e92230bcc1b385e51376160c3f28021045208e411a8bbd137a0d7447680dd03de445c7d285fc91db4e8c2fd44c9930626e44e086690cc20c844a4833d12be244419c835d12de0bfc26489bf05e623b2264c669296626b42c085dd099226ec2c689bd0a164c8a264c67326124d5c3e287c70f521dec264925a9223260c4e086690642252419e895f0b0226e43398229047a26ec2e98911137e3a4630b85b51ba71e0c3e49308922326e411e89bb0ba608e411485810cce19cc3f2802105e624445de89bd0b2623a41eb91e50f621edc3bc878323d616dc4c883c9135a19248a2849720752ef62e986730c3a16d43c187c9273524464dc89bb0ba6160447491e50f6219243bc848f23d62642479c05b216d23b612b815d224923a6288899e91c30cf44a448dd88561472469d309205a4b32467c6150ce624343e486b723cd17b69a485ec91971554877487b8676511a439cb3b177a0cec568486fa1ea218623884f290bb09ec138823e836f06dc0438105201921460db81889083040403581c920e50b1604482c501b90846141827f042217ea417c1b5212d206e080856f28891f8e17482268b53232c010806d00d6008c00b851702e605c409c81e50b521e1e293887e8b530d0446e45018a4e0082269c6372a6a47c2268c0d300de01b49c8830b0671121601084d109a6143c242927d10fe008426884d30a1e1a4419f885289a7134428084d289ab198c354912889a31344a5f44d3890a225c42288d50d224cca268c48509a6207c268802109aa220c29b889d0d164dfa26ac69126fd134e1a084d10042121496986910d1623a441544d1890a134c1a0833f10361a3c345883909a2212a269c81f067a2134347868b111e2274268c5db0f811216a5f882f24fa13540bb882f09a2134c2428021297e19c42d487e306ba1a943e2872f209a149c43945a991b2231c254867128461a3c1ae891110f60bfc82687310f661d9c3c386990b52136226ac0d5105e034426885612585134601094bf090a20bc26884d48fff149c29587dc89ab1a1c34584d50f621de432c869d067a218442087ff0a522144305886710ba085c96648418c1e14a442848338312147a268c68b0042142426844d3890a0084a5f84d30d161f8a26acfc711c1134e41784d3090a52fc33180210a1214dc19e886f0d1e24441ae887b05fe14d428f81771f8e3ebc1a744d38a6a1214a5f866300da01ac46c833d10aa0d74269817102e6438c28f44d380de20bc34788cf297e19640358017004a13fc9ab88d305e6095c926822689a30cf442a4485804252fc41786590cc60354061807100da20ac28484d50d0e20e447685351066134c268851d0d3a103c91c8841220e20f42118825094212147474833905e20ac01084d50d16206c3438839297e142433885db1f8e0f243db87af0f061d8c26e832b0b6e160c41948ed89aa01c403788ed11e61aa477e4da389521362479c82f09aa1a1c93848ed8d16206c343883900da23b42d886a906563a7a476c68b10361aa491444d5a97e0084417882b0a1203540688561109614dc26a806f00e23bf4035806d1d220e24012832b10364234789835d1f4a1f042e7934289ab0084417882b109614dc06a80d10ac252fc284806f00d613549108dd289ab19c4036806b11e620e4347881b11da13546d1922187e21f02479c5b125ed23b67e2832b0ed123a629b884a91cf0f9479b48ad8046005c45648e1867a2182417c021105e237629388c0905f20bc465c0210a4e209a417c0210d221f8e19e9220804323b43f188cb11ba20bc010869128690086476802111ba20bc335806f00da0ce4a1a48ad82e605c40f28138804323b401088e9115a23843f188cb00e201b427c84fd09fe14d4473935a91bb008447488ed115a238433a87e3119601c403688dd2a6619ac27c84fd09fe14d4a9e88e78f5e3d949a2885911e52376332953290b31a24038806d0956239a010c7e31196237442c86912446237442c802109fe1f8c465869111da01c4037806d00d64c0c179833906d2097c33588f30b9e4514921c5350f8100863f188cb0d2201c4037806d002e0084012924309f2197433592d691cf155427e48dd91da0cfc443912503ca547a456c7e3119623b4037806b115a23a42f2926704be55141799474915b239caa388dd0b9e1f8c46588ed00e201bc45683b527121604aa2859d10b21df433c87b70d31551e47685111159) (q (ReplayFast.packedGroup 6 0x53c9fa866f10f54e8e4e08127181d235e32c865d005a033c96484f9029e46d2430d4330d2e13fc091865d296a235ca1a940b275a218406e486f837a502c32c865d10de037246bc69b2a111a5e27f869709324e8a34bc69700f213fc091866f286639349fe469783de44920b6c8d70d2e05b2430c6590cba51a44305435829a06f40b7416da86a173c1f683ff080a0fe4a4884ff28ea51fc0b654919a9632746aa948d80a240220b6cedb09fe048c0b6949108e2523489294bf02dd523627f940b0d3606f4a4654bf8cde053c9fe549189fe1964337865d09f2053c0ae912527f905b6a05869b02da3264238948daa120372a3fc079192e327424b83b8a8eb1a6c32286590cba124c1dc8c9728ea05742b984f6a8eb15042bc54698d3611cc3225435a86a12f4a115435897a17842f18c16a84730642ef8c2a837b196432e81bd037213da41dc1e502e91fbe09194290cde22e43f7812710755086a1085d70bba304aa10cc170ba6307a0b6c6590cba053427b81bd02d93b6e091866f28523b6c462540b8cb21974036807109f14f463378c21024e2b4246bc1230cde1a5c5598c03024e26d446a8c3911ae173c27f865b0cb250cc0f385d50bbe15e42bf81a1187e31140e19105275f08ec2e249af824e26ba9d6c69b0c894e8e0f8857e936319bc4d88aad024e2ff25fcc65d296926b633789ad1552049c5fc539b8cde2e1c53c812713013f5e0798fd686a70bfc1328352a7235244486534d84ca4f429a4c4e11f114d0e17d8320a52b148c94a851ca667468c1405303a8d200d297bd47f0b494bd621192bca5af1a1c2e252d18a5a27922ecc5d925a14b4e031806500d2366a85cc1b103563642168c2d120b93e7e4dd852713453abe348814f09f11da633e87690d4939ce02595029ce301544684e6fa7c214449ec4e4d829e05c2725c58d2985044e08981150a3d39162e886170cf63e7a655c493089d205623883da8fa308f412c418d831a33a40ca8caa831b06440c68cac8c8301b42bf85790722430c3e885790afe11cc0a7806d038e201c1c8824f21aa158c8df94b50cba49c43204809a5ea2052403c1011eee00b41b280dc8fa31f441c847d3838e10b42a0803102a91f46036857f0af246d48614641810a0e24127825505ca19043e987d11012201c71f85111cba399c1f18e629c7f240440a82171091201e4148807042e22ca404ce491c9a0f8472547d1885e42e43e88e711ce60fe473747d3810a38fc3e88eaf1d5a0fb475447d190121f4414782170fa51f463e8880690131fa4404828f1c6538fe71e8e4507c238fa85cc0e3032a010485c81d4878f01a41e386caa4fb07041ac90e0a4ef468c7d242d19fe60b4281cd03900e949c634e84470c831904934c107093d48e606280d9093d48a62379420a443070c0c44fd7856e3f5c8b341fd83fa0a2c38046ad85721ab2829c1ad20a63faa8f5c5a703f608b28f3c043012d477e21d8522a3b7015c7cc80aca3b311d41d183dca20f0c0c02c83228027003400987b4a12f18dc9348a168d5b1ab493b45b78ba616da839c60d055140ee2a2851ea01b150c8ef851c94af4034572834114ad403619f833d14e93fbe165863c9f5f053c0b94f138672097c1b282f121a526f64979449296524464888a22933f08ec06e4991a8b200d40968322925f163c1e885c89223178450f48e9842a43521d5c6670a3e148c1d5945a91c31a242aa86aa8cab19ac33284f689a719bca6744c98c2a4b1c73644b98c6e476c2ce420f938219544dd820f099226e42c184b9137e175c30b84d31e26181c3bc89910766167225cc60d0c0a24bc4dc89bd0ba618744cf87c50971195610784c913061a7c4e0865505e617948928259037608ec11e838712be3e2c4704655841e132426986071322182449789c1137e26e42ee86730766120c488863d11d21a649d687b10caa1de439792350b4a25241458f8b069a25ba474c8e9138124462ee87a10f662442789c6730f8a1a8a269c9c1137e26e42ee8673137a1854269860f125e267c77ec7c51219267e3bc878d1cda523410b826512923e2c4b744d3937e26f430a89c1137217743398991121a1f143e487790f1a1adc26944c9938226e42f088e90ce626e410a91e5293a1ec44de87790c0e16941d98990897318149cd89bc841f260c10784b9129219bc264899f137e191c31f8648933f26e410a89c10ce6267c3b8c5dd076a14442d28f71223513264dc82150fca0084165825105e6090c4df89c1099226ec2e387710c2a26f42c68f1f0bfa0e8c8c492df025a45223b8c6730f3a4d32264c617259a476c9a644b9841e260c264896f0ee226fc4e0821509713a7e3db93b4897319cc4dc912f0b9e17944dd858309721ec4488c8e90d3112e617f87790e361ea42d0831d0972267a3b8c9c1067a257c4dc87711d3e19cc10a85dd12213a7e30b8615137626f4748c23d0d1e2ef62c685c48ee308543f280210b9e091c3b889bb0d1e26e45de8615137a16342fe8f1f0b9a080c1d18f8929663e941119448977b19cc488c6a30f8a1f1c3e487790f661adc2d2869907e618da3b8c25312de0bfc10a93090f8a1f1c38d87b3063a4d6c09184ff02e2053c28589ac899327044c1833d06ba257a21cc5d70ee1083e4c189c11372132448889bf0bba2ef416582e505e20b7c748895f21aa) (ReplayFast.packedGroup 6 0x26c681e887b02da1a6c32689b11add40f60f985169363196432f954f03ca55444d8823d207a0ce24d8c9b12842174c268554f8cde2aac2ee8ab09ee33dc4966487baaae21ecab4816d2a9e557cab1831b0cb2197c0af81692ada55c412183392add55c66478d0d19a603b47f8d0bd021a3fc40a0556f9666177c9d68b42aadb35a46898ca3299f0fac1fb94cf1ab555ae1f58d5aaad305b4aa7955f2ac605a4aaf833d02da553cab195691ad2328c07690bd0d761b5ca84815f19c955a6aaf8341067a05b4aa795572ac60c6cab48243191e343407690bd0d761b5ca84815f19a555a632c865f0bc2178c7e48b3105e62bb2ab1c31b1ade3594687824f0806327aaafd54f02da557cab19568a32f465c56185d7158d55a66b7866f0bc24eb42f18ac6aac7557caa7869b0cde558c2f085e30c8a2b1aab3c66f2acb17842ed8ac2aac7553c6b4955702be05a46728ca3021a03b485e86bb0dae050443dc32910f5557e0b6954f2aae19bcaaf956195b65584ab18d69090e145455f55638cde177c56455618cde2b242ef8d6eaabf553c9d6555d954a14542938abeaab704340da813eaaaf19bcaab8ab32a9e556c0af81692aba35a46728ca3021a00ec07680750d761b5c0a0833f071e29e2aaec66f15661784555555b8cde2acc555816d0bc235baaabd5572ab3300c46b81e70a4e30caaabc341071e2e1c9cd81e72aab149c5cb554faa9e0e3caaa95570636196432f82510496334c19c8d052aa20cac58e55578cb2197c3378ab314f20cfc125833914b555561c7954f02da19bc0af815d1aca327c0769555156629e419f82510496343c69090d7057a35c2aaac16d06360944687555387ca3532aa8c33d06822c0c574812703ca2572aa7c24b0cbe52cc43d554d87a647b2aa5c05708a521ee08186590cde06ec1c7887b05864b5406e94a30709552632c865d09ee13e423c8365296a0372aa3c0ed01d634f2a8fcff305ad542608681409fdb07ec1174e4d8cde2a640a78a58906710fc07d846f093d1a5e0f685788c833fb42ce44bd867a2a720fbc1bf06ba43b20b6c4bd03ee05b427f81230cbe19bc34b88330c82511ca198e4d0bce16f4129825529660e449fa815d063634141958cd29c9b048c27f88330c8201dc8048e4d1aa119060f9864102dd39367bd83f31ad120ce27f81230cde20ec0b88175037207cc0f79447286639342778149236a20cc651831b1a260feca67cd51271301748044833a86601c432e85e707a643144194697897a05b427f81230cde4e2434b839102de093c12a86412a12344a9c4c4bd03ee13fc091865b0cb219bc32e817503e6511ca19831b09e63e143c585e72712091c64794bf9a160fac686469789fe196432e81f3097f057427c9432897b547c03b84bf20121a5c25e84ff0cb21974a5f84f918051a5e27f86590cba1a5c28894bf09f112fea8f807900d607dc0b684ff0246196432f869b0cde533c6a884bf07c20fcca5f93bd1ab635a40b783391ef611c424f81df0472545435354cfaa3e19bc129824d04aa551ca67831b14ee144454255478cb2197c3378d09097e52fc19c93bca99f551c18d94ceaa8f197c33794b32a8e12fc9de55478cde346c69c831b277a0e2c2888cf914ce05741958cdaaa7b0fec2008d4aaa6b0af415a8d44aa6707ec15a822caa3f13fc0918171097a52faa84c31b288d540e35d8074a99f19bc34b8ab2a97f19bc9de814f0d2e300aa48c449077151fe0938a94a8eb1b1c04b53538cde2b2409389caa64319bc9a949af8cde4c8456448d78cde235a268c66f135e2aaa0fbc1f723961342a1ac1df281715342bc53d18a9212442bb47d38cb61a6c2fe4697a56a19bc1a08511153113460fb87d309a20de41b985450d2d4de61a0882c8d2f13fc43090dc89a313fc34b81f70fa64de443086590cbe1a6c26893d10706448c17082c90c8e0ce432485e5028e124c40a83b92816079c0ae89b1286a51d42d8947ea817048c34d866f02ea01dc12982a92982069c9cd8189031a26d41a08946a7a313fc0fb88610d2e197c32e8ee106de403406e537990c2196432f865d28164fc47e4854b0a920b248c083828fa719bc3e98b278a224de243dc65f019a3b841be486183be07242bc47d383ee1a5c27f81230cb61a6c3378edb164e21ec2bc857f0392430c2488493220a191c8b883b9059217940b785fd21561f4c84084bf154a048c43081a10a8206fa840c69b0cb617f46958d1b1a92351c6a985eb0b6231da430c54110c121ee33781e703be21ec46bc861156521ee32d865f0d3619bc7c6837f070a44841ac82e10bfa19242b9877321cd21866018127136907de34b84ff02461964337865d2866502c43085e511ae21ec27b84f9297a244c23c8031073605bc0de80dd03ee0dac1bc93fc83ef13fca1981bd08f2420c0fb81e506be06220fbc2e109fe50cc0de869b03ee066422a909d0c9121eea1984ff0cb21a6c337865d029e21ec84084f308e2192417993fca1031a6c23993ef210121ee43085e510f6244c855865d0a3921ee34b84ff2866218446b85e510f5420633793fc90f750cc0a684ff28160374170814f27ea052433794470d3621ec9ef912503ca05741af82c903121924840849d087650d4a3a93d128ff0f8468d547587c2354aa1acc9907f6351a9e8c5b1067a4f444e9487ba866))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd653b852714f52ac60f180e710f605b4337833f156218b45fa85cf14a24ef452d8c7f0a2a149c52e4c7f8cde359469f8633090e3d9c9b38f8d29f529462f38a5102be359469f80f32aad2fd6558862d067e078c43d816d0cb2197c3378c7f14b6553c6b7815f17ea0ce263fc16d0cde31fc2f18d6f1ad2335628a848714b931fe32c865f1f922fd60b6823d2ace2fd2558c1e310f605b434d866f1562193456385e117eb35bc0b4956d042a0982558c1e310f61a6c3378bf50c922ac25fac33f03c6196432f866f14ea2994576c28d1f9129d643d89ad8d3619223eccc8f2a8e1f624c4c69b055e19bc4d6810d02821b647c786c70d824a144c48c84935b337c64480f3217a1af4363869b0cde0abc654898981320a4496847d9991e3fc466941e3935a0d04073887b0d36078c2e7864d0f9717845da41e3935a0d0419e831b01ce21ec32c865f0d36078c5c38ae711022e447e4814f0c9a0b24123824d04ce323c66980df1fe1078e53a89ad06820c6c073887b02da1a6c3e581e30c922e7a3e5c341067a1a6c57983b50c9a17943e58aee83c7048c0738341024e1f6453a89ad0636196432f8fc90592078c13347d9a8521f620f1c0c903c603f44c4956d076a17941238d09191e34347be83eb1a1529d61a0833d01ce196432f8b9915da22345c58fc9024e0b2413381e3130926b61a0833d01ce196432f89ad17322bb44468b8b1f92049c16489850bc6078c13349ad8c5a0d0419e831b01ce196432f85dd135a2e1c57388811f920b24146826700f255b24d6c16d063617743168527098229d46b28d6f1a1e353402e900904a626b253ac341067a0c6c073866f02be05a4ab68a5115d21454a7e4a518cb2197c1468338935b355c1f58c9e8fdf39bc540852714f614b4873842314e91f2e2c185a10efa3a7a380c1932099039e4d6887b03760e2432c865f0d3607cc0f781e501ce3f240a7836506d201bcaa487010b9e19342ed87ef0f96559ca1081271f3d1fbe2ed823d0fdd1c0632c865f1f9206ec43d816d0cba099c043802b003200a4016808b019e420ca0292170b7a2fd46bb42678cb2197c7e4806f037621ec0b6869b01ba55a4324828d17e9039e0f789ad10f60e240b686590d361974673870104ce19245fa85e70b4e29440b4815d049a34fc27b84f919c2348415b80e72002146c6774a5190f61a6c4d681ef19ce1c04133864902da0e245fa85e7037631fc0af8d651a7e327c0798a5098ff169c63f8d3d192a336478783eb1a3216f469d4c7f8b4e196432e8c7f193a337c7878d1f00de0b242de80dd0aa613f263fc2b702da03cc230863322ce1c4c38786bf0db61d4485e86291912556c3e04bf59ade350c6b4816901e6328c528d0bd1fe6459a380c5cf0f96559c19e87008f9706ec32d865924ce1f2c06e83d30b851f2e32d8659275d1c062ed85e116590a3611e85e681cf07bc0dd865b0d3601c4270847909de3584aa491e919ce18046988d71218a17ac324940f01cd05e632c865d0f95039e0f281ef03760e2432c870102f21aac1c382b10592039c054801b10a244f2073c69b0c9229443e08c7f0d36192423680e70cb219740798bf51a62348427b8cbb0102019c876828d1fb206cc6774bf582be05a45fa8ce5194634940da905e97eb03cc236869b0c92179c2d3916719ae1acc68b8cd501024842528c6590d561a6c32d85fd0c9229442368bf519c6039e69f8d431a7a34a468c8cb102be179c04081ff01ce33642d381b50f69338e34d86490c6631fe6b28d691a3e057c0b485e70b4e335a5facb4518e630b47378c7e94a31964355869b0c92359c6a08d33197a18cc1468a5082f31c0434d865b0bfa339c0f281ef03e606ec33785350f82338c0bc8d2317ea089c012802f006633c25fac1bb242607cc164836b17ea05a412b4bf587721a6c3248d651a7e18cc5fa4d2383ca07bc0f981bb002e006c00f8cf19a6e2144a2d80db06d6420a0bccce703ca07bc0dd83890d36114c22b847724660e74a918d37077e146c15882c900ba05e46788e5499c706ec4a680a9002e015469b89df8592095a380cce703de06ec380838710b234da380c1ef03ca1a6c15582a900aa02ac14481bb0712197415882c906d61c0428f86590cba43b487084f7088647b40b485a713be335c6488d1f07ee346a66bc46d00ce335c6448c9d192a324c0da80811fad335eaa390bd1e1e1aec66b8ffb2045277e6508ce31e1e348a380c69b0a6a1f040bc81890a3600c49bb41798d3619246788d651a7e33bc6988d2108c203cc319807f03fe019c9b4870102f2277a678c69b0c92196c32c815f02d213842e685e71a8635a46728ca31a4a33c4079907e9a6f1964ab1838699cf197c77091c884cf26b443d81bb02da197c3378f672aa24c7c133808701120334945426782da21ecaa881ef03760e2432d869b2ad235c40af816901ba47a486282c90bfa34dc6938ca519ce35ac6a2832b01da2b8c1338b40aad305b46b8887b0d3605a465286491aee35ac2f383d307d63572aa8c1ef037619641b1836b23925544ab1d4a301b9554632d86590d3601bc03886491aee26c62e685e6935b21ec0b6869b207a359469f89b10c92179c079903d02da19bc0f981e5135a555caa8955f890e2ac2aabc5a70cb2197c194823d1a420ce415a823102ba3fec64f86bb2179) (ReplayFast.packedGroup 6 0x106c28e95050a6a150c4168c3b26ae30da416c5dd0f82149c61a47cb947220b45b2469581e20d043e586950c5e177461d8b630d46415482647cb9a260954647852711ad099e09182670586419440c82f10a4e008442d895f285e489c69b4267a0ca048c40c82668d5f039c0918391008a06341a0816d06360cf4357939b034e2e1c093812502522e642f083b50f9621ec6a88cf91a7203bc6a682530a2e325c2b188d7a072075243dc1a700aa19bc1dc83bf22b200cc96547cb9a0e33cc6878d0d1a1203cc28b80572012158c685905307d6334c0b08c8e8d5f0e4434d906511ae1abc43d864d1a26341c68686350f95235e33793bd04cf149c575418d81ce0634133839117424194a444267831a011418d80e704ce300c5c99065181e449461594230fdf121c6b482511a19099e165818d008a0c6c0738123024e099c127816b0fde235c5d081a703420b940468177037e28ec1ae8b67105b0a6488f904c8fdf048c127816b02ea0944121865b0cb2197c33790651f9213a427285c90fde069c1518055259600cc1df8823105a26bc892929b18e120b61da8989248a37923f7d3531382274c2ea92dc84cf011418d816d1a1e049c094818d01ce048c41681a111ae099c3f7482d9a1a33cc078882d06520d1c39386eb0a4e0752416c7ef163a06fc41647ef99e641943f7882d02c213946478d11035e416a416c16b19a609241958d049057150c2bd418d81ce048c022882b031a20b413381a112920c6c0e082c302da0e2476d881911aa41b461c8d0f0cb61a6c28b83b50af6153c684847707060ee42fd940d052925260c680e7024620ac13381a707121a6c12882c30c8a4952416c8191805099e091881911ad063641580450636039c0c6882d02da099c091887b180630e446b81a7076a01544a481e307d629541c58cf9201233ea52acd39201234ea4a4c6590cbe0584a86487b8cb2197c7e4814f048a05aa416cd07071633ca415c04506760e24073866f163a4ef483287ef8a4e2ca2022c66f008a2acc073866f20ca1fba40cc6590cbe3f240a7824902d51fbe55f866f0fb3149c55242679a7e0e2c67f404581ce05b402282670cde0e4453c833f14b606344158aab153220b42f083b50fde0e2c67f8cf90a2e15ec29a81c921361f043ec8cfa8fdf19bc54c8aab076a17841c88a79067e296c0c6882b105a34fc69c85170af614d40e4909b0f8234ec3eccab507d6153c1bc952b03c5099e07380450722048c34d866f04ce29f419f818d14be053c357816f0c9a14545638487156d099e073804502da178409183910d3619bc133864d1a86340c6b48d6f07161f62133c3910cde1abc9de89ad0fde099c0c646af8cb2197c7e4814f049a05aa133c33f0cde099c532833f0cde335463f42678cb2197c576418d99fa0e2c69e404581ce048c337818d07120cfc022817502d639341338515029e149c9b34267831a19bc55580e7024601140ba85170bc215ec29a866f02da1f042a28ab4808b05b432c865f0cde01dc124824f04aa01147e4833910f62aaa022c33f071205b433793bd14be207440c85e1076a35bc6928d031a2635440b081fb008a0efc6728393021a1abc8ce418d81ce05b41338a55156206342bd866f14f629f412a8cee831b03fc03586590cba0b0c03b82e504aa338c0c6808701ba25240b084f31ade0f4cab349498cb21974aa684fc831b15ec091866f034225340c6894b129233be2f092dc99c7048c32c869b0cde19740a681c109fa0684804894d08ae063466bc9430a5a2512558c57b0cde29e45548ab104aa4b7252ac0e704ce15ec091817502d6295428b4ab1a24a553a52ac4e9029e2954558866f0bc2178c8928ac69563208c8928a758cb619642f38a5184961732411cca32ad635a2133c0e70246099c411817509ca05aa43dc5e102c235ba411c0ff00d6196432f866f0586072443d882301ba1574528838490f7196432f887b14a309247e4487b839203fc035865f10f6455477085532189251e195905290f70d8c2ae91c92a45099e073816d024619bc53c826702de21ec0b54267858619bc41681230cba099c0d08947031a03e486984770a45099e29a816d0cde06fc1b48ab504ce1f0243dc1c9058619bc415882d0a6a03fc06e82670f822ad42a7851684cf1a6c2e786452a9d078e646838b1929039e53a826703c6039c43d816d1562335c615812713ba07945e28a512641335e0b6887b01ce078c1338a7515620c6c66b816902be145452885e70b4e338c67781e5090e5072677c4872745338e64e8d0d19be091c7878d1e99af05b443d8cd68f2b41643ca4ab18cde2b6c5588cd79aca34fc3198d70956319bcaae4a838a56303a133c0e72ab1078e073955910f61a6c32680e702da078c18d82671ade05a4ab642678d3619340f1831b0cb21974a11826702d205746b28d3f09f2343c31a804f18e2402499b426786361a6c3268267080634344c4c3fd08060fc46a593891aa9099ea118c9d192a323c31a8c71076a0fa464b93891931078e337956081cf21ec0b6869b0cde039c0f18ab114f229f42f082670c9a35bc6b487d9950614542438a7a84cf078c33780e7156229f42f0882314f221ec32c865f14aa0ca47e4814f0686091c12682390e461f6413386d701ee54244c48cd894ab19bc53e85e114ee1fbe52a86790fdd)) (q (ReplayFast.packedGroup 6 0x934870c3ed1c5141b6007822aa0cb38ac832815d1c1e095470d906d215b093470b507f86960e1a836c2b708d616c419582310df21bf47c78749249e0502832cf79099e414a82cc3eb07ce35e4829c1691c4907360e68d7907120e2c70d90531c2201fc3da81fb049e3852829c0ff0586393470c806b010e070406e835922be4dec194868b0f5a020c71084770d5539360409252839b019c82981cd1fe2020403f8389065238648af8e10840b017465381a9035e06b40d58e271c1e3844239856f09ca01b404381170ac206fc3548519065e081472641cd9f761bb47ed81cd1c1e062c829808100fe386470881172329414e36587b50d76001494450398102020c70c8e2108de45c27f8c2310f5a3fec00095029fb30af42d8846b04520f141298e290b8e1fb41f68e2502d205847098e0f01de06b419587ac9f3f10ec9144f91887638727bcc15d1c1d3d8e28d8e20850718c42d682b513fe020403f800b1c3238447cb822d06b20b1c14486fd05061cdc2f4862493ff0ad403387b50da640bc0fc81ff0e560a2470c862522ba3e942f4835527fd1dbe1d1847500e218c42d687e5056a329c8b88e1903fe408c7cb86f90dfa0a2c7c787371c2a18942f49393087638741fe8d791eee1dbc7c884c50956383c4ff832b02160502789c4ef1f113c3e82f8e0e9db706ac28d8e109d3f329c34e43c785ae0e2c70943bd80fe05dc0e2806d077a35e40b0815d1c4a384c1f383ed0356388c714810104a611cc12a91711c2a093470d8e190516385c15a80ef1ffa408c1e3870e877b01cc1f783e507d6389470e8e2302be439400d80310236477c1de4e4d9fbe00d2135c1ff04d6486470f426b83fe0af41298e15051608b42d389131c4217ac13590270e2205747fe8e128edf38ac7bb84ef1c4e11b42748e251ef2169c2628471020201b40e291711c320aec72685bd1c2e07fc0ae8e13035e159c29e924b0edd393671581c5020211c403691711c320aec7bb84ef1c4e11b42748e251ef2169c71487e501ba0b2470b94d503fe163411686fd0e6e18942f58e21272610ec1fc8e1c9c671f9431786311c46386c6b3c2c30f2d351606e86ab08e6192269bcd371bd60fac79a4d3787be0f947004d33a6222b2a691c4e709be19b268bc33f166916de2c185b699e303a40e64cefa5020982671cb931316049c542415382a61a4427b4cd5821a1c5a63fc54f0d5530ee1a0945c986f053c28b4bfd9aee356c2d88d2497334174379921a96cb016c09c4b638fc60ab25acc4c50ac6145a589c49128652bb632f8338956b2ad42d685af1ab92ad669385ab1a392ac609c8c8694fb015c8044a7b90460fa42018c9894cb07041ad4a5583be15f251cc1df0af127ee52e89fb042e2c824e0ca0d01b923ee08e818891cb0fac1ef8dec91730ee4457c3bf073a114a450c3f51e81220600e886d80660efa414c52f0a622f3a3efc7df10511fce17982608fcb1f943f988438fb6200e09994288ffb1ff41a088028fcb021c3f28085003200a445081a302711f964508029003204e43f281e703ca210c43688890a4e1f7a3f2c8af03ce07943f289c1110221b2457c8a10052006409c48a18fe650a43ed4881910222261a08888910314a429388a0901f022c04490ac8fe721b42f085e311f51f96043808b0a4612ac4368085005a173c8e0860b08a63ddc7b185db1172149c47247df868222020cfc085010e067c3f9880f1c651f6e3ed852f0a6214ac45091c1115d1f6e3ef852d0a4e1f6c8e087e4908721b42f188428fc7006401587e283fb03cc0fe486d90da474a506c0cf2a2527064188527105121b643680cf005a0f54043943e936724548e449af8116022490a49898cca19a42e1497f847a097a4b7c7fb0a5e23124b6c5cf07e249b24afc0cd019647241be49498cca4aaa436c86d1291226e04580890c0521b643680cd0196022c04480870b9e148c33186670cd6172411e928a90db0334065886d1092245444d887706f9226e2e7895e90db173c44d886d12bf08f42e3489b86520cec43b889a922b0224043910e90ef0d8c8e4480f901e245413288769293243c2ea8900910f00b400c83c090f70884a04485b90b625bc293896c90b714ac2978b5890af00c4258882d8a46488428e4819971214ac4bf47ef910e14ac3eb47cba7b247c2357c5e11cdd1a569ac89a88bbb14ac29389a084cf115c22983af081e24220c6c41b0a861472073c60f05b60bac353841b08a50116091866f01ce011418d818d067a0d0435782670d2a20642ee8b0d224a4ef22eec819160e177483288190fde2c1234ac65b0cb21a6c5c38bfb160644941b48c01180a177433988d327222ff45ff823d09a317347c485fa84cf1abc1658045031a0d0419e831b01ce05b4091812704ce13445cc939b034e023434a8b9f05d2283414c87090eea2e6434d86450b9e0ed491a46958bba149c2608b970b4a54843be87b7256113460738045031a0cf41a086af024e099c09182c309a2215c4ae885503420704293906d10562c4a268c6af01ce4494022831b031a0cf41a0812704ce0da434a89b3136e134433987708d2b039c1b4835d0d5e0b94892816d008a0c6c0c6833d0682049c13381290596048ca1481a7034202340bb87cb105a33cc34a8d0c905b0bc4172865b0cb2197c32e8243049e094402a8f13015a) (q (ReplayFast.packedGroup 6 0x1a403581cd0a7a385c1628e1901020a2c817453d8c86386c71582531c2a040429e499f88e604044a38e250ade128c03581cd1c521f9406e899f05c2386a4cfc4730202251c712856f0946206c30582cb0c8d251e22d8e1f21c248b41298e15020211cc22d8e1f049a385c715853d81fa384c0fd806b039a486437b871305670acc8b88e1888b703f4709806b039a11e429e803107360e8c4a38e2904aa386c22d899f02de38941c584ef100e055222dc2551c360e8c710808307363874711845b266e467407e8e1301de458c92785bd1c56385c31980670d960e2c81a49478a7a0e6c70e894707ea388a4a3c53d074a00c40e68ca7128e383c85584ef02aa0cbc8b549478a7a0e6c1d18947133f15bc40d934f1ef514f623c806b039a52f41ea84e11c4a14f470b85bd1c521f941ff8e230202267a38ac1cd05620adc9888e1a8a7b11e41ea84ef1c5603f47098e0f035a4c820e6d52b2a0607049088e17252635e48b682b51c36093c70a81fb1c221c5471180fd1c2615a422f81cd1c3e06a406c832b214a1b7c3708fe70ed608bc2d383db098a14f28b6ce1100fe45b438a8e2308be41b49088e1703520cac38b52938e2a388c83681cd1c3e484470b80d908020fdc7128e1d2166426c26284e91c4e38ac7079421057a2bc4a82506d81da03c4a84429b84060a6c14041cd8e2a388c0e6845d87d635e20e6c1cd1c1e058438a8e2307ce38920e6c1cd09ae54aa0e6c7151c4606ec70980f108ba07047088af12422385c15a8e1b0e2a388c22e83eb1af2484470b824f1c2a0cac0e6494781fa04ec0b74715928e1c5470d92931af2484470b824f1c2a07ec0e28e0f0656187c1154947a422385c37c8f8f038a383c85295048e2b4a4c6bc80d9018a1c54251856301fa384c07792111c2e07140e08e0f22da0e2c4a347158c5a4a4c6bc80fd1c2603bc9088e17056a06a41c582d70e261c5436d86f70dda074c0e48e270ace38940b08e0f065641b47f5550583823842949d2111c2e07140e08e0f1c224a4c7c790a4a5274a4c71481c91c4e07040dd8e1301d25084708807f2422385c03381a90d82417470a80bf2422385c15a82511c354a4e94980e92a0955261f88e1ea527553c71080832422385caa481a9252638aaaa7d54d07fa38728d1d1a3050d553621d83b8aa9338ac236952b8392389aa8ec287069605eaa89c0d9018a128aa86c0ef01d6542670980fd1af154160dd8e12a42338ac9089503838a383a7fec24726b10ace159828b1ff953ee7159423856e508aa70c0eb20b952ee70e8f7f1c3d52061ed8e1ea84311b471553afa842384a9d1c46b08da119c70f8e2726923882908c1bb1c2607040e48e111c4e01fc9d1846d049a09247148e1b056e18c4077838b24221acc16b53a38392389c23681c11c2201fc0d480d91af203a49d794bb2746387aa11c63105ad50860e59405827605aa9d7c0d9018a034415d8e1923d207140b553a380fe2bc483784c5007e4c7e8598e1ca527018c15e85ad21631ed47bcc6cb000a540a3b7c0710fca03748b882b105920b0c70c8e171c3607fc7bc822d01d61bf439b84032162388c2f5876f1c41487e0e28154a0a7040c83d456b849a0fa471441cda45207ec07e8e1301e206b411786f90ad6073430fc2bd1c5515ae07e8e1301e206b4376856b03a5043e0048fea81fb03f470b810f1c521f940358ca71c5616b430f816900a238940ae8e0f06564c7c1ff83ed0df2388c70f8f8f1efe4a3c238839b0d1a535426286670cd2050408592928c3f38740878e2907f2414a087c61f021e42b207ec24d1c5203f470f816907da389207ec06b01fa06ec3f282c901ba11c471183ff20a542be8578142821f487c087516992263882832c28905a5043e087861fa0ca387a087c06b01fa47a470c82531c2a095470d82b903f608a430f822b0dea409c8b48e2b0bd638847c484ab098a244c2d383a302ba383c0878e110a3605a427a521fa15a11d4238847908b238ac90f922d84aa386a90fc2bd04a638840418e271c4603cc70a81fb0452057430f8e0f04563f9c9084f798b5a38aa30fce1706563de2005c009001648b2119c08103fe487a087c2330dba043a286ce2b01b6031c230846b08da388c70f8e2709c238942868e4b0a82128a286c5410aaa4ee430f951d18b21434613539b880235e29bbc3331c1d4da619981550232520207fc0ff1af2041c9b3c3eb1c45418615d8e2a84d30acc14582d120c209a29acc3f11c514d4e2308e22a66f0fcc7125321898a0af4990931f0b5a38a412992ad1c294c8637c8f8f0656050a98fc2bd065608c2988c06b01fe037296ec3eb07de388c2b78e24a5a3041c711928187ee38723dfce1b039601cc084817501be4a2482e80051c2a081490f82471c2d0cc61948ca7216620541ea8e1d0b4e1a3c86d803f06621efc70b5069856a0ae470d90691c31447e0a78ca72502388c1978337223e4aae86d8f76a503053c22e845b1c3e3e24710526da2ee499e2308e2aa23f447c70f4807900e495695a94e0a4a701a422d808301e20f9c71282551c36467492786cb0dce1c3c910848707160b5a927c1ad02c2383a925c3331c2d485e90b8e26a45316c471552218716074a90bc4d70996383c90ac1611c49484e2658e0f23bf057c712519d856e38aa8b3d0591c45447e2358e2aa21f) (ReplayFast.packedGroup 6 0x2de05f8e0f00ca02dc6538145027e385c1de8e11036202ec03f85bd1c5238ac11d85c10b4e045c19480310036008c01481cd1c660f04a1584b30b7d0f061c3869f0d5618a423c873701ba037c36a43bd823a047c2df4283817e0cac707417b85860b1c70d8e192a1a393209fc0bf1c1e0cac08b40b7816e35e422c81450062008c01481cd027e03748b8850d1c563ddc9a9413f8202116c711845f1c4d02de05b80bd08b205142d380bf1c1e02ec085803107aa131409f8f8f1f76385c2de8e2b1c524e8c0bd41b3804600a4861414580620f5c08b8329017e383c01780db048205061958e16822f045c23c8e27017e383c22c81b508e2388c836810b017611d471080830e2d045e05f8e0f017600c40e683d507ae13142d381b31c46045c6bc80fd20ee384c0d6823b215e385a08bc1171c3600c41ea84af098a0f5c05f8e0f021605042708e27036a05147c7950d0b4e02fc70780bb194e3eec70b85bf023a38ac708846d15e1050608b8e1b2a1a00c41eb85a707aa02ec71281411f1e3eec70b85bd080a38a208bc1b31c4600c41eb83d5004600a40e68117020e1e5c833850c836700c41ea81b31c4e1384712845b2735083671384e1021d06ce836803107ae169c1ea84af098a02fc70780bb0216329c0da845f206e01fc0058e111c2e04742df4141817e383c08584c50281045e16180bf1c1e02ec0858031004600a40e68ca701ba1e5c98880df0206388c6bc8e13035a1c5c03f8e11023a047c20187ab1c5102fe71580bf022e05261618e1a822f02fc08b811b8592385a08bd50d036602fc06d81171c2201fc05d80310236389c23681491af2083470f90bb2a1a3934135c2c71c310836a8685b124f23f6470a41498366019c08b8e1100fe02ec3698fe70292387c7bc9218829302fc06d814882f710147124149806205241ea411b8062046c230846b1c4605ec70f411b80ce54340d980bf022e384403f811b023202ec01886d31fce543406d80c7058e0a0c70c8e2903fe09ac90c8d79041a387a0d9c0bf01b6031c08b8e110236046401880bd036606ac7138e1301fa38ac6bc820d1c3e0fbc8ef420d839a329c3b784ef1c5216e41ee40bf822e384401883c1077a387c05f81b32142389a05fc029004607341e080dd017e384c8bb8e2b20a6386c319846101be083470b81171c2201fc83089fe817f38ac27580be82f713bc7bb40bf822e38440d590611c5600a401181cd0782037406f820d1c2e019c03f80bb021600bc05f86d30dca1cac0bd8e4d0c5638642f4951ca0c30ef470f83c1006242ea0bdc1171c2206ac1e083bd1c3e00c434f90bb041a385c03381171c2201fc05d8029004607341e080dd01be02fc372810b0f5a0ca40bd43bd9c5600a401181cd0782037406f820d1c2e045c708811b017616c423584171c2606ac1de851e82f741fc0bd4417a0b245da1dec06700fe1eb436983291fce0ef21e0c11702360f0470f847908ea14921e0c41720c20f0470c8459041a385c08b8e11017611c42398e1f1c56389c2d881b31c99418608b811b20da388c239846f0a490f0608b8e11078206cc0d58e271c2611e423991671c3d0f061e0847508de387c20bce2307d60f9c90a8d788783045c708807f017611641068e1700ce02fc37286d31fce042c01783c1050e0d2c9468e2708f2387c0a383bc8783388422c807f0176019c36a87570bd21164018801b082e10541cb842f078113ae08c8117006211b4230846b1c4e388c70f84eb1eed08360a3811b023200bc6538241041a387c2dfc5bf0b8219b2106c02f0482045c70880bb041a48446bc929320c206cc713847326cd4a4e0758e1b04964d62830d2111af238ac235806900fe4182908ce2b08d601a41e2807f01fa267c1268e131c3638a40d5838b01de1b4c3599422841b008c01481cd01ba08346bc856b0202388a106c0290046073406e80df1c5611ac03481171c2201fc05d820d20c33f541f8803d1c5240161238e14841b00a401181cd01ba06ac70983eb22ed02ee71580bb1c3e083415b8d239c36092412593591af11c562018e228177083405d80b50216348c19483330e2a383c71582bb056e386470d91891c2a09246bc803d200a3faa38ac34b1a460ca410680bb02160ccc70790611af23fac36c86e30e2a11e47158e2705764a3470c83591c211c5601487151c5541de0118029020241da830cd23041a0ccc18780312422388c83084711c320d6409084af07a94846715820d056e484470d4d23841a0ac4014802f039a09042de8e2b1c520adc70d87970492388c2018d7887830f0470e420d8c3e385a105d293194e082c1068d231c4a10041268d78a52700cc1ec526f80ca019c9258e0ea42f14ac0e95211880645b61258e28a1c3384c707815f021f100471240119c2e07ec70f92190df21bf437b8fe71f1e1d2400892171c2e387c0fd92190df23e3c37b846b057a019c07e8e130a7a388c83690351c4a05849278e0f0d9e0cac087503587ce387a008c46b057a16c403380fd1c260f2c0068011206a389c29e8e2320da0f9c369924f1c4940d607e8e13035e49bc3678e0f01de058470d8e2504aa43824cfc2550492171a3d2c7a51c31251e15d94c48a7b116c70f80fd1c2611cc08089471c4a493c2b784a3133e03f470986431c3603bc71582b708d6094c70a862d0202)))) (q (q (ReplayFast.packedGroup 6 0x3f600880091af20fc41f78e291c4a38ac07e81af036a384c0af8e0e81fb0adca8680091af2018c87e86bb048e417470a40b7816e002408e8d78816f03f4008950d001235e403185bd048e047c70a8e27007a117c715820b056e090409f89131c42020c7ea4011816e388c70d811b002238a4128824b1c2a385c0d986bb1ff6486c71541b3801235e4836905c816f386c0d980710236004471480091af20734653864308e238ac83384a31c320aec1258e1703fe09441168e151ff600f435d92891c2615d471283fb016d06ce0088e291c3e06cc0fc8643093e00246bc8e9f088e0f9470e42698876127a0fcc0fd1c4506ce70f80110236036c06a80cf1c5200246bc81cd04a2092c70a8e17007a38ac90d86fd1ff61d2435d92891c260fac711907508de389c710879b2426467a08dc11b1c2e06cc9148e1e8367004471485a70366388c32185e6836700246bc85a7036611d41fb8e1d073643c41ec41b3801235e42d38f7d2501052603880dd005a0f5a08dc01122d903f670f801380121172008c011001235e4038954880231f940e6801105860372008c7e5001235e40e680db07e2004c70f4009801238a43f281cd0236386c07e906d1c46359c08d8e1b049e385412480111c5503f608d8e1b0492385c30f8e2b001238a43f281cd0236386c0a4931108b2092470b8067049e385407e8e130b5a486c37b81b30d9e06bc7138473249e11e471190351c4906ce7148e170b5a020c3f68e2108ea171a0a4c1490237002471487e501fa384c03581cd2a1a06cc711810104d211c406e82b11c56046c1228e1700ce16b41c581f908b6508c71387130d6611b437b90ff0da5046e0048e291c561f9403581b31c4604040e6826908e2037470a811b001238a4a8681fb1f2e0a2c13542699c3e06cc7118069020254340048e2901fa384c03581cd207238ac31882b708d60cd4388870f0ea61b2c0d781ab1c4e3844239851b22e21e9471041b3801238a407e8e13071606cc70781ad05660024714950d01fa384c13481d30dde1acca7d426981fa384c2b4826883670024714816103650cd6a8680fd078d0ace1f48e1e84d3116c71341b387fe3892004c0fd1c2606cc7078065035a09a4711906d04aa09341298e1b1c2e38548ce838b06564a9437c86f71fce3e3c37687131fd60a0c16b800908fe1b4a134d22d1c5606cc70780fd1c26040429e8e2708da094c70a81ad00ca01ac0e6950d233a093470b832b254a1bdc81c86ce836748540d98e23020214f471381f904a6385407e8e1300d607342b3826908e2095470d82830dde1acc159426984d2387a141d50d244107e607e8e13035e14f471341b383f203f470981b3035e389c2778e1f24a63b6c71041f983f2387c0b08e2504d3094c70a8e2b221e00420fcc00b039a05540b08e2501fa384c035845b1c4e06bc0d98e2308e2201c1c5922c836748b40d9919d01fa384c836800b039a07e470f838b08b6074c71386e708be09a47c481551c4249bc232426981fa384c1c581d30dce1db422d8e27233a13140a7853f0d3e09a43658067215909a6040807f1c321d1c70841f987ce48520d9c0fd1c2615b490a41b1835e384a09fc1b526ed047e8b1810e823b100c714411783f209a470c410b87de0feca5d40bf9c32465470840bb9e1e35e205bd2711c39004e3cb8714801702dc70f81171c22002c23484631ec6389a005ce2b016e387c08f8e170b62002c713813f0216047405f8e0f0176008c0148013035a06c4709413f9c56045c708800b1c4e146c710811d023e385c05b8e1f0b621d042f5826a823b002c713811d20da543471181b31c35047605b8e1f017e383c2678e25098a002c71381171c22008c014811d035a384c09f81b1a1ea459a09fc571018e036c8d0836b03064b8208ec0bf1c1e047c70b832b0016389c08b8e11023a02fc09f8e0e823f0b2408f81b11af202dc2b58e1e8363047c05b817b87d6387a08fc00b1c4e042c08b8e11016e387c05f8e0f00ca02ec01880230052073471190f508e6384c06e81ad020235e428d8e2101060e64366906f0ea600fc01e84111c3a38542179260823b020c7b1410b804600a40e680df20da03742398e22801702dc70f800b1c2e042ca868d228217045c7088535023a0ca4017800b1c2e0b24120811f1c32020405f8e0f036a02dc70f84d70176042c805411fa3f21d1a08ec00b1c2e0b2405f8e0f036a02dc70f84d7022e384408f811d0176042c0178ca7105e1b843a4817b206e0204041800d1c3238841e583590b4e4bac12085f9066a19b20bdc0b71c3e54341de8e1b1c5616ac8b6400b850605ec70d80b71c3e38ac2d882c3017e383c0da84d70176042c1de800b206d05ee715950d017e383c0da80b71c3e135c05d81458b62004e3a180130795045e71581171c2e02fc70781b1016e387c05d85b108d605ec05b8e1f022e385c2d880bf1c1e051419583bc828b02fc70781171c2e0cac0a243bd816e387c05f8e0f0216008c01481cd01be41b406e8e2308e611bc71387451c41045e16480bf02ee045c0178241061e12cc090411782ee0ef405f8e0f036201fc05b8e1f00ca02ec7158117242211ac1238d790d96385435d905c877b02dc05f950d1c36092c08b4145816e387c23580bf1c1e01fc0d8813f821602ec38b4117aa0e26242e186670241) (ReplayFast.packedGroup 6 0x176c63241f9a53607e463842098a8e52aa102c607247d07e694d84da839b02e42f093d8836700cc94382848363108c38141918c1a088c9d3417ba20e43520a2c23d023d05062c783d10b8504fe02c804f02e1047e18194b2823b183c157411b811611dc8c741179a6e0fdc6fa410f8b1a179a085c60d0c1e127a07fc5d10b0612e207ecacd0bae2b5205fc2ff042e0d4c13292b303220c7205ec2e5072102ee948816a817317842d240b78c1209dc300407f8d2a14bc54140378c0e183c11f401381f602a2008c60f281900362d48485245d002e21f88d1003e4e72004c39722e9001e20e80058c0e3c7a000c00d1c1e0024a028001000e040c8ce8e1a8003001c000926d001a383c00493ae8003004c0008e17000a001c06f80091af2018c7ea8037007e00f40088e1c800b329c040807f1c323844104835922ba410c9754001801a383c00380df001235e405b838900021aec360800b0dda384c0d6921719e1000600380df001235e403a801300020012005cffb0dae00347078007001607a486790a5017d02de05b80050027001c0068e0f035a384c8bb81b51c4e00246bc83f71c3a41642008e1f21363892002c0131c360034707800701be03240048d7900c61b3c7ea925d0dee0014262822d0792169ca4040b7801a383c00380df001235e4040807f0172386470892730df5004e0068e0f000e037c0048d790206384c0d68fda802338541008007018603040048d79001600d41cd824726b2387a006c007001a041c7118011001235e42008e2509d205ea006c0110026387c2748e251c36003470b82b5001235e400380df0802388c05b810b0dda169c7dd40b78022004c70f84ef1c4e13a47128e1b000e041470981af0ace0a0a009c0091af2386c0068e17002213140098e2709ca0fbc7124013856a001c2348013035e105c7094013800e037c08e400d8022001c0048d79001a387c2748e250802004a006c00701be00246bc800d0d7641747fe8e14801b00440a78e1b098a02dc713919d001235e470d86ff000e037c06381cd001a169c67782471eba090408b8e14801b11a439f800701be00246bc806307960fac006917703621b2a05bc0070012002c20b90e48023002c0e681552496004470f9229016e386c15a80091af2004470f800b039a055488f8329000e037c1f282311fe20fc470e83eb1ff602e471491770d761efc70940b78022387c07f80068023001c06480091af200440af90b3016e4b4408440b7801607340aa800701be032406180091af2329c1988f77102a41a42c7868f26d2385a008c00700120044009d17702e9004671280092735001e0048d79000e387c05d8e230022004c23c8e27035e06d48704013802602ec71180071c3e00246bc83f7263d004e00880bb1c46001c70f80091af2004c70781b50419004e05d8e23000e387c0048d7909d2043a008c0bb1c4600246bc9281017a386400980071c3e01c400880b71c2e0ad40048d792a1a018c0e6839b01fa1b3c0418e2108ea45c207ec0bd1c32001c70f8071039a45c437b80071c3e11d4710808302360f642d380fc823700246bc80630022543400980b71c2e0ad40038e1f08ea388404186cd0dc611e471384650e1e02ec7118e2b0c660b5c1c480db017a38640e6811b0d3e0e14891832906960d6411590cd1c21046e2628011016e385c15a950d001235e40318013000e387c23a8e2101061b5439b876b0176388c7158633205e0a2423c8e2701b602f470c8ca72332189c71285e909be139c99940bd8176388c00980071c3e004405b8e17056a00246bc950d00c607340408e4d0b4e0fdc70e839b12260f5c7108e2b01b617ac7eb838904d902ee0038e1f001235e4008950d0236169c7bf8e1d007e02ec80d87548177001c70f84710236169c1eb83930176388471581cd00e245c470c85eb017a38a40098ca7082610bc31f849e823702ec7108e2b000e387c23881cd00e245c470c85eb016e385c0098011056a408c37a86fd0ea61cdc312862d093e10bc20a40fd8026004405b8e17056a00246bc950d00c642c205ece2b000e387c2388013001235e40e6876e8177001c70f83a308e2004c03880091af2004405b8e172a1a07348b88e191eee244c2d380fd046638741fd8e2509d24d2470781b51c4d004e0038e1f24ce388c0098e2b08ce45a2009c1cd000e387c0388e2b08ce3884807845922e214347c440078016073400380bd0176046c262911f02a9001e0048d79001607341f78e25023e001c19480131c1e0554272815f0362389a009c007016e0502003c0b71c2e004c7119229001235e400882b504623fec35d86fd0e6e1d2408f950d1c560f9470e83ef1c4a435c03a8e15000e08141e58e13098a057c70781b51c4e11cc7c291a10c5a1a7c314411f816e385c9148011056a00246bc950d0016073405d811b098a05541948ff08237047c23184691c42046c713411f802202dc70b82b52a1a04760a28e2a8237004c7118473001235e41f292dd1f22127205dc011016e385c00480ba816f0b2405b40fd84d2392c7cf40b780de073405b8e23201e388408d80fd1c3d046e05b8e2300de073423880dd005a1f9471485bd21b103f605b8e2300de00440e680fd1c4e11cc16280dd1c3238ac2f5811b08e600246bc92dd0945046e3f28e291c32543431690312009)) (q (ReplayFast.packedGroup 6 0x35403780270cc21fbc44785e529a91fbe43184850cca45343f748638cca030c038806d00d6005c7c788830d224dfc40f88630a2a45340b991790152432c08b923b11713e3e44b85db0cb2142c7c7868b113a3d9c30e910311213e3e332937f103e3df68a687d78fae14bc43f4f7986e621c27b1c5830ba216720f4c1e9268d3d5633584d31e9f09f41ad4f418eee1e04396870d0e4202fa42ac6770cf22152799c2f11e65239e3f68e0311ce3d0a799c1ef072137de12389b0905f0b1c41747eda48e1fb46fb4a558a2a295278fc1690af53c3e7c485208c5f18bc31a8f289e1b177c5ba4edba81e31b42ef8c7c9d3f50cc6b74e7d8e1a0a4a726cc5d0a223032719c6ab070d22861f188a09c573ce47a283df1e9938a60438e2080131d4c0044e2781de0e2c75f86eb0e4e0d0a712c0cb122a0e0a711c6310c663b423f8c6770fe117e6a37930288eb19dc23a43a981160ea42fc4e218cda134e25984b100690ea61d484d28207040c1c782f89c3f3b6476485b11d69387603c810983e2042270dc4990c91386606280c70a8a43726c7d0b91b5206b46c748fb8ade126a1abc1c106ae23ea70bc0eb00c60adc2358fd49c2b031c06d91569c272f3c1da8be49c233cf478685eb1e65383e0d781b51cf935e6199850c9acf12ac27b4be788d22f9a69bc21711a533c667893c89a47140c6244cf18a5e4cf2655c429170517d633385f50a45329e7a786311e4931061bf942b22412e0e2a18520968f08841934b1f820e128a312c6950c492c068bd839095ef199433485c495e7114c93f844e95b3108c0024ad78782173256ac4ff02dd2b362f28646958b0264809901e9577179439b41538a9a054a557c085054d2a861c182c30c912a46018801f02712a0e884893c9503086c111803494c703341c149ff81c246f24f7c5df13b9260e9fc89aa903320642978527130526269cc8a8c929f124c326492f86822e0a472c8e50c7513d6873854109e923b62a093e691cb25d40938b5c916f12ac27a851c9153295c58044f5895644f487684f490db14445514857976a4c4c563483f958e4e0c638483d82ee44d2417c6650cbe19ac8d14807a7062b1a08cc119243d1fc633c8673163d16e62c685b88dc3422437047ed87d223923dfc41f10ad16de33a85b68f57181447647a58cce536a3d1c463246d050634681408f37182c655476f8a2a50d23b6c2ed20e51dae346892e858b01bc16247498d3e3eaa07bc19d01ed1a2634494a28e8b181478f47438cde22a23a0c4ab29e11cfe18794828e6f4894a5342cf88d60b3a395c66f23e91c5e3398c408e2b3e24947845284d311bc134471181ca4942381c1c122e11bee33192a8822f045c69b83ef07ce0f846f44117822e1bec1fd83f31be51bee79684011bc9045e08b8f2e877b0ef48fc46e3859611ec31e46e19eda08fa31dc63b274a2aea31dcad701fb03f431d8541155d18ee55085050c762b6407e85350dc250b43e0463b8a8a03f2252c6a3094a18ea07ec6e30dc22b5407e8ad90e061bec55785150af207cc3888acd0cf6185c7ce471195022b5c19f8a6327e2053c7b546fb8df62b5a381c6e1285a2b5a37dc6fb266a03f456c867d0dc61b8456a81f30af213fc56b85e322361edc35b86e10dfe2b5237dd2ef152220f441f86fb150207cc2bd836706ca1a9a37fcfef07211bee3708ad70df61edc35b92ef152250b455086e115aa1b8c7b089ef071203f431e852f0596253c8ee8f6f041244a489146fb81fa2b6433e86e115aa142c88d46e583ce15ea07ecad701fa1b8e23d86fb0af503f63708ad50dc613fc7c691f9155e2b3407e935b0f6e1d345508f55076a2b12371c5790dc607cc54046e395ae1b9435546e18dc21b8a37ec6ab0cb24302370c6e127d61bee0f3894f0a5e2a82370c6e109261b8a372c68b25c91b863708ad70a222a82370c6e50c8a173c56b86e10f621de42f28ac5159a160c2ce83b515411bbe2c188b68dcb182c371d2ef15211b868f28ad90a964abc5574117822e3d02369c2cd0bae185c3d193448d9f017443682268d9b0ee4aa583be8d6b167c8e185688d5b4b8c3568af306822d0a356c33b067a2f1234ac69518f2187463e46958c2a185c63b462995ee2d1a312cc7b1906184c640461f80fa018c80b45f982f626422f7c5590d5517a6a78842901ba17062ab94aa8b733c7c30186091ee516b630a92c723e115f630b80fe8adb15d43de456b80b60efa2b4c2ff063914fe0c293fe8a7b095c286c2c9048113ee0e0838489d707fc35644e78aaa4fca26fc3010f51136e29a9344899f15548f744b9842a502224ec2170ef21c6ca03859e88ff45bc333913e88eb1424a4e4469876a0ecc5e9446596c2149c5b5445d9856116e2938c5c882f197ca59441581c603846d943dd835a416a1ebc68718fd0f2e038948a8013119c00443c79bd210cc6f343c1a1b60f521dec2c921910e5e0d686b4866b015c85b433181d64a241c5951e8567068c02981a08517016402a81a4850b0994a18428387ee382208ac11526e109de0f78fca84db15242be847109f509ae28583c90fe23f1a119c5ef1cd60d32116c30309a63f8a07bc0f700a602aa09fc68d047a3f240a794e50cd6197c33484f709f251dc23c81c907a20374a4b82c300ee04fc12b422ba9fa4eda106d55f1551082e94d81f90bc2) (q (ReplayFast.packedGroup 6 0x5162353c00d0d4d22760068a24912f0034a244893801a4fa2448c00d25bd223e00691e8911700348b84883801a460243fc00d232121f600690fa83d700340f54871801a43e2434c00d21e9219e00690c285c70034171421f801a087a06ec00d01b900d6006803490c7183439b485984a2192242acf6d21124bea429c60b084606c41638210909b3e242e6484b8d56198c330868b0a3e457ca614845a21a480241cc66f2205209e90080d50cc61a2ca61915f2075209610a8e6c903f160c3408b84900b0c04402481189821272402c58504ca08ca400c00d01b248e447147ff8b0208123fbc00d07ae548a3f0c54526191f76337830307811f5e00691fb1fca1234a9147d58b1a545a3adc75b1cd91f3e474949c8f0f183c05382ac8eb739f43c042dd801a31fc88282dc8c4f00341b6952305d653b22ecc00d2a460bc458045a98d9a3e822cac59506b244fa2cac607084617fa280d12d25ea199c1e3c42322de49f4290412f801a134c46e803481ab198490040d3868218ea068c00d0b29030e096808e812307c4a90408f801a4c12038c00d043a4b7c2c98e2080df1814323406d8c0e114a035c5450af1018600692bb225209d42694027801a04dc0974025878e3612011c3e51de900862c585d8802f1a1c900400d801a1f74006802101a616a2006c0250f9e03440118251001a034c19090d51f160624335903b22a9003601285cf002e008431384ff00c21ec43e7800d05ca1f5409181f3004e209c402849d11610186006875b23ca1a641b4867711b1009e2e787b10ef21d7401384c30ca612a42ce88cc804f1edc35b83b5001a0bcc2e782cb004e1a74006889f11f2181c31e88f708f6233ca908902804f01c453a40218f0e008400b80250b9e00342808027104e144c96d836900c2490c46340278042034c3ff40178f9e0094006809105e60944038806f002e21a4aa2950b0bcd005e46087cf001a0b94037806d004e005c47e8811077e0ed473f4025811e1f3c00682e500de01ac12e8017004a089c048c0d30fad023e04787e1011e034c31387dc811f1fdc069808f0a2a1f72047c7f7001a034c33787cf01a2009c01185170faa023c1b1818905e615ac04880d5018601c403588e70d3a15bc24f843d0a4102462f18800811f13fc3fb808f10aa003406987cf01a245547c582150122231c179891f0ee2240a048c07100de171c04848018bc2003417988f88123024400687cf26ae0bcc45e8866811f034c86a9537011d1fde3e7800d00de01ac00b80252a7d1f86006806d00d622b23e7c7cf001a1f843fb81f30fb91fde036806b0046005c09c816a8fc300340f2839100191f3e3e787e1245644e23f5c60722711f9e9ec85a48fc33f3400647cf80e201ac3e79233022d1f3e00687cf001a01ac036816b03ca1f543eec7ff00411f56006806d00d607cc0b547cf82ca0e423c3c5150c4d1d6e42a869883ab18242fe41d18c1644e2059c1d501660742395c3e51d89034e006806d00d607940694627801a01b403581f302e5188e30e93168a731f0431340fd814e0472069c13302d50186038806f00da1bec8a1400d8f0e0184069833f001a214c07e852f0fa903f6036806b026605ac0f3850081a7018400680d301a20df4182914d0fad018600692230d160184a2880fd1f861f5a07ecf8b2a6e13fc7e1808f811e024645a852f0fd5023e7e387b10ef20854a3c88b10a5e1f9a030c00d01fa488c3459451229201b403581731f861f5ca9b806d00de1becaa2872b0eb60184288850b11550186036806f0df6551439580610a5e22aa030d2230d1654dc038806b00c214bc46388b50f9e0bbc2ed83c9100a3f4c3e08f671bea398c048808f0a7614e43118fd48eb701c401380170fba1fac3f0851107920efc3f383b51e5d03f6036806b02e603f40f387870eb61f5e3fb852f11811d6e19f87d50a5e214a07ec00d00da01ac918400d81fa01b403792d50df601ac0b88173001a0dcc3eb8485a1c640ea006c06b01fa01b40b981710046005c00681e7027103f6036806f25aa551437d8787004a207ca2893f706160ce43388691090a03f41a08921121623544608801104a1d6c7b286a52612464c29a891b0c3a245c30291150a3e45742fe4825895213fc26183b511f903f627f884b108a20e42ed8f670c3a209c07e852d040a209240fc7ef0fad2006036806b0246049c0b581e70fed1fbe34592008faf21642d447878f0e3df4037888b042a1f5c40f8071112e4dfc426954529de223a3c3c7d7103e01bc03685cf112e4dfc37d87871002220c33b850b0d321ec439787ef06e6218c43847ef912e1f5c40f937f0f0e2004441850b00da01bc3f78893113a51449ab93f7111d2006036806f0df601c4a7291450a9651423c3c78700411f5e3f788931ef2222c1108801042a034c036806b0fae45240b5943b10e2461c7c7887f00423e1c2438529229a3c2c43e866904ca45bc448487f8fde224c28a8883112e21fc7c8c6770ee13e3e06a80c321091f5e09987d69ef350243eb484d8fde224c40f806d00d64b343bb87810efa0cf47b287210f6e21349ad84ff02e24c24091889d0ad23de27bec06f00d6097245cc60d22711fbe06980d10fde4dfc40f837d060a3df23f7c7ef01a60344037806d0672488c18583830d5621642a285a890c741340bb903a8fdf) (ReplayFast.packedGroup 6 0x15462a8820b205e154483085db0bc23d545968be50a522eeca7f8bb0a0ff19dc33c8b16a0c3176c2a8902f20c226544d1502f8c1644e48174fd39fa60aa2817c551205e5592709c3b11c2540be19e902e976317842a8833f176140be2ed85e10aa23d545964b45965a0cf45614a71a4062d124f8c63b13e2498c5384de58bc63d54403496d92da49146f283f51be5405e1a0895697a72f4c29889a69ffb14d423d93b09fb751cc5d54fd58a2a1a5a4ccc52f0a5a266268bc33d067e25024e1c52f0a4e270a5dac52704552a0e541895693272ba41a08a5a90c714bc95c45519eaa17842f1855116622ed44c985e30bc2154460b85e30bc21f9429385d9189d15467ed89930d0e3d543f285cf0e6e47e4431860b1fc60b2468b83bd0aa208fc80b4d178fca173c179864b10d244924c9cf55132617842f18b31176a264c2f085e3182e3d542f185e1100e3d542f185e10fca173c2938c4f03e63f3479982df1a2e45247c588ab025a04d410e82430a86081c212902e9a2f0e1c0e0852f297227225dcc50b0a222fea580cd171771264e2f0899321723f547aa8ffd218a2c0483f50c59ffa430e19f90bb8a5e26127eacf55160e149c5908fd5160319bc8a681331602502285cc99321723d542e790a0932717847aa88f10bc2173ca2a82f32396191c3058992a1731f9418283212292016409688a50b9e0bcc047889309620f3c21283ad0c8e192c22383b890c71f942e788629fb723847ed50b18a222e2a857c511160d42b619e92d8976b0cfc5da4fdb9eaa1f947ed8ef50bc617842e7837f2142305c2938c4f0a5e145434b89c8a1430dfc89291cb03ba0e1c06d8e209ffb0cfc7fe5085867e2eca83fc33f0a4e2e927edc5e11fb63d544784fdb8bc6178483f8ac71fb65154297894aa0ff17842f18f55100e3d54a2a833d20ef2c1c7eac52f12c1224e1b088ab03de224a173c2e700f209822f8c05500b2069a257cfd5280225120a8c4af02a10d4e132835323fe17c25eec2e520492f3e5e78bdd0a5a30225efcbdf181a14a45e94bdf8a4e2f7a83ac57b02ca15da839c1f320db3f34834c57910ce15fa62acc1f0a4e3152726c5131c99419e2a3857aa0c3176c41450598932124486950538256512a0a8c69102a13f4e9e582aa891f125c24780dc932b14b44ca4f7986822a7a7aac5db20a63f4c7bc85e11ea9414e2ed8fd30bc227142978c129763176c5d84bbb8bc24bf2069c0d317752f3e2938529179d3eb67d69438a07305dc89e452589a6149281bc34115592b4e1a08ad29ef33de48e58f790b9e0bcc897839103ca182c80b50358a5a301a818c1d902fe478a2e0c4ab0b81084610885fea05f1e9428e501b86de0dc406e50178bc2264a809c8670c89403e2b081c30a450cd6227833508a53fc6458813102d53f4e7e98ff0a00b182c9f24ffd8bc22e2a7f8c23d0b9e1e942e38ff11f1211e428e4ff1847a1a3c57b85c50b8e196c1e04fefa3f23f8e2e285c70b1e429a7edc5e115393f6603b8fd7914a17127eac52f27f53f4e11e85cf1f972bdca594c47a406311a7bcc5e11ef13df68fe8b9e9ef33df47bc8fb18d2214540a78d849efb082c7be835d0b9e1a3c7d8823d061e3f2c3d2882c9f973e242e34fc9914a53ba7bec5e3047a2ed43f285cf0f4a3df47e3c68f047a0c3c337817b0459137609d84dc861f0c3ca874fb19f62082a7aacbb11f863d527d8cf790fca173c11e8fc703da0e441b2836705e23ec406e4fc78bc63f0c7ddd34b158d3ec63d284298a8614740c68fe5084a10a49ce4f799ef2178c7d5c527182d2f36294852717992aae98e8aaa9f2f4f0c4a54f8f896244aa7c3d36f15953e065d9890d17713df61a08ac69ef3178c62749b98bba14bc4dc421f843e0c827b3cbb11eab0d045614f0b892603f4008936b24793bd68a4830506420874112866f11d3045409688e89cff07cc4674e7da88e0cf49fa4e71895a23a2731c915115607d60fa82f1072139663d78f65121938a6211879a96030c245804e2185e644bc325860b0f79253e305894e9b0b15046b34d45892615fa620c40f21cd2e1621585fa9603079c0d3924d218239c473994850af52b5e05381a295031854512c265262d2806397903e91f30b947e6469783da46fc47c86968be70cfc95a45a387720eb217bc2f71f6110d62c287310e661dd438587890b464acc21a85f29383098c8b749bd85e20b7c06e49919e662302490c2d905ce0372451c0c71f0115762ae80dc886303443014025804a228c21884371b0d247e1b4895f1181246e468857e8bb30f5c2ec46e38dc648f20ebc17502e2075c0aa48e384a602ea40fc25926220972400c6670cd62b5a065c0cb01ae03640e081bb1002238c22581a28ebf12a440f4551a3f215443af40af81f202ba006c00d1ea9245e0068e289217003471044d3801a134a2fcc00d0bf10ea600683a89207003454048fd801a31022f4c00d0bd11c0e006870291f300348a948f7801a4f8a08dc00d02350456006811491c7003447148a5801a2292474c00d140104fe006813e91bb00344de422d801a08b246cc00d201d23560068d4481cf003407348cd801a525a463c00d13810bae00682ea91830034a9141b7801a06da45ec00d132122d600694e6916300349b24741801a1d02456c00d1cb122ae00690c48ebf00343af489f801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc5be47999f8626fa1d4c1f7075226cc4ae802f0f3217647e68f3305be24dc182947106c2220c4cc84b1031924de7e68a710aa245540e48a3909fe1a643d8872f139214bc49b8133285d1e661d481f716362c041d481f7137e50240f2813317be26cc4ae802f0b1e00c487a43a983ee154459790b90f32268c34c87b10ef21cbc5ad83051f16453410a83a90f852d6e2a8937525fe14bc49b81332812079c10a81a11cda05dc59e903f16e1268e4d192fe965f07dc2a88ef50f3229c497f851126ea1a64a1f8e6f0f6205dc59e8a0116e1268e28289a2934f15444d38e6f13ad0ea62a883a8963708fc4df49c996362c323e1cc170a5e27223cccfdb0a4e4bfa1d4c1cd1cda0ed461241f78aa21f0c3cc868f060608f419c8fc3296605ec40290d51f7e07dc10e815702b6056457183a9165e47443e04b2f8cde42dc4ce8f33072202a4128845125564962571c55115c62892402c3030d1e08f419c81c5100a3e2c48290571503056412b4805900a25d60668e24900b1a3c11e830f02f63f1c44888a5074a17323ccc7c30aa21e643f88a8112ea26cc4ae802f100a51c47c5821509622cbc34c8b5b1cfe398c0c6899696b7177472c877128312cbe2a88ae395c650ca402c97515021fc42a888050d321edc35b8b2f1603145c8728133288120162a8880515c739fc974497595021fc42a88975122a0c140618f8b229a085425885f30d321ebc8308f65083e147429a924112c6527c3b8908492eb2a043f885510be64c8c4ba87f11786527c1da8771042a502419f8c0895031fc42a88ae31502289434c87b10f6e1de435b8b01165f3f340f982cb22aa18f40e493609603154446490e5140a2094a044ae38aa20c147c5914d042a289434c87b10ef2329c7368c1b0a5e2732540c7f1144a2c045ad8b110d5e2d02512c50b0a223012502d49518b5232660d852718a51e663e1855121e23bd45028a250f3219cc464932312eb258c5858b2f281208543b848c98aa247943d886731786335ca4f8771042a5024a1f817712e91e665028ef50aa22c044648b5b0f322d02512ca051dea14444648673144a42bc57089f915022c2a502c5151dea26cc5024a25a93e19cc30a8ae3067e2d245128a0a95c70cfc85848c98a2a3bd44648b11067e2e54502c95d1f9a00bc8aa83d117c91e665718a0504ca31043cc4bc38aa247943d78f650ce60cfc7c04b5b8aa219e434c87b119ae0cfc5e149758e5e40fc5ad897519af1cbc3bc93e119ad2d6e8618b5aa1e33bd4872914d026650243348309285243c444850f587a21a3420f85c321de094ca4250f187a21a346fb85c2a1cb2a249e089b321c32574603c7bf005d20169dc85110a2653349fa951b0c2a301c4028a288f871a1c3e183731fba438471d823d061e3f1c2588b7ca1c31f0c1818687047a0dec1b98fdd0cde3f0c0bd830f031242dc9e087bf28fa2df4042808b01824366251845096fb05ec11e8fc71122487401a47c38d0e1f0c4d98f330bde23023e1c68724021f0a2f9c50b0a2217cc58147c38f861a1c28b8a89229a04cca0486690612075c12982450b892c865be852917492646583852716411f0e3e189b30d12264277ac9151de91f0e34387c30d0e1544544914d026650243358669060e0c24a148225026e0f444658555083e4a8c45684fd093605846fb88e6a19b0c1433790b711e608948a550319e3242347824cd7867e278a653cc290a5e276a4c0c981170d0dde1bb837511052f4e18289150cde2f4a604c62f0aa247c43e587770e5a278c5aec505130314bc4c0497592ea14bc5ae462f930e14bc5c744bd93f214bc492402f913e00ba11bc62f194d084e11b8212888b111425e40bb83ca02ea222c52708892f4e343890a973f03148184b5f9572149c54f408f951e14b454f402f917a00bc0474b1b984a28c49318b5e85470a8c8ad4977806210b249bc96513ae24dc93189768187030c8a44aef83e626ee95381c502e5268e58d833f173d2576112919a842709d4109495b92b614144ae4995932a149c29789ba932b302429589a290532bbc414899497a3335c29793da932f2f444cb89a497a314bc2988bd0933326645e9450f8a1e141455450c983e605d2606c4731c6526fe4df89a70a5630324dfc5270a5e26fa862cb070a0a2c5285cc6770cf22c6a634c61518d142460ba811102e541fe2af90908a4b066c0b54191814206420c3c1870a4933be00e821b2a71087e182821f22912cae677825e93ef0cfc5958ba4934327dc4d050358cea41fa5edcbcd206a2f6a830cbbb067e25624d0d3dd13412bbe41489a293ab27542978c2294c3298419e936c94c32bbc1a08a60960b0d5c0e08afba2760c8a545d45f15152be62968b7c95d32be457d852d160904de09b8225043a2ba257cc5290a4e2be25d7cbaf0a4e2e52817cbb5277904de1908327026e227a5f2c1c926f92f5e32582430b8d2ba644f8027064526ae1a08ae8933b2f5c4d5852d13392f5e297853117ad2eee9e2852f27992ec64ab852f15cd2a2640c833f10c7218c582852b12b527de29793d683c3078483349e393c6282a27dc3051f1613ec7cd49e39692498c5c749b98a624bb24a2c9f713c5250e4ac894313720cf44a249b98a620cf454449438a5e14b419e894292b3256457c853112b52566297852d12b117762ee89b9180d) (ReplayFast.packedGroup 6 0x27d210fc00b209603d625c800b0bda03d428a821f160e14b4297854121ce2bf44b093b103ce04cc21f81a6843f12e42f680f50a2a3e34005855106ae25645d888ed21ce103c1e1821f064a14bc4b28925059a242425d917e864b002c25c85ed01ea0d5c7c6821f078619cc4ac90e7083e46ac0618324843f2564873841f2356150428a821f116d0f0e588852f12d10d5e43d8b5a81eb002c3c380f520ed0c9600585ed13f22c4457081f704ca188c58440f586ae154400584b90bda1e1c07a83251762256433790c1078614bc4ad892512ca25a4166917e8787002c25c85ed0f0e19bc4ac90c106ae154407a832517622c0c58689f91622185416681f728ca45fc584879f0da6131c1e14357801617b43c38aea864b2ec44ac835715d6264c4f18325042a17cca4e49e38a8a19bc0b292010aee198c744851c93271514035952127d613fc23d86990d5e1edc58689f9130f1adc7b04787801612e42f6866f0aa2079c09981a70f0e2c5458390c50cee14b434c8afd21821ebc4c38b311eca243459a4987a10e54823c3c5ed0972154407a87868bdb23c425c800b0aa216144c38515277a14b42978a571506150487388ed2762103c3568f8d08f618a430a85ec930f002c4c98677165d1e1e0f381332812068410a81bf15aa527225cc00b27ea40bc005855110c62644a048215293a19d425c852703ee2c8a317c78723e112e60fb944e81eb07dc81a400b867e03d45d98af9171e002c2978986801703d433c862f0972278c5c7855125f6079c0998b4f034e06840bb800b173a141434c8a010f612be607a89be93c703d45c0852d171d18be19f80f513c618ba4fbc5352761278e43d84b993ea03d619f80f4855b022404282ac81eb2c8407a84b9163619e44fb8b5716c62be44f186af2175278e0fb89e31cd62c025b1c4b916ae03d458d891521ce2d7620f80c296af20644fbcb21163603d409989f703ce2d5a4fbcb1b281208542a8867927be52744fb4b219636481425c4afba1d22bea412c3af10492c6e58d833d128214bc53b4b1b964203d433c8551205e14540f391b10d5a4ef43148b1b26c52c8607a84b9205e2be628a88ec952f145454b44b981ea12e457c8b2120c22d6e0f3813316af069c005c51521ce150400593b096430cfc5904b278c1a02240428b6305552c8657c887b17752c6e3d78f650f6e1adc30a94611ffa18da57cc8a90cf215448568b2707661f2a25cc33f27aa0cfc25c497d92fa2de42948b8892fb149c2968b7a89732be4590897d0cf2154425c949c95f308ac2948a5681eb0cfc07a4a6d8a22142c54c4a1d8a162d5a4c2c50b180122e62968a1c8a1f279429389e88a13143c54c8509153517c6535852714d90a9606080cd05f103d607a82a50abf26142978b8a854b2d6c07a86790aa20a942f885850cf2157a2f8c5f10f622d7434c45f1878612a44c0455f970e2e440fb8b8d0c2609aa152cb5b01ea19e42a882a50be216143bc898115f239b2152c6790aa217c42a882a516b622e42af45f18f624ad434c43c38b0a1de43d48e6d05f60f0a2afc5850ef21e342ce8e6d075e08547c585f10abe473c3cd4af9842a19e425493430f5117c63bc8af91635162e2c28640854b206407ac58b03ce2d6c09983232812469c0d381a10be219ac334889f037e05ac07a8b47015a07dc20f818d07b60eb4152913896b719e459790ac96a715149f54b2f8d5e4ef257cd1f315f12c6e5978b8a904b0854371458b8cf215447ad858b0d321ec43bc8b1b1049162e2a88b89172e08ac254813306460c9c0fb82fb042a2e9c5d2858b290d209629393bd171620941934af995f22e2a597d3bb16f12c6e099833d0a4e29da572c615212d255e91e88ad00211b8e37180fc8a63255c2988ae495d748144ac4ae795d6149c5734b0194162e445c682851691157e5a48265141515762af855c8f0f08541d7878694e30b0412040c3860a030a17bc60b05ed247e1b1891e80c347340304a61892652ba52ac54d14a9040e1618102905f00f4944432f86aa20ba08cc32f0231237634888dc84d7176c135422d8cde08b246bc0e911ad28e648a88aa8e8746b43a145e9895617a24e4c403299d0b4607582d090df0414437487394c221ca010c68100411e1e3c38fa921d526fe5d4895f8a4e2e3a0fbc1f7240a257a4d3c23b05b2095a4afc1f710f6257c4d1c8f92781257e0fb82ef10f6418249bc5110a162c0a45fc3ad0cc61722449c2af055a0b64143480585b209621abc66b06ae40ea1d4c1eb034107de0fb85e5075220147df82f3224a058c4bf480587520c0c347823d03ee1794a598fef10090ea60fb85e5075226cc4ae82f3224a00bc01983bd11260d7c325888389a61094434851c877b17944d982f3224a220c85043a983ee17941d48915060a3bd40619149229a00cc00f858f077a13ec06b80db05c208eca6c825f09a61474a7a81630ac2351483043bd8b1e007c0198bd2875307dc1bf85e50d0e47e41de8fe31f260ea2441d1f906d621a43254799876a0ecc5a947378cde23cca5090b68e2301f438843a9a0fe17941de895f06fa171c39b80c723c2182c84e41f783ee0ea43478303047a3f0ca5983390f3243547df815b02ae26fc7e682511fc615e23ccc3a906061a3c11e830f29663f0c0fb880506e63f743cc8c4713321f0c4d3852f117e)) (q (ReplayFast.packedGroup 6 0x2d4892815712ba3ccc11080a91d9e091c8e5851728660c54492838927de182c1dc86c10c3e0e1c1958e8b1d291b063608dd0924b19bc31f434985760d22432cfbf12b5187e6d0832b0c3d20ae78e82b5023200e44f146c19dee0fdc7804387a11a0d0c37886c113fe39441fb8e528693038c7fb429b8536374208cc0eb05ae3fcc03a40b5816a04644928fcd04aa0e1c36940b5816a04641a490d506420974183850d03ee1b4a1a4c119124a188c0f98ad51f9a0b7c0fa88f9016a08541218ecf063e0d244d988650cde0d8451c89611055219608c895d136600bc3df899686930c541b483488c474ba46218503184d0d261948edb071240c40ad83390d1e188c4eb852f18490cce110895d07120c5419483430de21b0458180a9205209dc199825e8047008c57040b592ca24947e681f3069202d2311c8650a5e188a4b2c25102323f34a0b495baa6205c2492c119282d242e79c8e0924b20fdc40a8f4c85373bdc1f28efa8233046414d890b12b60c8486a830703ee0e1c2868258870f256c19390d51f16059c0ac855107120c5412482e505be535c0e99433124a21841c3495b8aa20e2418a804f049e09147e694330a2e08844ad89b3005e00c47828ecf243e40c41958e9a92b709141c4831506523b3c818429b82320a6c19090d5060e242c0fb826104ba0b7c12049599f9a2c1a485c3490231187e1a1908d0e46365c8318daa888f19bc48a830512150a6e08c855107120c541a4829b03ba07bc0f994330a2e07dc112821d044202a458186c10de20d0c19489b3005e00c40aa8e9b06561434782429b82320d242a8831503ee087422381730c3e0a6ca19892515c622f628889848537382414d8ed48c3f35e412f429b871240a412182df1cce0a6c85a90311d4a0ca40df444784420874112811903ee15441a483890cde0c5428b8fcd2052090c56a8ecf063e187c1dc90b714ae292c89c84470af61aa4349896506520d0c37886c112d1187e28b8ad502b604b47e682df03ea07dc2a883490cde22f44d9895906da247c22c854f12c2239c7c489651c22256c4fa83f71c1e187c78b82b91e05258634e86a70c21256634983c111ce1a74308843d12ca38441f28958917b145c56a815b0aa20d241c4831506520d9c4b088bd13b125864b08342917b475422888bd083203724b0c6f10d821c9c37585630ade23644ad8e0f13f10d260fb85e6823325841938f8b21aa04640b3807f1f9a2494430915483a73a6c782832b2061046608c838912c243547c58327026a0c841838993062a098412e834905be0bc41728fa30e4e1bc412080a90dd61b0458389b30cd219941c485630bb245542e181a91f120f2c4fc81d3163236fc6d985eb1b71074e0e9896d01c639046c685eb1b0527e6586896492c3264c1c4866f044a0874110807f03ea3f340f980a9049e090c56a8ecf063e04b44b08aef124a05cc1ae833721da27e410586251db239a470690b51d4d27e658a858f161525861c481f315aa07d40548563062a0d2437886c10e4e1bac4c9815b13f2082c58d836306da2bec4b089ff1c6a393c71890791cad2c6e3128ed91d4238340748ebe93f30e240f98ad502b604b47e682df03ea02a42b1831506921bc436087270dd6264c58a802d13f2171c1e7839b1156037458281a912c225b458cc9ff07fa38f24fcc99313f12c56103943c93f30b7c2b18389062a27e41cd85c693f300b41a486f10d821c9c37589f90b8e3e243cb896503522c364ff896d1c8d2c2e1e085c896133efc181868f20812c0e70489ff1ccd27e64738f8913f22592580c471163d264e5808b03016a04660f9807e816b0b944ae82f10152092c12a85e707120c541a486f10d821c9c37590d5064219a43328f8b160e158c582811912c2173405a89ff2012264a583c51713752c0e1288b019f9a01fa1e0d0db040e0f0257fc3030cde1f7486d820695fb056c2bf4a57873a0efa4fcca5713f12be66e28dc707be370a4c9c03d13252b865708dce95d711449e04ae19b960f7c6e64ad5864604640b5402380460fdc1f58ef28047008c77c4a838a1a097a4b6c0e903a5239e4b688e6816b0d2439186f11ff61b04944807513fe02d471b8e2d255a38e24c6c3f707ca3a3a4b0cd8f06921c8c36b8961131a038c0e94a578d821bc41a44a0180b6017419349f993fe27d64fa83f70806397a4face6507fa396a4f1c03f1cb927663089138932700fc724498d9af636048528d7c92d327fc4b4840307e239824b4c95907d639924b2cdff1bbe17ac70649619b2236c48528da8800327fc85e800092b73d4c78d85eb1e9525667a38f3f0bd63c524aac6151f3908de11b8f511e4e18cc7a649259f9a0b0c1b4836d15de093c1908665136631fc988490984ca28ca476c52f139523369a88390916f036c8194865983a30544698c288f7343541278fae8f0f058c8d946d393b214bc6134623938e276c46989ce8be74c6449645ed830a44045c184d303d60aca263c9550a5e2a9a25dc98d0a5e2e5225cc7790f1a47c4a368a1681230dec1eb83790d4e024406e44118e7a10421abd16b114a2332192c6750cee2e6a10fc8cb2542107c0c1803481eb1a2c11e91f90bca3f8a005c00b01ea258c25c80f50016087c3dc8b41064a2c2c1ab8b1903a2141459e935703ee2cda25cc0f50016219457f432581ea) (q (ReplayFast.packedGroup 6 0x22fe2ed85e1182516ee43283050cde245406190db074616ec87386929143145434948918656389a441c89127a6220c79b83e71e61227e76c838b1e55224671588a11e6a0fa4797488387e60f847a140bd817a008a3dccc2b0c2a30ba1d8c7b907623062432c82b0fd62574026800b10b31efc4b7802e878300bc26983c0905701348308cf0903f0984538825c8fe742249e043b187620ed45f447b987660ed45ea47878c0e17ea3b5c8590c891cde29a938d069d1b0629789e08d1b422427d461f8bce2caa2cbc3b51d8112b62f28e4b0b1a3b8c3a243c180620f02062c0d7018a0be2210c8ed18310f2e3df8a0d00690f06215882c83a726844cc882911a626720a6c42121a102d63098c6880b317040e98740809f11dc301404d809a016405a8fcd0a2a07cc127824904aa0b7c3dc8327064205644d9865504da153440f404d80b2013486a87871f7d0136027804d00b207948d99408809f449402c8163064e094c1e0404d809a016417291d7168d013602c804d048a093c02789b3129a02d4129814d064619ac332889f0ed612b47bd83cb12262baa256c39102ba05a427c414d80b21e1c026c059064e058c1c889b306420164193804d113e199433580b505be059c0ac865509f20f340e4931080b305347e18058863f12b4906866d08a2164c308414d829a400c02c414d80b245342cb89b3063e016405a82df05e208940f2816b029a069c06e92070545165ea048058871f0ecc1da8bca80b301640f9838f00b202d428a8fae871f01647e689b3071e016405a851520d105168aa839080b34f040e8814500b202d4348830302f63efc86a93c10cde087485b87eb06ba2c142cb80850116030406790d88b2f17e408a85970a45176630391af01a105160a280588b73214428f45a384c216f412b405980b207449e040599366168c9e085b9064208742f38a83016a16e4190832300b200bc17887bf240e22aa2dcc30521c1168e05a93c10b46087411285b90646227c05a8ef50f7d16e6337831f11d1168e05a8ef5064e04d46034145828a02d2279c4f309f914f61dc88e689e7056c279442787ca3ba2212c68d079f22942e643cb94020f2a1dec473093d0c2676883eb1d910a0e1848283080a0fe41ff8de8866723d4738803486130a0c18483fb07e6380a184cded08023cda13fc44f1226239a05ac30904fe02d4193824f20050c2609980b481970724065429b9bc23c941f58f22813b0274251428385360c241fa8282861338041fe8f4c84ff02d40f2813315a9088691c843083a7109406e40bd865636644c692651b3502d618a8333016a43541908f8b064e26cc183815902c644940b380bd04420e241c890690416179c12494d12866074a110c333016a0c9c190816304423e241c8825504922522110c0b506423e2c184866b105902f605a83270666058c05e40b5866608844a680b5049e3f34a19851704a60f041de820b1cce09fc24d83b91e9a3ce421b823717cd09fe12983c1077a082c1278fcd2866145c03c8221043a013c1e78427077e00c42c98337058e09fc3c39148884f3d3479c845107be3e247a243cf8946033c943802e877b094c03c8221043a09140278b09136600bc94383b90856163445f83cf11563e943014333866643541908f8b060e109c17983bd0a79109e4ae833321aa26cc190889f1f1602d42d1826104ae25640f781dd0bce08ec06e84270b71168e4ae833321aa26cc190889f060e0c243348f8b064e02d417882e529a20cdc2ec825d0d82059428b87eb0c3e168a2ecc0b512ba0ccc190866906120c1c7c582e529a20cdc86a89b3113e1764360caef0d82045c7c486028bb302d41998f8b0bce0c9c86a81650a2e1fac4d985d922aa187e91c9066866f0ee445690d0866702d43379103043a257405a861f066e3f3412f851728660ccc4ac89b303de077401785a38b260b2428680dd079e109c2e192870cc6168a199c97f06650cde1c783368667082c19943378e6e42440b982df05e2088410e895d016a26ec0e2835d1f4a0cdc3f587590863127c46c80cf08610cde39b8175063e19bc0b989bb066e23cc10e895d21222bfc30f943324b11cde16f824305e2187c10e895d016a145c81e87eb15aa0ee4096831f02b61cdc4d9802f0fe620ac47391610af520ae47d812e8fe703443f988e71f120f3c30188ab23111fce91c87970b8d1cde16f824305e2088410e895d06ba0d9c19c8fa50cc2226c01780dd084e180a360d2870935187e4ae80b5048e09447e685e70a2e0e440ee8865063e055c9c589b3005e4a1c9e043879eae2fcc615932b18b90b3e2fe85ff0116034214dcf391e6a100c6f540b5816a0a6c1c382cf0783093c3c38fcd07223efc8a4832303ba19943258e2101b630321c3c29b016a1fcc05a829b0782472c89282f3043a0594a19861f15060e1c199461f85e6097c164912503ba08747998059025a25fc4d9889101ba0f3c4418bd687832b540ee81f30a2e21921c3c55100fd0a6e05a829b04a60b3e193816322490a6e05a91cb224a0bcc2f2851703ba219414d90d506420c1c29e429b816a44940ab831f025a2574799822101523b3c123821d2396145ca1985e505e618b41c4866f070e021c582889106c60d7451c84250d261cdc1e0829b022e20ac2398de11b4237d46fe8e0b1bba381c0da82ce870f) (ReplayFast.packedGroup 6 0x3e2c82b855e83a7163411e868f26be436c1ea83d7286504b601784ff025e0c0c337817b097224547c580c3043a134c096869121b63aba096c12d025e12e47c5821d02f63f0c48a84d3042a030c1e0802f1eaa074c20f851d17724ba451288bd0a6a4b3c73644b9825a12ec1e0812f09721c5c01782151eaa2ee49748a25272222f21e0c12f005e13fc3f784e7286504b6096891501864a1c0978fc3025a3e2c1b9821503a504b6097817b097608747df812d0782021c044889b0bea0b3a1e0c17b1f860f022afca81067112ee86a812e805f04bc7e1802e843f46e410f4467845209ae2c185b4805f04bc181866f02f600bc48a8f8b2292030c10e812d04d61a3c9ca81f7114a245c006426b825e05ec01789151f160874269804d229204b41b9821501863d54181866f04d61a447d88071132a1774a0b8675293909ae33787170d321ec43bc826b0f8612ec8a88c1e84d71c5c34c87af1eca1edc35b826b1342157c20f851d0a6a119c4e69345138909ae34c87af0ec61ec43bc859f259a52742d2858110520ebc20f851d075a422429a83c5183a368c61e402f825e0c0c026802f04d61a3c11e938b03ee52cc0e2858d0706173406d87dc84d70134017812f1eaa12e438b86990f621ebc3bc8f6504d626643e184bb185a307c7e291930a6a446427144bb8a5e1bbc4e8426b8e2e1a643d78f650f6e1adc135855f0976119e297846728ca28aa25dc7cf139909ae38b86990f5e3d943db86b70f62164c29784bb0b6626045c685830c2e09aa2d9d3091f8a16cc2c8882889771de44ea84bb133a28d42e585b31ec20ebc23d8fa08b271c5c34c87af1eca1edc35b87b10b261ee43e7d32326123f144148591139d1ee63c6877913aa12ec4ce893b0b963d8414283af08f63e844ed45938b261ee44bd89730c2e519214dc9c3130500be097817b060619bc345829b047a07dc2c689af0b9a436c017429b825e1fbc0978f55053617744ca94170cea1f3a14dc12f02f63d549e085dd132a4ed43d887790536172a2d9c4e328ca16ca3dccb490a5e25aa2d9ca2d261228d22c9c9270a5e281a25cc04d023e08e4a79937b22790a8e23d84b885370ebc2d9412f80da0a6c026800b0f72151471d932d026e00cc00f812e818f453415181332812079c2c9895d018d1ee614d804d00da002c1e39060890b198c242429b809a002c3dc889105362ba419f897c8537200c14d4891809a2a222ebcb310bae2cb2415d03f08fe3d7a002c6070d0e00147c487d4878f151406a83c68fe72d2c2938b488f7324543dc842b026d1ee633787f288ff098c0bb847e8e5736d475e83f70e5518e606b828114c907f60fe86388f5b14bc4e945918a6a4462109c59104251b0610480dc8d4329941c2469397b214b4601468d88e249a2338c10721bd10f634e856f087a14721c3c38707623cd2322c8150c8918de01c83308bb70ec445f85db1c2516fea2692a6877b0ef42bc45bb96da099452345b38f76004c7d043a381a2022416742a38cd619941d140c7834e0a8c0568e73018d164e099940903ce238a1d1d4b521ce150409b83a326b910ae0c2831f896210ac291406d80da51c418f45618a4e315a27dcc271842187461744f38b0616cc8a7859e89db309c4848b6089c7138c99f934088cf304c60d8617182d0c7e026837e818f031c595429b826e05362c981b3029909ee7399500830f045c129888280db0134337831512ba219448a83052a52030c7c58215105613cc036839b074a436c338827b0ac60744844800b1f3613ec06380d7056202a422890e70a3a11ec86581bf0a6a15bc40a85bb254e169c2df824f0536188c0c387b91a4618542818c44830f061c3e486b7063e49541fc8ec307163c8218fc89f0c6e2f1214dc29b063e3b6c3dc84f10c2a177c63a431f9e923a6c7828e671daa3c9c0418467035a0cac07287ac85373c1c74e8f2911223b5a13dc865060a19bc48a80c300da436c1d284f3105654a4026928709f6035c13d84ed0a3901b6279882b10ca2454061803112ba01b40e890e7063e0554258851d031a158433680dd250e0a6a271cc2d265e30a214dc04d0016245406183050cde0a6c34985e7041618947ef8f471ea20f8479e429b809a14d448a80c309623e2c10a80332a52163c11d8447075a171c33883af0b9e094c12884e302e61f1486581870536188c3dc84f10c2a348a14dc6d30f7213c430a8bc714a60b3414d466d80f207c40b94561905601b42798865122a030c02684b10a3a14d40e88f8b042a54a44ae866f0ade422400584fb018e02a422883af219a1b4c33888a10476171c2e784e30f8a061c3dc84f10c2a1b02278c52f13b9061e350818689c71de42d28420863f0134432882b2a5219bc06b868c830f320c5e38c7514a630bc16692c080db13cc4158865122a030c019952912ba0134036818704f712c428e856101b64a1c27d41878392061a036c865122a25748a480c3105654a4026831f0cc201b40b3807917ca481c463827b001601fa13dc27b029901b6026895d10ca54a448a80c310560c7c8a48033022a13cc271851d09e205cc45192c5219601b427d44e389e6219448a80c3009a2574a94882b063e4524019811509c61472279c82b10ca24545ae431f922a45240198115060a19bc7ef84f30cda164c27d80c70d3a02a43058f83063d)))) (q (q (ReplayFast.packedGroup 6 0x218a0e8c02f03a204dc408833d117e236c27f84f514d9236e31d91e50f621cbc99189f0917f00bc408833d026e21d45368590917b24fc2978a6a902300bc09b8811117a12f68f287b10ce6258c25e949d0eda085c52c48bd89fe24dc27ac7bf09e9204609b8875126e164409b476d8ef214bc49e8811246907460e8800b05ef224409b41d1826e182c34f82f303a254ec88b869d116e06ec32e911305ee222c3b682ab04a610fc28e8523252a14d4876817109fe1f020e8c13703a222f44508863117b078409b48a1867a12ba2c8c5910f81227e249938691371a7432d911490f7183c43d869c9123422443dc65b04090b8e249860b084616a20f0c49303c2470430582f70c922bcc20d82e290ef0ed454d40b7884602dc333859490cb14b461148599e8239b2421c5e52a7520e633983b30a260732401d091253d14c611a94b2877b14c41de84e68a63435429842dd8d160dec8db837905ba1aaa400c02f12811f76131834c8fab00bc5438abb14fd14c61de8531077a00bc4dc88a88f9f1f3c19e89aa8f9f29e419f8a5a8f33507c1ef925a8a630cf41a085308e7f181416385fc8baf465c19e8f550bad0a9e172873f04c2096487982a71eba0d74975473f85ca18249d443bda7821cfc1b489a10e7e472c3e788f903e60d747aa879909fe3f3417883bc8f3317cc4ce8999042e19cc8f28771039a1ec41d987990e5e1274380898e8f9f1cfc86a8bd08f73160ca084795878a17323afc1f30a2a111c7d7815100ee04e239fc04d128517ce2f9852d12551ca603c82f104c11b06080849e8d0f0bc416f887701b904de09b89428d0b0cf41e14059805a0162109c21b04250546018815085bb183416e468380323fc2325c02f212510d610b84348c734b0c35545f5a37e10a436045bb8cf22c422daca8f076e2a7a2d9c515279d157e2888a1c8aab4d5454f414792fa0d0454540a1803222c4a8c405f8142017a090c30b030204ac0a38f69024114267ad83410a110c9633b8675206e0c9227ecad3177d138e28884e289cf2eec1a08bd0877b0ef43ac44d383ca12e2268c1ed23c512e60ba8c3702d5121633b88da86670ccc01a866b07a213f213dc16704f5116e1ae94c6888f07cc28a814f02dd0f0627f943306af07947d74345954e2a8c54c946715350c9e52e852714b10c1e8868c0c86072a4c2968aa285df2a8c2938abc845b14d47e04225a8362b0210ec79513fd075e95a834114d906e60ba8171037205520e2c6050fa905ee5ea8093146504de0269060826b0de435341338b1a1342063c5290a4e286204ace09012a399a061c0c3163a1a0459d40c38d061a1461f406d80d61214900402f809a031c0178915060a01b411e938b1f7e43541b98111043a0894273822c80db01b40638687005e2454061895d0066163c223402f826a01b409985551f1a46e4255802f10ca147409b841f28b904ce063804d0cde04cc03683030d1e08f49c581c512ea0e0c06d88011f8d04ce0998135860645340bd413382f604d44018137018e502409980310b1e145c0eb824504a64b5a0bdc5b3026b031c026866f026a0c0c347823d02f60c3c3f790d512ea08742698356826b031c00b806c823f1a042ad40df8d4e114a063c5bb023e04d486a821d05de0c14063866f01be422429f40df805e01fc08f813521aa08747df82ef060a17d40638915044a134c31c8373005e18941948315031a0dbc80d86a703e22bf40f8807901be082c2f38ed91d4238341a281ad0e52405209ac11f060a4534017807f00da047c48a80c7018615147c7411f826a157c0638135023e45344ae8307043d047e09a811f0abd0c8e269841f0a4614749d5819b29ba114a08fc13510f604d47e18135026600bc06381d10bea0134191832705f6085408f85b50782116c2938c570ebe30ca1e0c3c11cd612e22dacb61184216d45c945f58fd6031a09ac02f018e04d411288588b77074406345b5946630646158c27059a17443ad4135864e04d4063802f10b116ce017807e83ef4dec9d081a2818f07dc43d80c7005e51722c9cbe90a523142063c1f71f86031c0fb455f9f8601b22adc3c909e5139e4ba84d2897331b46388c67097250c225dc68b06f631fc47b80dd0932387225cc5bb18d90f065998c6d16da498c5234387877250cc28b849b070d07de0178cf0825f175462b411f8cca4802084c97710a101c62ad94aa805f013401782ef224e002a017c02f00e217940fb8605135e2aec748806c80e300bc33790c100e102c634c87b10ef21694a4e915117d501c60978fc3025e00bc08f807106063e2c10e86392292245405893c102121264248901a821341d42a188f70c96094c084901a859f0064167411f805e074408f43a785ea386a08fc12f078201c425c84bb043a0134337811f029e08e412293a102d63eb41d343c1825e3f0c0978f5500e212ec10a84b90e2e0f045dc8a2525d239b43bb88291eca187435143c1825e01c425d84b9005e089410e83c1081e3efc94a884309a512e60978fc3025e1fbc9e043a78d220c0c026866f02f6053c4ba94f30bf2045401a83a709f90f064cb89a110524bcc4ce42cf805a0efca8a41d3a6f653cc28f412d859e02240688b85006901c641c802f805e04bc096804d03ee08f4347866f0b1a1cfc181938b038a05eca5981d312ea01c4181804d120a) (ReplayFast.packedGroup 6 0x3c2a050c09b0706183c050802f03ae052c0f382c522b204ac09184df01ae029c7aa85e70d1e08f4452885d01a21ec443287790e360b744d3884d01bd0b76017821504360944736895723ba18ec35383410ad209c45a742c596a60f5c2f3414b81ae029c21782890a2e3db465d821d193d035e12a825301f9034606b837103ed026e1c187d7005e3d5404d81d701a221743d88f55047a1a3c3ae8779005e075c0a584f5016216748f886530c760d0418d84c3171d052e2d280b1876a0ecc9df80b081a3204404d868f240102c61da83b316f1026e1c185e70c1a0ba440880b1048e08e411a82a9055e026c068828706e20b14248864881a3183434e865b0cba1eac10482c481631834898908b03ce06440178b2705d23d5406880b1042a095c154833902c20b1c82c857e8163075c19280b081a31834845830f05ba440c068865f0672052c39f8aa1030a44da39fc73f20b12046017814689eb1824099438387060da447c88110c1e13d4347823d06ba0c3c40c88250436088c1e5482585ca08f4307825705520cbc810938a903308f4347813289eb183c1b385e71d460d9427a481193460e0a330c2e506ce0d743068ea31e663f4c1b280dd298e1eac330830f01a10e0e412868f047a206419ac5bb0c1e0b3c1eb833507060dbc3df438385b208f4347830f1206095c03b88a510210cd6431860f059e027c35383830616063420d865d06692196307813290c7035c1b8814b0df6074a42ed2b126510f5e1bd83d706f2027e35380dd1242027c70e48258bce18342dd889f103300bc342481181b64c9a371c077112d1aa645193a08caf2eac2938b90862f0c9428486990f621edc3bc86b7062e2d7c40891510b96149c10a83af0dc62af218bc7b10ef21ebc1a086a90a4e2e9c5cb858322a212a418b86568d531edc35b87b10ef22e343548b9090232a8c54f86a9a2a220942e54439971a10e45c34687a96a063406e468590320d0425745bb805e139a2d4c089155d0a8e2c68e4b0e8a0a8c42e841d116106060f391c10c0e1a740c084df0cb609f2066c3bf0ad65262050c087005a033406780a12a29153e11382032129148621186070b51110e215814c814302841df44418c0e108c2fd866701a2060c89f443182ce05a48ac436d8c0e3dd48a042a389be060413e40cb809a013e2f080b7009e2f740658a8b0546032e02780b703ca032c05381a305ca16ea065c1e5014e068c043836d1ede0e443f082ea809f02dc22094ff016e1104065869704f6145427f9025058646fc0f281f5017613440958131038226f42218747028a0a5421880d1009e3f92221c1c1204a0b0c1b1854f1c66198c214444181962a2c151c33d15d1089630a890d12aa0a8c3e2417f8d5211e452885c2819705fc1e380b70196070e40892fa819705fc0e180b7204a07b40a280cb10c505fe05b81e502fd084630380db083a08420bfc0b7044a137c0bf8181238e0bda0c0c181025606820bfc0b709be08940bf814d077d089689280b709be08fc220817f0d0e148443281a70342110c73e868521de490c1124865816e08fc4324521838207240d184430a4121967e888b7016e219425188ae90cb110c0cd94d290c745547ba81c929551a1e22694eb028911061b6839108823dd43f0868688830e441b6817f08821a1c2ac911c8edb034413e417f912205fa17bc0d1040905fe89280b702fe068411f91c90d0a0c1c1c8417f82fe1db41c84225844a20043d886990a4e0bda400c779140a149c7368a35042e2a9a3b6c0b7047e4724183c5c1240e26f20bfc3910a2e39f405b823f060e535c0a2951302fe1db40ac825504923a6c78c8f0520f23a923b6c5bf1e1e045a183c0b7047e0e441b6868706d651f420d876d060d1fde1ea8f7708f23f923f0c5592a4d07468ee81d101f91f5e17290028edb066c4658685837e5442183c55908360c1c22845bb8e8e4772282c60b1f4d09f6943916f04fa00d226fc131293112f6aa98d56838702dc2a291bf0fad039e0f680a70346070c30791bf01ce146c8ee82c701bd0f1e249860b27dd0bde33985ba801b061489482b30019074610194c6826f21945f740b7816e0bdc2a840b783a200bc05b822b026e0cf419f852b100104de0e8802f016e04da1e1cf7123ed04de11583c30a56405a05bc13703a2002c05b83c7096b00bc31441d1809a12d40e8833d016e12f4a238f8d14d912f62888aa6896b12d41b184bc896b074419e84af11f212f40e8833d0a0a18ec34281372392161433c86990f961ec42d988bd0f1a151426f91fb0fee12d44f28285153d1a160e8833d026e12f43f084ae8a0b074419e84af097a0f1c09b44bd83a20cf405b84c6878724f42958a5c83a3218c05b81d106c60f0a0e8c0b7026e07cc8e481d10a8a54848fd848d118107463428a68816f12f401793bd176a12f401793bd0016074409b88750f9e02dc28291e50f6214bc68b876d128921b60fa818d11552046303869d0cba165225ec4bd10c60cf440844bd85ee04dc0e888a1005e12f419e863b117e39fc43648bfa64616ce4a8852f154512f617b84bd126e15042d944bd805e23e425e48a18c16449434e81bb06be339c27ac48f27dd074601781d1001604dc9de8527045621d43e785050b2107460e884f5067a23e4408c02f095d13d60e888f910c5074601781d11142)) (q (ReplayFast.packedGroup 6 0x5465c48bab141e085c3b8400580be075c7aa8373000a05440be9555170d05f633b94df02a60ed453b8b89171e085c23a41538d321ec43bc87cb246a18ea0a8c3410c76037c54c85271551037e1a086770d321abc3db931515364e3c4f240d183ae03440a480df293a03144df41498ce62e8a06fc0d129be085c5fa409b81361672068c1d710ba1ebc7b287b70d6e1ec41a080a10cee031431d80d110ee1f2a068d04710010316303813281630ebc3e5859d0ffe18ea052c68f05461d147c481c481433df41a0820d1ec2279a04fc341157227b4a138ace80df00bc037408f8bca2ef2037c4e71eaa017c03781d70162023c04f82150b4a1df43db801710b9023e05881d7064a1a643d887790eba054c2e5859d011e026e329809a813f01bc00b80b103ae3d5402f806f10ba1ec43db87790e9a16742c0823d014209742f2823d04ae079c04f90df01f23c22050c23d0d1e01cc3ca8408813f08f412b80c520ad026e1a082170636130c505406f80de051a02fc02f00bd01be7e193c080bf017c47c809b00be3d54172836900de027c347823d06ba1f4410a83651f96169c14494330a2e13d478282871e321e44a4e86730cee30d42938c04813f026c02f82e506ce0da4a9d8f55014a034404f85a904c202847e780de814339341dc830308d2028479c831b02ce39d204fd53b1c9a0da47aa82150142183c8d78c55044608541b282e500de0d9c1c482891eaa160c33a91f7293a1ec43db87790f0616841d78149029e1a4403c824501ba0c3c37d9543013e1064a6441498cea3d5412f8229065a16dc13583c508d60f946518de30bf20adc33382d3228a1c3c29a87510a71037e1b2814f04ee0522050ce4d014211a43f340d180be02941b2809b06ce54ec06f860f235e03441738149a40e0372068c0df00be02941b2809b05ca01bca9d83671eaa085411180d1078626540f291dd22b20d74143812b0bb2081206fc05f014a026c06f87d7054d037e7aa836901420d9c10a80d10d321ec43bc92cd179d03461b2814f09fe054413b80b9048a05c41e0929e8173053ca5986fb0caa3abca5e83cd0291029604d805f014a183c7aa94330a2e0cba052c2e528663d5428b953b09360ee479c823708d101be11a821b04b1017e037823d01363f2c02f409f92060c8a02fc06f0d1e08f4187809b013e02940f391a700be137c45294ef1f124024875405f814a0ee405c822300ee017a05cc06f013e02948d3868f047a0c3c04d8fd6814b027c037823d0d1e0cd204fc09b1eaa0c5c28b8e9f1ed901be0378fb1013e183404d82e90c8d027e037809f234e079c0c5809b05123d540eb80a50c1e029c8ac84df034604ac3f7885d0f621edc3bc87830d6e02e410a813f026a0344218929911020efc45683a101be17ec0be889281a3079c26f91a71e72220445680d101bd029603781d71eaa02c43f7885d0f621de42e580a50a5a155204fc5bb0c1e0b3c04f40d3a6f2221204fc5bb064a3d540eb809f10ba1ec43db87790eba1e0c35b80b9026a034c7be9315095214bc261831b12a104d62cc83b517c215543cc931481a71f2c2ce8f630b02081406940b9826a0ed405c413597c24c549668f790871027e03785bb01361a2c1bd8135027e31fc04f413580de16ec34581d7064a026c10a8383026a09fc1d781cc84ff183c13f845702c209145768f94826b0dec09a43838b76075c307809b1eaa0cbe6b7869c80df1a14037832f05d22c9c40891dd058e07de17480fd043606440fb8371116a123c018895683ef133c05381f6865f1a1404d82891eaa0cbc21780a7286e3db46b78cbf0862087465143338cbe3db2197c06f065e133c506432f80de1a14a1b814f0d22026c7aa832f01421a643d8877902a60854173813f0bd21d048f6805928b50cbea1b849b0772053c2628f5506521a7c1bc80b11e723a3479b832f06663cec8b1855d00f2239a199c1b508be497c0a1432f890e12044978302864752cc371825c827f08e4402406f864a026c7aa85090d0a04fc174831701fa0854037949d0c760d044af930080df0ba403743178a12026c7aa8517077202c479c41538b4a454405285b50a5a4d5209fc6851eaa0c5c0a340a596fe2a3a04dc09b014a04fc306832302a6227c1de43238a2a079c8988faf049a52ca0a9c60d048e44c4a59413f814a23e42f380a5013604de11e86910a2a053ca728f6b09ee054c2a58a63027d029604d8137014a0d9c1b28ea31e66037490382a99e66515430682e5077a33bc11182470cc1029609b809b0bce0d7411e836905ca1a440a794b3061e550c18682a90c1e46bc191937301fa02941e543238bce240c1e88df68553179c0a78f6b296a179c17283b9200608f4a59830d0cbe053caa18691061e0d9401783bd0446094c481929f066612e41e881ef023653a206bc27701ae13e209bc137055220441748247005e03f434242a98136204409b85e5005e2c9c26782e90c1e0c8c15782a9014a0cba191d4b3061a197c348830f29ca088c191863f12ad0cbea598897250e0cba191c691005e091c129830f253e1aa425c41378136053c408860f0bce08f4898938a81af0f4c06e40a18ce619d409b409b8706026c30780a701ae02841728369204a07949b982cf0a2e456426f821b20a60b7619180348143026c1c1802f03ae052c05082c585d2) (q (ReplayFast.packedGroup 6 0x2a9460784870bbe50545198153066652ca0a9d4330a2e183c03f814b028f3a7c34e4139800a117206bcf3901a70f245258f44818f031c45c8a2881833b9477383eb15f102fe002945c80bf1be4378834680532f641e48bec80332b7c31d8ad128d6051a002c0d300be001400c802b005e089c05f91bf077a0d740148f55018204e48e284470c462024536855f1f9a085c165875a81830064015802f044e46fc1de91c103e60d7406780c100523d5409c91c523aa111c0cf847b1f9a0b2c48f863d0f421ecc8f284850d31034e002805f005e02fc00c802b044e033c060808b010a00b48e383bd077e11443ed84a2817f017c002802f1eaa02fc3ef85110fbe1ff400c802b044e021404491a7077a47048e282a51caa14540698677076a054a05fc005005e02fc29387de817f22244184059847a4e2a002c005009a0162050cf6b01ad01660028059017e07cc05084ff0af21d642a383650d4e21041de88032191028600280bf06d2017c02c83891eaa0ca4050867323ca1ec43db878d0d6e05f41a18bd10e4a07843a985b30b2218ec57287ca82fb3d548f287b10ef219cc7d8817d0be607840c9852f076a1abc49a87ff0b39064e8f287b70f06289c51893230f7228bc56c8a2c82fb3d548f287b10e5e1de41ae8673042e127491a949d0b3e4544260858102fa08144728701134905f61ae8829132e1a3c11e8367061e06246558149937a3f32050c0bf00be001402c84c7014224ec2978a348143085c7d8835d1eaa26743df80a1180a19dca4e814905c630a20a4cfb11eaa0522050c52f014226da0a4cc05185a19dc1e1949d18462b6461440bf800a02fc27f94330d22053c1b28d6704ee154c2ab80dc817f016400281491eaa0e2402f835d23ca1ec4397871b0e0e1de425793c110b605f4107852f1452085c24e80bf0b3e064ca0b8581138244420bed3c123ca1ec43bc86730a4e14ac4968217293a167c3ff94168293016400283690535051e30e938081430ed40504059800a017c02c813586ba037e1b380b19f9a0b7c0fa80dd0d2e14540f291250852150c32e86630cce12c47f287f7091a11bc4b0827b0c063dcc7d282031362097202cc00503ca02c427f9433029e01bc1b2835702de09dc03b812b00b200d2058c00500be02c4068c36500de079489280d1025604c401a822700b20bc40a340d180de053c0f284d3034e05bc13d92cb01bd02c60688f55000a0794892805f016247943d78f650f621d743398135147e28a451b8771076a12a4261831b13d104d62939047144d02c600280d11eaa47943d887790ce60794892836903160e241948517026a05241a180b10e4e1bac0be85270166165a0becf5523ca1ebc7b2834515462a7c991868f047a027a0a4cf5523ca1ebc7b287b10e0e1de433981e5042e127491a949d0b3e048c2608581034e023414b826322de2ffc8238c0a826b3d548f287af1eca1ec43bc8a8b042e48d41da838f1072411c5e440d1800a017c06840df86ca079489285c1240e0c1c0a440d183ca44941b480d117c6137c09a821701be01bc1b285c1240e0c1c113814981ba051e03c8729051a095a09aca430a4e28d206fc36903ca44947aa8be301be149c602867708ea4fb43ff8c2881bf317c61a8f911821028633b81cc81371a3c11e85e51fad001601780051f621a1400280a100be026c037814f0a2a04dc33681e7152e3e341368faf0bce504c03b854d044e037411c94e520ae096204dc005014250dc037814f01be026c09a8bae8137017c7aa91e50f621de4397875d013608f4a7294b30fe60bec3e0834f0a6a40e206fc06f029e017c7aa80df026b0de4903821f00ee1a0a06fc34101a247943d78f650f621cbc33981c30be23f142c885350c7644f4357817706a22792068d493158102860028fb1028d01be1868530800b00bc037805f1eaa075c00280d1064a1a643d887790eba026c3f780de8137026c0be8a7e813702841da809a81bf075c1a083250d321edc35b87830f621de406f83b523e6172c31d859109f9037e192855515322f842e5947911760ebc09a8e290c750346002806f012208f4068814903fe29dc35780df0c7507fe02f8f5503ae21743d8875d0ef2026c1da81491eaa075c347805f1416085ca4e80c5171d026e04d85a481a308f40a880d0838b110c29040d19eaa017c34781d710ba1edc35b80d106821ec43bc91f3013d05462f2900481bf1a3c06240d186824c545f089e528ca185404fc0c50c7500160eb806f00be3d5400283250d321ec43bc809f0c16034434f815101be1f540bec6ef14ed05467aa805f03ae0c9434c87b101a2145c1a0877916be054443b85ca82a31a2c5af8527153227941b985ef0792214c53583db1fba18ec1328f1081a3075c19286990f6203445fa80df8ef202841da923529bd03460eb83250d321ebc7b287b106821de45af85cb076a2a6454d8527208e2f8204fc1d7064a1a643d88779013e2fd40a8852701431554a3d8a0a813f179c0eb83250d321edc35b85170682027c05083c901be3d1431d928707b1001628b81d71eaa1a3c11e80050bca03d47828bbd1eaa075c42e87b10ef2145c02f83290d0a4bec7ee8f1903fe41ac37a86b101a20d040a494df0fe6054c24e826509822e3a068c63b0be2099473691f100920862002c23d000a3d5402f868f01a1) (ReplayFast.packedGroup 6 0x4a45248a09025b160c17f86408253085c91a87770efe1cb43b084c30632162c320902b18ee16045b78bed0fba45ba08fcc2f184228cc5b085d50cf6085c17f947920561ddc2538f650e5a1a9441e904c817f00bc09b823d02a2518c2f284ad023e04a4349852d17ee24445f880bf16a904a625685e5023e0ed425685e5023e14bc296812916aa25e43d2894f031a082447b4129823e04a4802869282530bfc254812914a6293433e858a82530bfc10b90050a5a2fdc09c8bf0823f28cc5b084ed184e428c21a900517a9005604a87ef002903d61d88bd50906505200ac095005e001400a8a8515b62a944f98adf0bbe027c56886170cf6029204fc02f0bbe2a143478137047a2acc33e80a50a5a185404f8a94802b001404a802f065203d4105811f02523ec42b1812d002a2dbc1068b66802b1d2400a8ba1147630fc097c6170149005625482ff076a140c320852d0b0e16242c18015149104a610581ff190631e45278b750b0619ec17f86b5096e190208fcc2f184230ac69b8a3281eb001404a868f026e08f408f80f517422d9c51d85df042e4d3434980c5188503d60028095026e047c347823d01ea04b40948f0d16a228241da82cd042e4a5c296861516aa2b645b9412985fe001404a84a9025a19f42b18329076a177c281858b0c8214b42c38589002a293456c8a22824b085c17f949a802b19f42548217246a1ddc3bf87811eca1cb43b0873b0e1a4adc2618129024a005416686a5071a0a6429d81ce802b0d1c44a8014825b2f1c5298b77076a177c2968217269a50545fb8c8108f60534290411f8d1e08f407a802f190631145278b750cfa0bfc296949b17e62b6463e40f5972630ac5198b610bbe085c166934d184e04cc30383b117aa120c97b40a58f3a519204ac005014a0254a2a807e81370bcc04d40a5800a0254052836500de0d74017945d00fe0794069830701a2456430791dd025604b414340d383ca137a052c095014a00143eb807e814b0014194809507120d1c39386eb014a034c1c4852f0a4e02cc28b94330bce082c03f81e51da9035e10b811e81a7145ca1985e7041630ac6018c2101a6083a052c095014a00141948389068e1c9c375802f0d1e08f418785172866035c1c4852f00fe149c0f284df157e290405983b5042e3ab467f8ec10c960e7c99c40d798562a946078a33090e177c10b807f03ca137c1b488a5185e13241028c26814b00141c34095812a029406b84cf012a02940028187012a029406b80f5005e001429391ef157e04bc62b8a4118c214d41da867b0d7248d206bc14f01ad03d6052809501ea0de4344837b11ee037403c84cf0bca25fa07ac005012a02940a780f5030f061c174806f28ba01fc0fb91dd04e209cca63418785d208f42f288dd0446096207acc2f005e2a943488a33042e035c61085d50cf645443bb8f6523da14d435240d7847a1794aa18e86814b02941da8095014a0ebc00283b101ae300c30581cd05d2026a06bc005005e2a9460194330a2e28cc10b80d70d160de407a8c2107921aac1bd9161091e061c77540d7800a00bc5528a33042e303c617807f03862d8417f90470f8a1de43979479069a308404784ec814b025400280a505d2086404d943328ba01fc293814b025e035a10ccc0305d2183404d81cd984217541e494330a2e517403f8153814e052c0c98f4481371a3c11e85e512fe0c3c03b809a814b02540178005014a054c07a8527157e04bc62b8c331482160c2548681246a1ddcaa0837316d5054ea19802f000a054c0478527157e04bc62b8c33039a2902047c68f047a023a0a9c07f0a4e08fc55f8c331482318462c8b6b017f085c0a940a5812a50cc28b802f000a300c5198aa5042e02fc30580a50d1603d461085d5079251e43bf874f0d56101c8b0847b0ed63baa052c005017e303c6018c2f00fe411c3e28779230651e461380a5184108366e987b8813b1eec108809d1f4102561068095000a07fc10c83b5000a303c6108487043e133c617421f9c8a14d48f7421983fe082c2f383af076a083ea198517181e300c61083c9090e242c7a28f7b1e99083611e8095017e0014106814f296653947b595430cbe3db40ff868f005e49dc1da8b93154a28cc5b085df042e4d348b78c26841b02541d780bf000a07fc1da9433047a1a3c0178b93154a0834519807f0d1e08f418790eb0296107c0bec90302f9083660784870bbe3d8410b879f0ef239b40628c2683ff0ed461541e1814e16b423d826683af12a411641cd89521a042e5821720561dfc18c819f8ec2130a0c9cf890e2a11520becfd904b9054e17f81398cfa526a07fd02d1ec5025605f802f000a04e404a85e7041603fc2938c571ec61ddc7b280d718ae133c8f784db18c1035e62b85172866035c61940ff800a2a946078c21090e3d8c2be80ff0eee30bc309872d184e0dcc5b0904d08fe428a04ac139017e00140a98527164a025411e814f2a865394a59806f175a00bc55f833316d629047d2821722de4d3462c4095a86630cc28b8bad005e2afc347823d061e169c217852f00fe05f4520860f014e052c79c80950e2a01dc7e4417d895223ac4778217059a48d4a0a92970eee1dfc3c0847d09123d943b0870d09860a647ac81230252023404b82bb228e1b145b587510d960a4c315853b2089054e11e802f1726))))) (q (q (q (ReplayFast.packedGroup 6 0x1429385dd179a232460c809b1eaa30545dc8bfb0a6e0e0207fc0050bb903d630b8c6e81af22b422940bf82ee413205cca410a4e28ca058c2ab055e080c22d40a198c2149c617409d8c0e032420e848d15e5026e1ae814d012a0efc7d0809d0422125c8819125111e1f4a04ac14d0c0e108c05187870f76114c3338505019a3e1489640298c0e081489f81830745005611e8af7271500363ec8abe800b00540068005010a021c462852f234a1fea00ac00d000a474a006c095000a0ca40068389068e1c9400a809b239600a204dc02f0a2a1a5c3af4029800a0254006832907120d1c392801503e60d7447c8369000a0ca41c483470e4e1bac3918ffb0e4a1d4c01780290416179c1c48563065214bc29680b30136028411c83670d4e15ec8b08ec90f463b3423b89bd204a3aec76c8e2313b9028675a906b1d7206cc1ec8e1f1db231ec63c861b0461026e1d881288053082c6178c211856185c0144015813e026c00a409f86ce1a3c0a7851506ca0282047c1f306ba08f41b3868f061e027c0c4808f0291027e0f9902509be0b7c4de88a50d4e1b447f2408f8a864ecc5c1406191f202c200ac36706ba23e41b4802f002a0184058852f12f224e44a989e1136a0bfc10b867d29362b64369406186ba0d9c00a88f9005e30ac5528a3316c2177c03089a9011e2b64613408f842e2162030c42f0ac6062c299401591f202c4678400d802a0dcc006402998422a9451980d7180500360028095002a027c006860d06160dc400c8cf103220614030835b0a860e9c44540198c1a227a006c0951f6202540068015013e001400c852f0a5a023c01481e7014e3c2204fc00d002a02540178005013e02e40a785150cda4f4480d40b981ea14bc05c80ff12a6274c2ea80be81ff060497d40bf817e4bec369893913c226d44e9861d042e1d242ad40b98a5a2fb467886930792140c05c829481eb30bc6108aa51466300c3a485d5042e0f2427984fb017202fe24992870a4102e630283b9076233c434e842b07b2351a04fc00d002a02547d88005003214b42978029011e079c97d84df02421db2047c20b13a627744f0820d136900a610581248033082c6178c2118560834601400d802a025411e93f706de003400c860d05d2179482c864c80330054185800d06de1a3c11e830f06e2025409b80050032084c29780290c1e2194353808f13ba1b4c4f089ef136a19f4112408f83ce137c4ab402999e206142f691370756213200ccc2f1856177c601867d0032183c05f401997aa33c4241818512aa44dc613400d802a0dbc11e93f7012a0014006808f02a2416467881e72a5a0a52006c005005e02543478137047a005400c93f702760dbc1878371061614bc006809f005227bc0f392fb09be163413e402982760034353852f076a02e4014409f805e2b6c4f9809f15bd02e625384a90b2a312c4da4029827600342978563005203d449c8217136a14bc4f080b90a0619f43b493910a6a140436940f583ce4bec26f84408173320c4ee850313ee1da2014c13b09fe057c0ad811f244e1ce43cf89e1127227744c589b50ff21fd4a9794651ec21da4078861b0c3214ec7fc400d8a5a1a4c5fb8cf10952140c0f382950ed214d40064019972630bc6158aa51466300c33e85df042e4e4461381330c0e03d200ac095002a02e430682e900321a2c1bd83791c36235200cc0150172025400c800501fe0ba4306852d1f621a741da812d0b9e19144a783b90052351a096c60d005e227c094c52d0d262fb454a8b5509524a7409640ff805e30bc6108aa516c20bfc2ea85830cf603fc1d783b10f36103c9838891184d03fe2ce86410eee129c7b2872d0e6e1a9205cc0950fde005400c80b9000a0254105802f1f6214b41da80ff0252049207fcc45189230fc07f930882530ed4254929d0a0604a409f811f02721e145b787b916ed04fe56f820d15a104e617f858b0c8216042c1820518ed04a656d8b75025a31e2092cbed0d262fcc1068bf68173025410585e7000a30bc6108c2b0cf6185c106930911a63e7460187c7042a11ec28a877b027e0b9c52a84670171006600a80190c1a0ba45664019812a1fbc347823d061e025409b8015000a006409285cf0bbe14b42978bf313ba183c0f380a709be064c7e44125800a025400a8019047a04dc347802f024a2b6c56f8ab30cfa14b454a860f044a219431d4125800a025400a8019076a08f409b868f024a14bc0948c4518921a4c62189b50c1e0782094c52d0a5e0ed42548503023e1f14094867d027206345ba890d16e5063630782ff0b1619043698581014e064c2e6413997e22d5417f858a8253140c25483b5190627845fb8c8103ce45649788123033e1dfa092c015012a04dc3478609047a04ca08fc7790eba169418d84c2803308f409b868f185e30ac00c83b10c1e30bc09b8c030cfa177c11e868f017f08944328c268033300c33e85df09ea309c97c890c802b025400a80190d160dec1bc8c7f0976037407d887d2a41006600a8095005e001405f811f154a27cc56883b50baa0064297852d12a604e454a411f800a025400a80bf023e3ec40928128830f079c9f541258baa30fc5b78a49253a14b4297812517da274c63b813989260712094c12916ce312451d8c3f05fe1d2410b8583205612dc35a4129876a12a494e85030a5a) (ReplayFast.packedGroup 6 0x4e42ae85490f16045c8aa8a750dc20ee2003c1c9238e26f422c82f105e60b7c0f28087025a062c172838902d602cc0d6800707ba000c01e8039007e04f4195800f0046100c02f814b04863bfa02fc25104963b72012ca751ab5008e7308d5523b63cb2007c3eb07e2003c12182511e05003e1f5814d04963b7a003c38903ca04b417982df05e2021c00291c7039226f422c816b016606b4098812b25a605cc17280071c0a37cc6fd8c9d0106003c6e380231b9e092c4738881103e081c45281410a2e05fc2b1915523b6068c1ac8d890692376a011c1ad03f60af42d887b52002038c09f8dac801f37cc7028005048609446e78e030b8e16bc19582bd167208c42f1805e800f0e240f2812d05e60b7c1788087238e07244de845902d602cc0d692d3031603c47f086eb0dce1b6c37b800700460fa400780250486092c6e4400f8656050c7f583c9001e08ba012cdc104a23752011cdf91be2371487e82bd04863732003c3890316079409682f305be0bc40438005238e07244de845902d602cc0d68fe10dce03c496982e5004637e46f890fd057a0aec6e68dd704963d747d188e7000e0ee2011c3890316079409682f305be0bc404391c7039226f422c816b016606b47f086eb0db61b9c078813125a60b941f4802301d200948d440e98006010c7f58d8b065603a2011c2f307d205441ef82e505e202b40a780830d961a7422687ed1bde092c15e802282a329d4651414f99363e646f340e984963602012c18b1fc21b9c078819b004a361c6c58d8d049643f415e8d80804b3f8437486c701e2025c87b842f08660094147909922ba3762059c18b01d2369c6ce8d9f1b36020c07883e91b4a09441258d931b2a07ec15e92190b621ed437a86f91b1e1b1c376819b016635ec24091e681d3062c074815107d6053c01e882f20b6235c35e81ab09021b1c73b8097033638ba0a8ce991d1e0fc474b825104963a0c742882f03f61bcc90c414f87d6100c74082511d25053682d83f1007a3bba0a5cfe10dd61afc201882f1dd9021e0e48867237e021a0a4d1c7137904fe0cd8d88825311e4094413989ca04be85f80ba825b022c23b8129839226f2092c9fb090e04565a1804f1661021e04380cf10e2128207fcd0124c5037e00281548147114c22780a3077d034600280c58196002a058c0050015027e002887281372ca42938b0e811f1a7432f835a80df085c0178a6680c315c42dc40299fda0384a3a86f48043458435540158f2e1732002c02f002a00840028837111a0d044804021802a00a48df8005004100a600a800511be149c45940218fd214bc4594015805e005200ccfb70ad1005600c8fb1000a2f6c00c8125002a001407f8021014e183c03782e503ca034c8ac80b1022a00a200cc08f000a026c0628061002a006404780050136008609c80208137023c030801501360aa4a9d409b80c200541b291170376123c889408f824a018400a8005011e2fa42968c18811f0014162842080c3005404d88f900c20014047812f0a5a262204dc061000a2f6a047c1291831018604787ef00c2005404781e722b204ac30780a70326137c47c809b0d1e08f41e74061802a023c47c800500c204fa04dc0051a66215c04f86170416179c00a860f1aee1a72047c005002a03fc04d860f014e064c010808f0a0e052c28b80d10d1e08f42e4830f0b1e05f2068c005011e0084283860f0416054c1e4809f9ece319a04dc0a70c1e0da40f280d326e6456410d812b05b9023e5558c38804352c4628401581363ec40108015000a031404d87ef002a0084002809f013605447b384931556142c7aa885d0f5e1d8c04786e503ae04a204fc021002a00147dd808f013e03164c4852d0251027e04d801500421fbc0028aab0a163d547c3809f1ece1a3c11e80c506160dc41b7859118950316555850b025a031406893230c7503461a08b4d01a22eca04fc50b26ad023e0028015004201867cb852f0251008604d80211faa027c3af4021813607cc892800501360d7401089a106ce0182010c09b011e026c1ae80df002a00143e1800506d20d747aa8bb90e2e1a643db87830f621e340a480210a5e25c44e689c5050a16444e340219772306c2c88020829328ac2978930826b45848ec83d9074a1472052d1d9102a292c227401581363ec409a809b027e001460c80a5002904be2968be8814b079c60c852d17d2124c30593eb0a8e150c048c8f70c9100560028c39148e31c409780150a5a02445f44015800a2edc1668503095231d433e852d17d2052425280a50d46173c1f487c7002a1d9c26e41498c2a2b64636412f800a31c4633820b0d021fbc0028bb7025e31d209ac09b026a04fe0028420826f14b45f6402197f6304c0108c14825b3ef4508409b81360494002812d2961026e002809b28aa177204dc12d01360014627412d824a04b409b945501fd04e62938128826f026c0028faa824b049409b411f891e114a068d1e50f621e34397813e8137047c002813929620344002811f027252c41b48139023e001461886770a16446c3d8878d0e5e2adc51e8f5518a60d745b485dd17b6026c626813f8702185429a83528273047c09bc00518a1047e08f8125025b149c0028129a95a2e2a092c527000a306208fc369023d04862c68529040a2a3208fc11f01a3001406885dc823f)) (q (ReplayFast.packedGroup 6 0xd64a6340958ae6511203fc44b02162342038d24d1ce5009e148821c8023333434e400d8136004419d800c8023004404d8329004e002ca44400d81360ca40138011001600bc006401180fe009c038860700220a2407188532272026c04a82ef0676195a04ac07f00e2181c008828901c644e456c84230886026c04a833b0be204b45af882b0ba2028c399847b130d025601380710c0e44e404d8095067a5222050c4230c0e44642ff853504c63ee482a8f5e8137026c002802715cd026e002802f064e0d0404d4095804e2fd2038c02f1516009c61d897c809f09940274027804e0014065812f1321009e013804d0019009e01394a8809f18541a682330e6a193c3e6890c804f01fc008828928ba038c2328027125202840278070804f028403f80110512009ca2e80e3062a108c07480950a9e02e43f282f68173004410b80b91a261a7205cd45d021e0812050c07f004e0044144945d01c61194282912f0b9e01c4102892880e30bfc10b8e6d04ca1ddc396834c804f009c008807f0512517407186070c161194494804f8b0a099417f8217214608cc39887330e3a1dd4385856923060a4c26086311855009e0088217051201fca2e80e30c0e11944948e6d04ca1ddc39690a2803300140274011800a031c05c887b018e02e430780f100fe00447b691bb0cba1f84038836305d60742008c0f10022232406580a0802302e407881370196026c33f8929004e119400c85cf002205dc81f87350f9a2434a9d845c804f01fc0c28010803301fc06380b9003203c4065809b207e05dc00840198b0a1cc439987750f1218bc73640118136283403f80c70172029c0788ad703d206940ec81230272004406d82db2106477413780fd083e098c1388215004e119400680191ebd004608d8869002104de09b89908273031c99880b8826f52a4097c02f088904b655b8527153902e607880b9000a032c7d941258fc22302063c0f1018e1f5c03f40f1800a03c44be812528b903c60788527024f001401793bc81e303c43078005227208aa092c33f15d103c6a6f80b9005e0d0428740e9830612cc89f40e386da08fa061c585262e1944119407f8bba001405b807e817f4c3c56d40b3800a40ba043c087000a00bc4394087817e319c0598b6f010e030c304889a818731e40598b6f06c631ec0028b3b0cfe0e2463b8695041624343e486b7262e4e440fe89548167308404380b30c12030c89c8ad08187021c0598609121e1eb40618c7b211617bc31340c38f5a02cc0028b3b0cfe038c39a80c3207e048c0bb904e81c71f34352852d0a6a44645f640c38166001459d8301010e1c8439a831d01e23d7a059cc67000a31dc2c28c210166103c05f802f15a2038c63d80e9024a232c061412598f21614aa0877725e103a625488cb187d038e63c8c77000a2cec18080870cfe24343e2852f0a4e14b43d489d318ae2fb425380e70a3902fe61080bf010d02ce6108087016631e405fc2ed0a5e0e440f289d28167308463385610c5a31dc0598c770e621e3c50b8625005e151456880bf0c7102ce3ba92f0810f021c4e9852f1841021e074812514920c540938c6715ba04b438f87190e161cb404380b30c0e53dc7d3808d13824aca043ca4918ee021c0718b6e825b001459d82fd03da243c18e8123072250bc094c2df000e1a9c3724127826e3082092cc570a4e308207fc67f01fd03c6131821505ca423a074c04d15a1038e17f8265069902ce43d87eb15a2319c56e812306da2dbc2b4871f0efa30841da85a5078e07e2043d2fb18cd017e00293bc806f259c0938b0e805300144784025800a1f3c55994571639008ea528096801f001441f400785e6079400291c70252003c12a824b000e16fc8488175026210942f3400785e207940e482f305be021c00291c70252003c12a824b04a2001c09c80231d8a3b2c6db8eb11d5239e407682bd0656435a011c00f04aa079417281c9000a04e417982df05e2021c8e3812914ea001c395824b04a2062c01183eb1cf63b4c7558eb306560ee401e85b1085e00a48ed8e428047003c12a81e505ca0724002813902d6471c4de845905e60b7c1788087025229d4003872b025a092c128818b1b7e36e46d78db11b220ee41cc81fb24320af42d8842f0dea400434e856b0ea61b1c6d4844d0066104c6bf915d0bd610548f3400f801e0bcc16f82f103ca021c00391c702523b1c059802307e20fa46dd40239d8a100c6db400f85e60b7c17881e5010e001c8e381291d923b4418483e71b7a02cc76a400785be0bcc17881e5010e001c12a800f01c6220c1dc800705e6003c4cf820b000e095417982df05e20794043800f01c61a5c1728077133e008c02f80251ad2001434e80370a321f8445b402585e6003c0118697004a0f9c0744025804a00143708559116d03a617982df05e2079404382550492003c078824f01d2220c34b82e5005e35bc002869d024a113419581a702b23a6a078ceff1e060f9c78240e99de23bbc1f38eec81c7001c059c2df05e60bc40f2808700ee095400791c705ca04b44cf802300be0bc416f85190bea1d0428b405f83ca3fd402f81670341017e0f2816f110604ac440820723c60e7c34b81a30416113484584f9028d008e0e48148800f001c007d1c70251001e0e482f305be0bc40f28087000a471c4de8007025e) (q (ReplayFast.packedGroup 6 0x2d40028ce7002b00ac32d8005002a0b842f282f5272e073c0f880dc81eb19bc50a4015802a19c406785150a8215da068c65b0cb2041ca4782f8819f19bc059401585b200ac337805f019e094412581d101a2149c030876f0a2a00542bb40d18cde017c015865b0cb21b4429389210ede0182067c66f00be031c08582d90d36033c1da85df0a4e354403083b90ede15241678920819f19bc063866f00be042c34d83b50bbe149c6a8806107721dbc28a82cf0295022634d8107002a033c167849e802b196c32c8014810306f4a05402b8056179c04040858c4a35da040c8e1011219bc0408087005646ac05a811b010a031a05ac00d0a2a41ca044c02b0415021630b8d76810319bc0408005027a2d12040c02b0cde02242eb865b010a1a6c2fe80b51aee020469285b11226356a05ac65b0d3617ec04240898ba635dc01580e70cde001400c80cb0c2e046a042c02b0aa235dc3378085011204f4631408981ce022405a8c64811319bc09e408581ce19bc042861d0c260064639408581ce034407a8c6a8057196c33782e903ee00ac04480850fca203c3f18d131a6a32fc073828f101a205c405861d1aed00ae0fb81f100560b8447b946903c249ea015c1f103ee00ac32c865d05c223dc0f0946920e107de12a802a83e31dbc00641e18f2e4eb2015c2f30055073e32d880f0016073a0ecc3f71aa1075e2018d4a839f0ba433787e50fc638fc689402b8056197c17a81cf0d1241fc1bb917283ab016c80441cf805605f40e78a128367347c6b585b11aa905466488c990b623292015c41705e6092c00282c10cb2197c34d8241005606cc0a8837e83a31a6c15682a4839f06f4a2141cd8516089a0e2c3111e9d070e4488b3e823b4ce408e41399f6a04e2003c0072005060e0da8182836f0ae415d8eb68367191c80986aa836306c40178aac8363021c002833d162d06660cc90ca8357196c4d8407b80f6427a0cfc07b19a9065e03d8e16832301ec837418d80f649d20c4c07b0915060e03d900a830301ec36a417f80f61e9a0bec515001905ee2748f8882ef042c1da805e82eb00bc2f2815385e6027a0a8c2c11eba1a8207bcc75002e314203dc00502a203dc03d8341005e20720a8c07b067e03de07b800500f6032c42f807b005e0cf441a40f781ee00bc41040f780f6001419e884e81cf005c006407b82a201ec017884680f701ec19d8898810710fc4684081800a3d7203ec0f7123501ee461807b0a5e1fe203dc07b001a01f448c90430cba230c29688a701ce44b203ec04d108e01ec0068083010223fc88587930e6a4adc43c836306c20d741af892310d619fc899891d249a1834176865f113a192203dc813001a07b403d807d010223fc0178005108e21ac959821705fa1c24382871d0e5a0c7495b812310f241b47e681f50a2a001c05d88ab1fca123413d4151800a21aa0a7ccc9198618cc667414d8c164122085c02902162b2207ed23d21d603f42378643163d03060608af907ee109a08ec3b9077e015c08e40ab81524044055414b8d4e15da0a4c43b0bf5051e0f289ba82871a5c006414181a22ee209fc2e5148904f604380050196027a09cc9fd0196280a09bc033250e5092097c6770d5d046e002862882270014a0e410b800a4e1204ac1050129042600284b481c7038c56d40d5a0fa0cda064c00527f901c6002880680d7018455f800501962ada030c0050455005e00b80d500c2044c91381a70a8a032490086632076070486e851d0cb25484084843f1066422c03580710215044e030854501924804331903b0382044c86e8189006201ae2a286630a3a1964a90810900d610f484589071c29044e2a280d500c21fbc9008663207607047c681bf0a3a54841ba88d9020205aa084c54508de211206ac5450192044c42580d502120184035952102ce1fbc90086632076457c0e081d522760dd4338861e82270184a90806b0226480433186590879044e0848061240254842a286630a3a00bc548939c82130184035952102ce151490086630cb2135428e820908de10f48458109085a042e01780c90a8a386486e82c30592127c085863f0146096a084d52108de03242a2884b1c32127a074cca300db356c1f28d5080c303a40308197023501862a280e902260424355806d0cc60182084c5452402198c28e903b021215dc1ba81b682130594074c00501d206ec01780c9104e151490086630a3a40ec3b9837d01b61dcc37e81e7021103a60f881bb01d2036c1ba8f8d2402198c81d81bf0a8a14748ec865903ce214409781690aee3a24360412f825e15d40b8412f8bce41f447340e99f1a151490086630a3a476471d80dd0d0e236480681690bce14f2064c1f301920da4a908017123e0dac24c81070202187a064c54506d20d8c06d80c901b207cca90846f01d25492096c551010d046e2a2863881e310bc1de409382f6024ca3f4037806e299a048c0051151023e04881b1011e046c30580f108a652dc98d8af2811f024430591390ee6146c0474091825a108c305812f264a106c044811b0d3a197c9ff81c904f2123c048412f8a361a743378772825b182c34e865d06b2148a08dc2e9021f182c32480f18926003203fc1a3056603ec03f40e99c66198c2fa40e3958e006600c80c7800a1ab2061c615215102e613280c2814700cc00f82268137) (ReplayFast.packedGroup 6 0x1b60c58a908097035c020c0730012006c1dc842f0082208c224821d197d01061dc842f0012100c1f88d550892087465a401b80e601a40364009802a196c32c866f05120024051824f2672094412185c507b201ba004c289002a010400d804b00e23ddc7c4928f102a007c2d3807b190a323c64b8c9b11a210bc044824b1922329409b921b1926002437a4089802a197465183f9193e145c2b7851c80f700540388f77003e20549478107010601ec04980890a2e15bc2ba80ad07fa32fc6b980a91a0502b600a80930112145c2ba856f020e32cc67c8d4f015302a4a6081af031603441c4905a812710141fd8d50811335341fe8d6e80f7005440a85a71eee007c23881070d36092c321918d160204dc0c980a90316158c0838bf9011219c416f81ed137a434c0e0807a8113041c46b838921bd020e01f803d1a1101ee67b8cf5036e33448008ce880e3012c06b8053203201be074806980ce49ac64c406787c60fc464b4053997e32d41f88c848097196c32c82550492014c2e48067009632fc105866f05e62ad404f404b8096020a033c6590cb6172434d8067156a17ec0964067802a1a6c6898cbf1a4a356c6b1901900ce07ec1cc8d5107c2012403d40538492095400a865b0cb201a200dc0410512005434d804300de006c12a82491ce6022468f8d690cb619643378d550b9216bc0a9820a803701bc02080430512014c64e8d5507e20fbc6b48d650496006a037c04100860a24038805314f60a24020804300e2014c2e7824b0126006e00a851709fe0a24020804300a603e43378005015a500c054927f00360304057930b0af6042c0af80b7017a01ba057c571290902b614480410086014c00a865b0cb219bc3728535000e017c08580250b9a12a41da87650279024e07c80150cde045c83e927f000a06e40a3819d0afe16fc2b2806080a703e400a869b1f1229f422780ad015e007c02983d9214e0f5406d80150dca145c141883b0bca0be2038c0150d362534739807101133e2453e844e80e3092412a865b0cb219bc2e480711ab6082c179809f0baa042a038c255002a1a6c33783e907ce35bc28b81670dca004400380450792027a021c0150d3632e40218cb30772064c2298cb5073a0fac1df80511909010e1fa83f7197e0954642404180e2023414480150d36010c0208089016a064c1dc8093019a075c64b40cd87fa0fd464e4093802a1a6c046828900e2010c0208089016a064c1dc8f890b9e196c32c8249012617142ed4093851219bc6a58d4907fe10cc6a6827b02ce0ef44cd8093198902d634d8d5507ea100c6a380d3193102262e780150cb6196405a80cd1a8e0ff41fc8c991aae092428b85c9041629842ed40418086023402080b50112356a05ac2bf17f2005434d81931eee3e243cb8815006648e43a2828081130afc00a869b0496190c2f380892472064c53a40698b8a2052020c043011a005434d80411ad2356c0c983b91aa20fdc1d883f319460ef413d8d6e8083010c04680150d3619bc12a804108ae01a464e8c9707e610dc1d88c9f01220ef404ec517000e1b92034c0150cb61a6c32e92571f1217eca128033214e1472020c2bf011a2fe400a869b077210bc0c9845319323554685839d01c21004002905d0ad60efc6ab86bd198e007428b86c700820a04a7c8cfb013a21fa021c3c5008601cc07083f107ca0fac03488231a1a092c82e86bb1ff602d2034c0d7019a3542021c069078a023400a869b019e03540e7804301ae328c06682491aa234941f0839503f601ee6b7851702ce15bc2ba8161002235cc6818ce5035e043426b807a81af190c53a40d5878a1a6c06a8255193a0f7c64b83b908a60e742b58c87008a0f240ba8a7481ab1a6c6b48ca307be034c6a840cf811a1a6c1f183e9019e352c64e80d3877241f4440805101ad033e1f683e30b9e0f1404680150cb6196433780cd192e34246a682490a2e059c2ba85c91a3633140d38cf90b5e065449940cd857e196c34d83b9110210ec2fd828080e3023400a865b0cb21a6c0a583b9032606cc03885cf07e22204066824900a2172406a8551156a021a066cc93051e323a038c0150d3602340a583b9032606cc03880cd002e033a066c3b917f21974178812480e301c41448005037a005432f866f019a30640858ac918722ccc63a8c6d05e60f2417e800f010e013c9e3852f16da14fc4e540cd800a06f400a869b0772064c83e828917f2197c337865d019a2d9406981d114ca05540818a1302de21b428b41d1a0fa0ee432e87bf105a0efc7cf805114ea208a069c65d05e60b8404781d2819b0ee432e92fb019a0bcc17081d2819b0ee434d81d108a60e741df80cd01a6079c06741d197f21974083826910ce14720dec69b0772196c0de40718d360ee432d8071037b108c3004071800a005407387f107720b2c32f869b0cde050400580c505e60b7c03886990f6e1adc31e847b08a6003498581f30a36419c945414b811a005434d814b037a064c0d983e303a106f600a865b0d3619741d881bd077a06cc7c48601000a002c003851c83a3052c1f281cf051e34d412a8c92839f344c12a8c8e837b0f841f2828907620ef40de828f1a1e09ec64741bd9a6209ec64941b39a160a3c696414b9a120a3c69540b59a3e06cc90d8d6a805719bc030866f004a14dc08d4015802a)))) (q (q (ReplayFast.packedGroup 6 0x4ce402e8033073a028c2298957053e2d946978cc920461bcc85e4071803200241cd933904ad01be02b801907ee0fac0378d1b1a3a0ee453e9389085e32bc6828d27056e18cc562406f87d610041fb805700360024337806d1392179c2d3806f1a9a00146a98633018e003c8018391016e059405f8cc480df1a6c33783b920fa4ce402e938900660e74051845312ae0a7c5488d2d198e408c3798ffe80db006404140578032006c0048d3d192a3464aa380570d763fec1fb83eb080634e469d8d432712179c683953523d5015e00483f71a720fac69d839b14fa15ac00040198012015c00c85e704c1012602482cd018d019e004839120064b12024c66f00922eda02bc0050402143400cc01b00121a6c337806700da00640378ca3193a16f41238c99194a0abc64783df0c66325c07180c720fa015c18d9003156101be00c828900da006c004869b00de16f412382af297e01c46b58d5508d60f946a594e1077204741dd86bb085e0e4c2088d5e80e319bc1f58d5d056e18cc1688389018d01be00d806d00ce35a46bb865b0cb201c42e1401980da019c00d806f003216f46b48d7700e301c44e48d1280e318cc15b83f71aa20ee453e842f158a32fa00cc01b00de01b40338823048e52fc00c8d5d07d635aa00cc65b0d3600646aa846b07ca352ca7083b90d761af4217873d0d8e026465c83bb0bf6357c7d18399082617ac69740198cde0062037c06d00ce006c3378ca3193a091c6528c8f003318cc0078019149d01b6033801b0012350c69e8c950b7a0fac69d4067803600240338c95080634f2033c01b00ce18c431a8d6a80cf01b400d80cd07e2100c6aa8d4b20120ee453e805d1ad610bc65c80671a1901b600d8c9d0c6a03341f48c9719320ee453e9009085e321402e8ca5191e019e15b8ac48037006c2e78070807b0414447401b8036002401e806f0bce169c0338c9f00da325c1f085a3193101b66478009192a1a6c1dc8449085e0b3c642800d0132123424a86c910c21bdc06e953300d30b246484067803600f403780090bce168c004806700d201b2037cca31a2635bc02d8068807b01ec037801b00121964337800504c20e4412b85e700be16f416480850a4e01842b78d110d5635046ac8d75007a0e140d48196810b001432c865d0a6a1aac1c281c10a3d01ee03786591946179c03d856f1942021414685bd05921aac64c80090cde14547e680252506135c64440858036020e004825680f700243378391016501be0af806e80e3006c004826080df04147c285750946145c238927a80db34fc6ab83e51a9a0ee4224842f004e32ea034c00907f60fbc6a38d3b0772112421780271969019e6478d0b07de343a02dc4710d36024c8599009098a016c0b6801080a7002407580e11961012610b8a848087020c64b8049191d010655a8bfc8037085423d866f0082010c64b801b078a11c401b80c70216177c32c866f0216017c2d2877f0e9e101c27f80c90a0600940b68cc51b0a15040ab85788037196c32c8df70035010e021804b80960174804865b0cb237dc95f404b8bce082c6514043877219bc99c80a305120174804865b0cb210bc224821d1bee014a020c66f02ee00241c881bb020a00146738041048e08041648241257e11c406e40418012196c32c825f006e11c46fb403780123f3446640218cde05da00ac66f0216017c1db80908013012c01b80090496090c1248041194601a40028881103d002602580150cb6196434d804304aa00247c480210c8a17ec105806d01090026025800900ce082c55a82e9010e178452240678086095402580090cde356c6bb8d250b62027c09e813e8087012c01b80150cb61a6c021806d0bf63e240a88067194605d42f34067806e00547c48c9907d2019caa68c9c8087012c01b80150d36021c02180a502a1012e01b8009002a196434d85a70096094412582550bca06ac0998ca5191e32447c481fb2436326c37a9027128e324c0368043032629f414e844f026e3dda036c005001219bc00580c505ca04e2025c65b0cb2171402092be808700dc02140418d36196c00a8f890bf600dc1248243194a328c64785510082064c021c3b90762325a020c551006e00547c48c9b14fa482464b8c930b3617ac6364037806e005434d8041032629f47c4804321d62fe422784711242197c14e8a651eee00c432e882c808700dc00a869b1f1201040c98a7d089e3ddc046866f014601ea020c015006e0ee402082510496463402580430b4e04d2025c3b9006e01048c6953d002a3e2434d865b0bf609441fb83b11aca0ef4002809d0015010e6a58d091a36354c0768b9880830ee401b807300821a340218403019a352a020c015006e3e24004869b05d20bcc3228745008202c42968a32808707646b440418012005450c8a23143e28840978a1a806f010406b804104a200dc685824b1a3a07ec3378005007a002400a869b1aaa495c07683b920fa01d421786bb0d7a087436b86b1196a3fa41dd8cc70d9a487c548819b19ba429467640378082092c1288009002a1a6c33783eb07de0f940258d0d1a96347c6b2803d077241f40028517085e08742b1804307761b34037815519be0cac036903d02ca079c0858cc9016e00da036ccdf00e619bc67e816b00da0e5a037c5630cde001403981a903be33f42bd9249015e) (q (ReplayFast.packedGroup 6 0x3c7c28b4023878a002434d86490037000432c824d0355006600c8000802b0004337805f00420ee48798cb3002a33e400cc16902c601ea00ac0091a72000433780770716338c4c58cc5031e4b9c67540138d360b3c8d388870e85000ea468001800600640008015080a004c02b801b00b617948554013801a000400a83ef07f6100400c80130926355200dc00d000213fc001801900ae15cc0b9401580020064337806d002a322401184930096321c00d80c8804700546448001000600641dc8c9707c20ec464c90ab1e2613bc3a28140802b01b409d800109fe05cc00280030d3615cc04a943327ea0b3c437832b00d1000600180090002327c0118c99002a325c1ef8395193a11cc2b7851709ca46ac644802107220594434803d190e0b246498047021a32440a884ea802b000464f800320fa005464481c709ca037a00ac3b90012006434d801500020ee42178c9f004632640048c95003218b432d869b0cde32140728649194a053421d82b708d6145c2fd8ac5098a323c57893390146322c019809b055500562248648800300240008015004634fc6a683b914fa0e6c2178cbb2672009c687402380060064004869b006215bc32440158002000c004806d002a34fc270856f0a2d0056001800100da006400a8493006235c415b803f0c5a008a018c4e10a2d0056073803f0006000400c862d012a00c467f80151ae100c623c865d269213842b7900e8003000c00c862d0012000400983f7007e0f946aa8d3b012a33ec6ae8015856e0cc2009c3b9002a000c00c862d001201bc69c80950ade511467c80fb1aa632cc15b863680030004009800907ca34ec00c8d5d056e18b400483e51a7600fc011c11907120082009c015000600240378d391a8e15bc07585171aa6131427282b708d6336c5788ceb19b6002469c80191aa60adc21780030c5a004c0218d09023205fc562838919f206646594013801234e400c8d53056e03ac001862d0cde008c659805500260a2405382d525ce1c4c66286bf2509004e02a8013241e1492011c69b011a146c22a4001885e002433780011a7601b42248cb5043a0a2414886cf1a15000600c8009029a01b483e83eb00460064047844900a610ec001851709ca41f434d82cf085e006432e8557105a047c0c582b1000232dc01c80970d921afc4ff400180a6018c23187a30eaa1d5c35f818113fe00046548165035a32b2011c42f0032002432e8d651a7e10ec22480eb1ac232ec01c808f105a1e8c0c58022802b12f41fd83ef1a8d000e001803100da006431680090d36005403083891f9a006c1c8815f0c8e1794038803b009635c469f82b7023101c66628ccb1efe05e4a1940618cde017c00c806d0062000c00a8061077201c40af815700f7353466280758a0605b2038c0091a72353c3378cf9035e0e2c0388cc502b615e40648d4c80e319bc08580050076416c0c5807080c301b400c866f092602ca00ac021007e00148da862d00120e241c881ef02be005408c82b1056e41ec4378b131ae1005600483fb1a7d000e018806d003218b400486590cba018426284f724f611c400a8003007e46ac0108389072207bc0ee803d02ca037415882c90232336468c8cc31a5206d4a6586dd219d000e00c806d0062196432e806109ee49ec00a84c5001201d40018d3880eb01d41dc400381d6336c0da8d53056e11b40c18003032101d6036865d0876147200ac4710012350400a842f00ea353c53e839b267232f40138d1080eb19bc0048d4101d618b401f80750d861acc6ba82b705ae0e240bb401580120ee42b680151a9d0186018806d0032018403d8d6d0106356428b83e509260ee46a74083800a0024238928f07b6145c7c48d4f0e8a124c7e6800b076101ee030803100da0fbc6ac928f07f6353a030c03100da018403d808307de3372041d28f07f6336a03dc06100da006403d8ce080c300c4036801900121a6c0da8061099a135c03d8d3f1aae417c69090510c8d01ee28b80090cde124c7e680910a5a017a030c06d00c20024337865d000a00946738f330722145c28f851d02e2438c23788aa80c300247e6866f004900c632c866f0cba32840188c8900c2327c27b84cd286615e40f9802480c301b403080190012145c24985750772325c00ac391002901860188ca100da49ec28a8471098a32240da866f2356018464681650f7a321c21794cb0db21b7c3638fe700f6325c0bb810503ba00f406e8c930592433c648407b8012325453e839b2672321404c8c8e80c3002433781cb072205ac093810b076a075464b4031994219bc03d8c9f006213140b68c870036055c64685790ace0182018c06d000a32840188c870222487a018c07b193e0014091816d0372132c0188f77193101ee00280090cde056c0af8c870722078c085817d037e0684038c0b719c501be6a38d4b07d6325a036c057003101760258cc880af00244d6404b82da1314a19401b8012055c1c840198032002412b805d0036012c64b401b8036017464e8057001219bc6528633000a031c0079003076a02dc615405d80ae006400d806f1a3e0ad402e8d4b2a7a0f940668d651aaa35a42f385a71a9600fc00495470cba001403a86bb1ff608c41958cdf02f64594291405d803600640378d1f0012551c34d866f077241f40388d5507e235a42f385a700da) (ReplayFast.packedGroup 6 0x94281852d052a00b61b680908053005c014402b8a5a0242014c00506fe079c0148017028900a606c81c90382002c03f8fe4804f108401494a90fae291c2b1800501ee2ccc0178ac9004e0bf4008889118e231b4027802b16d9009e2c981ed000a005c3eb8b9f028a00145ee802b004e008a015c361120200ac0948fcc80572f7400591cb0c2100a6017810a804f22445f4869f0a5203da000c0012415006e000885480330004370400f80024932005c0010d39001e007800d002e1784003800b024e1444084852d0b2200bc048400f800e00bc014400780320cf406590770032032c073939f019651540268de5003647943db86b701965154026800d204a001c165930b08f618f400740238002515434b90251faa07d4003827b05864c2c26880bb0e8e04c4095869d0442184200dc4ff02850066065804d00322b1c00d85e301ce2b2c011806b090e030c8be863b02422b0a011c001009a00640658a5f0cf22b1c00d911b0f6e1adc2f180e71596008c0f688cf0c76422454684830dfd008e02680cb129614bc54e401b8a222a7200cc04d05e6006402680cb0036297c8e589eb01ce2b2c03580150aa218ec8f287b10e5e14ac931894b047e29ba00dc01b00430004821401b809a0bcc00c80e701962b2c2a8863b10864cec56140198a263f3403540158002440a009c6150c75004600090c0801300047b640038ef23bf2000c0110002002434d80030c92005400980512012006c95f820b1ab60f9c6b440158006004427f800100120fcc01083910eb2058c02e401380121a6c00186490cde352c6a98d39004618cc7e680c68007001400884ff000219bc0808015000611c401380c90072008402f851100ea140c00c8013198a009467c815901020e2c66d80dd15ea0cac1648d1a804f0054238800102020014004869b0722339c0f28fcd006e22ac84e86470f7e4b2200ac01109fe000400486590cba0054013802107223f3425f401580020044004865b0cb21a6c02883b9077e4a1c00a824504a6171432380410416021c6bb80e709c500561dc8011001200ac00a800d1a7605341f6801b1a8500ae00880091a160fb4689810f0035009e0088001001219bc6a383ed1aa2006c0118fcd049a179468d809f0b62354a011c01100020024337804b0192475c6624015800a0004004869b0cde01441dc83bf29224a1c157800d1f9a0534005804901e90046000801102c2002434d80150c8e0004324801102b2094c32d866f1a7e343c66580050636057467f8391071600840858a851a9a03140a483b8802b00440008009002a006c001815d02c20e440108d4c802b004400081610002002432d86590cde35c40138d3e80230004004865b0cb219bc0088d711a7e005401180279ade082c31885c30b8a000c1228d4d1a1e166c0074023802a004467080091a7e35c401180010cbe19bc00d85e7049a016400184791a4235341958021006e04543198d64802b00446b880091a7e0adc67080010d3618b4323864904a6343c1268d21255a01dc37b8713203e32eca488d4d00420e2483280668023008c00080090d36009c00a864700564afc004869b0c8e00041058d7719ca350c6b48d5b056e1184032863301e60f7c6a883b902d210bc0b38d03002206b4086818916b20632015c1010ade3e0a00ac02700460004004865f0d36173c00d862d0c92094c2b781671036145c0b4824d00ee44942f294b300560efc016843f034e00540108d08805b0efc00d85e50002093434d82cf04a6196c2fd800b005a03f411f8fdd00424202016c69b08aa0024324847300020404055802d03921c0c47e402d858e1572015c00100121a6c324847b00e6196c337865d250e002c043841f075a0ebc206874b0ef2172c085402780460004004865b0cb2197c34d866f0062426c8b1934909c211e42b8856f0bf6113c8538649005a3f3401c8027049a0ce400583b11a96354c31980c6804f008c32c8fe3000201e411d906701b9008e004869b004e191c01186590d56000432d866f005605a46b88d3f1ade18c410580c70b8611c401b402b80121a6c323847b0002196c32c866f0722031c010810b023601dc2ef857d1aa204f480485c2804f0004129824d001200ac0138d071a2a343c6698d111a0a330415b8169065606d4236803b19e500ae32c86ab0002002432e816302ce0e4427b8d6d0af200aa013c001004601dc12680332922009c0b48ce11ada35346658d21065606d40108389200d009e011800100ee00cca488027049a196435580090cde0e4401c809f0042046c6a98d1b19b6353c6628cf90c420adc19581b5007703bc0cf40338002094c01385e70c5a0934004803302d20e440d38015077240240a6927b0a2d005601c8015004232ca01cc009004234e200ac009002a0adca9a8d26802b2b1421780f1002900ce01385e70c5a00246b88d3f19c235b465d82b708da01940da8710804f000401181010cb6196432f824d00b217942e683c508e2000c8c58037000201cc2e7802308f6102c3a687b70e961de432c86ab0cde031c010810b00be046c9788d1b19b6479419581c280470004004869b0cde19240118027098a05a40b38391008a053c06340238046196432e84f71aae3e2428e4023878a49ec01192bf006635c46708d6d1ade135c2d581b080670f1493d80278002))) (q (ReplayFast.packedGroup 5 0x16006802f01c6001c0154001800600140008007001900060098001005e0152009c02f0696004c0288053001a005c016803d0066008c0084013801a00bc02f802f01ce004c01e805d0a5a016400181870a6a15042a3854300b612a433e85030d4a1f1c3b384d911ee0f24012894e801f004c006400180020032004c0190003002c004800f030a002c18f81c500023b841ad82c70bee4af4291854309660ea40988034800306140e2831f002a000433583050626147c29181cd0a86022c01a82b3203a07ac08189de801f009c000829509fe06140058611001e19ac28f852328b6007ca29807d2349003e0c28ee106b64ffc163801d28a601f40d181db03d622742a1857680130004303802880030024017802d000e00041b1802f005a024429481128003061400081e70346000400d8305001d006e000835b053e0c84007c0070059000600c800f030a00041af81e90062018a000c00b0042061401c803704ea0a841aa81a3034a538c0dd8001257a148c84184b1096600ea000c01b081e4c1c032868f0002516c216932d007704c41034037803606141ad866b0cca19a4291851f081e4e4c01b9307059217340324031895600c428f4039807214a402140398032011201bc35b0392431a018c5570aa6231a009c007000500460098010805b002402c852d00a1004600d8055007a03fc00280528007018400480610006004401540038006006c44880608007000c0238027006e1854016852f017200fa016c0270006011c01b80b90071000e00280610062009c0238217112200dc030808f0056006c30a802700620034001852f005a0cec960803b05963f32001c01b006e0184047802b004e1614024867f0bbe000c2cf4031805e0104018404780ae14bc02340418a5e014201bc00d002e010429780368057019c01540258bca019200dc0050096006c027833b005e18ea003c0070049009e003802680cf001c2784065800e021a031c007070d01860038cf080bb001c424405b800e2aca02cc0071529015e003893880ab001c5394053800e299a028c0071549013e0038bc08097001c59f4049800e2c3a023c007146501160038bf68087001c6304041800e30ba01fc00716c100f60038ade8077001c4c54039800e25e201bc00713c100ce00389f28063001c4a9402d800e259a015c0071855006e00386d30fae001c369800d000e00bc00d863a8053001c97d80268027001c56f801301c5001e0028006804b006c5ee831500be0c5400d80090055008e29680a10121006e00b8029062a009c01284ff052a008c01380050035008e02f852d0059006e00d8022804b0c5434b805f230a) (q (ReplayFast.packedGroup 1 0x400780050c5a00cc02880e700060044005852d0c0e0162001c00f00a2001c0048002800f14b402c40018002003c026802c800b001400094550005) (ReplayFast.packedGroup 0 0x5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36033 : (runProg 6 (evenMask 217) (s36033,get4 s36033 0) p36033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h84 h94 h95 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4202,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5219,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1836 36),(R Z5758 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2770 u125 125),Z6874,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4432 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z5348,Z1072,Z1072⟩,⟨(R u36 Z2041 36),(R Z5871 u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),Z7208,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4688 u114 114) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5462 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6338,Z2243,Z2243⟩,⟨Z3519,Z7623,Z3519,Z3519⟩⟩,⟨⟨Z631,Z4982,Z631,Z631⟩,⟨(R u95 Z1602 95),Z5604,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨Z2507,Z6718,Z2507,Z2507⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4263,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),Z5264,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1903,(R (R Z5781 u106 106) u124 124),Z1903,Z1903⟩,⟨Z2842,Z6895,Z2842,Z2842⟩⟩,⟨⟨Z290,(R Z4516 u106 106),Z290,Z290⟩,⟨Z1112,(R Z5378 u106 106),Z1112,Z1112⟩,⟨Z2080,Z6018,Z2080,Z2080⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7292 u119 119),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4730 u124 124),Z436,Z436⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5488 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6434,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3570,(R Z7711 u119 119),Z3570,Z3570⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5015 u106 106) u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5623 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),Z6760,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4302,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5296 u124 124),Z969,Z969⟩,⟨Z1956,Z5810,Z1956,Z1956⟩,⟨Z2920,Z6940,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4582 u106 106) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5402,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2154 46),Z6114,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3355,Z7464,Z3355,Z3355⟩⟩,⟨⟨(R Z517 u12 12),Z4939,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1407 28),Z5505,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u109 Z2428 109),Z6522,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3644,Z7823,Z3644,Z3644⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5040 u124 124),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5648 u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2659,Z6793,Z2659,Z2659⟩,Z3880⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨(R (R u84 Z1022 84) u92 92),Z5322,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1987 7),(R Z5852 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7017,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4654,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z5421 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2220,Z6218,Z2220,Z2220⟩,⟨Z3430,Z7508,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z581 76),(R Z4960 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u95 Z1582 95),(R (R Z5549 u106 106) u124 124),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2452,Z6658,Z2452,Z2452⟩,Z3713⟩,⟨⟨Z794,(R Z5056 u124 124),Z794,Z794⟩,⟨(R u36 Z1820 36),(R Z5736 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2680 36),Z6835,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4232 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5233 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1842 36),(R Z5769 u106 106),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u126 Z2807 126),Z6879,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4444,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5363 u106 106),Z1076,Z1076⟩,⟨(R u36 Z2049 36),Z5962,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z3056 121),Z7267,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z386,Z4699,Z386,Z386⟩,⟨(R u121 Z1271 121),(R Z5468 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6370,Z2248,Z2248⟩,⟨Z3530,Z7639,Z3530,Z3530⟩⟩,⟨⟨Z646,Z4988,Z646,Z646⟩,⟨Z1606,(R Z5610 u106 106),Z1606,Z1606⟩,⟨(R u57 Z2516 57),Z6726,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4276 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5270 u106 106),Z917,Z917⟩,⟨(R u109 Z1911 109),(R Z5785 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2850,Z6899,Z2850,Z2850⟩⟩,⟨⟨Z294,(R Z4548 u124 124),Z294,Z294⟩,⟨(R Z1124 u94 94),Z5383,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u95 Z3256 95),Z7404,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z460,Z4924,Z460,Z460⟩,⟨Z1341,(R Z5492 u124 124),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6450,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3585,(R Z7729 u119 119),Z3585,Z3585⟩⟩,⟨⟨Z705,(R (R Z5019 u106 106) u124 124),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5634,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,Z6764,Z2616,Z2616⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4308 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z5305 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1963,(R Z5816 u124 124),Z1963,Z1963⟩,⟨(R (R Z2928 u119 119) u128 128),Z6951,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4588 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5406 u114 114) u124 124),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2191,Z6150,Z2191,Z2191⟩,⟨Z3375,Z7472,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z523 76),Z4945,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R Z5511 u106 106),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2432,Z6606,Z2432,Z2432⟩,⟨Z3651,Z7838,Z3651,Z3651⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5044 u114 114),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u36 Z1773 36),(R Z5708 u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2663,Z6804,Z2663,Z2663⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4362 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5326,Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z5856 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7036 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4662,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),Z5434,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2224,Z6234,Z2224,Z2224⟩,⟨Z3470,Z7547,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z590 76),Z4965,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u95 Z1586 95),(R Z5566 u114 114),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2463,Z6682,Z2463,Z2463⟩,Z3722⟩,⟨⟨Z798,Z5201,Z798,Z798⟩,⟨(R u36 Z1824 36),(R (R Z5741 u114 114) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2719,Z6858,Z2719,Z2719⟩,(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4246 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5241 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u45 45),(R Z5773 u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2821 u114 114),Z6885,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z264,Z4454,Z264,Z264⟩,⟨Z1088,Z5369,Z1088,Z1088⟩,⟨Z2064,Z5978,Z2064,Z2064⟩,⟨(R u121 Z3060 121),Z7275,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4706,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5472 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2256 36),Z6390,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3546,Z7669,Z3546,Z3546⟩⟩,⟨⟨Z657,Z5005,Z657,Z657⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5614 u106 106),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R Z5274 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,(R Z5796 u114 114),Z1925,Z1925⟩,⟨Z2885,Z6915,Z2885,Z2885⟩⟩,⟨⟨Z298,(R (R Z4566 u106 106) u114 114),Z298,Z298⟩,⟨Z1129,Z5387,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6058,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3325,Z7416,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z477 76),(R Z4931 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,(R Z5496 u114 114),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6478,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3593,Z7801,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),Z5024,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1723 36),(R Z5638 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2632,Z6780,Z2632,Z2632⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1009 84),Z5311,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1972 u110 110),(R (R Z5841 u114 114) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2941 57),Z6974,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4603,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R Z5410 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2200,Z6174,Z2200,Z2200⟩,⟨Z3386,Z7481,Z3386,Z3386⟩⟩,⟨⟨Z535,Z4949,Z535,Z535⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5519 u124 124),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2437,Z6622,Z2437,Z2437⟩,⟨Z3661,(R Z7851 u119 119),Z3661,Z3661⟩⟩,⟨⟨(R Z781 u12 12),Z5048,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1805,(R Z5713 u106 106),Z1805,Z1805⟩,⟨Z2667,Z6814,Z2667,Z2667⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4370,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5337,Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R (R Z5860 u114 114) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z7091,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R Z4668 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),Z5439,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2234,Z6286,Z2234,Z2234⟩,⟨Z3489,Z7562,Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4973 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u95 Z1591 95),Z5581,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2487,(R Z6698 u119 119),Z2487,Z2487⟩,Z3756⟩,⟨⟨(R u76 Z802 76),Z5205,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1828 36),(R Z5748 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6863,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4253,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R Z5258 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1898,(R (R (R Z5777 u106 106) u114 114) u124 124),Z1898,Z1898⟩,⟨Z2833,Z6889,Z2833,Z2833⟩⟩,⟨⟨Z270,(R Z4463 u124 124),Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5373 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2076,Z6002,Z2076,Z2076⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7286 u119 119),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4715 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1291 28),Z5477,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u109 Z2334 109),Z6406,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3563,Z7683,Z3563,Z3563⟩⟩,⟨⟨Z680,Z5009,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5619 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6756,Z2570,Z2570⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4294,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z5282,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u46 Z1942 46),(R (R Z5805 u114 114) u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6933,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4572 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5398,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨Z3341,Z7432,Z3341,Z3341⟩⟩,⟨⟨(R Z491 u106 106),(R Z4935 u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1391 u92 92),Z5500,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2418,Z6502,Z2418,Z2418⟩,⟨Z3615,Z7813,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z736 71),(R Z5036 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5642 u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2642,Z6787,Z2642,Z2642⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4342,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5317 u106 106),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1977,(R Z5848 u124 124),Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6988,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4618,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z5414,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2210,Z6190,Z2210,Z2210⟩,⟨Z3424,(R Z7488 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z574 76),Z4955,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u95 Z1487 95),(R Z5544 u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u109 Z2441 109),Z6642,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3696⟩,⟨⟨Z787,(R Z5052 u124 124),Z787,Z787⟩,⟨(R Z1815 u100 100),(R Z5723 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2672 36),Z6823,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4072⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4415 u124 124),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1060,Z5343,Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z5866 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7195,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4682 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5454 u106 106),Z1232,Z1232⟩,⟨Z2239,Z6318,Z2239,Z2239⟩,⟨Z3503,Z7613,Z3503,Z3503⟩⟩,⟨⟨Z602,(R Z4977 u124 124),Z602,Z602⟩,⟨(R u95 Z1597 95),(R Z5598 u106 106),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6713,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3776⟩,⟨⟨Z811,(R Z5212 u106 106),Z811,Z811⟩,⟨(R u36 Z1832 36),(R Z5754 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2764,(R Z6868 u119 119),Z2764,Z2764⟩,(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4204,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5220 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1837 36),(R (R Z5759 u106 106) u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6876,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4434,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z5349,Z1073,Z1073⟩,⟨(R u36 Z2042 36),(R Z5872 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3033 57),Z7210,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4690 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R Z5464 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2244 36),Z6342,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3524,Z7625,Z3524,Z3524⟩⟩,⟨⟨(R u109 Z632 109),Z4984,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u95 Z1603 95),Z5605,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u57 Z2509 57),Z6719,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z5266 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u109 Z1905 109),(R Z5782 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2843,Z6896,Z2843,Z2843⟩⟩,⟨⟨Z291,(R Z4530 u114 114),Z291,Z291⟩,⟨Z1114,(R Z5379 u106 106),Z1114,Z1114⟩,⟨(R Z2081 u100 100),Z6022,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7295,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4731 u124 124),Z440,Z440⟩,⟨(R (R Z1337 u92 92) u94 94),Z5489,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6438,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3581,Z7714,Z3581,Z3581⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5016 u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5624,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6761,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4304,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5297,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,(R Z5812 u124 124),Z1957,Z1957⟩,⟨Z2923,Z6941,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4583 u106 106) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5403 u114 114),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2160 u58 58),Z6126,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3357,(R Z7467 u119 119),Z3357,Z3357⟩⟩,⟨⟨(R Z518 u12 12),Z4941,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5506 u124 124),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R u109 Z2429 109),Z6526,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3645,Z7825,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),Z5041,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z5649,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R Z2660 u119 119),Z6798,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4354,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5323,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5853 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7018,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4655,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,Z5430,Z1217,Z1217⟩,⟨Z2221,Z6222,Z2221,Z2221⟩,⟨Z3443,Z7518,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z583 76),Z4962,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u95 Z1583 95),(R Z5553 u114 114),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,Z3716⟩,⟨⟨(R u76 Z795 76),Z5193,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1821 36),Z5737,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2683 36),Z6837,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4236,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5237 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1843 36),(R Z5770 u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u126 Z2812 126),(R Z6880 u119 119),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4446 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5366,Z1077,Z1077⟩,⟨Z2054,Z5966,Z2054,Z2054⟩,⟨(R u121 Z3057 121),Z7268,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,(R Z4702 u124 124),Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z5469 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2250 36),Z6374,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3531,Z7662,Z3531,Z3531⟩⟩,⟨⟨Z652,(R Z4989 u124 124),Z652,Z652⟩,⟨(R u28 Z1623 28),(R (R Z5611 u106 106) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u57 Z2518 57),Z6729,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4278,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R (R Z5271 u106 106) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u109 Z1914 109),(R (R Z5786 u106 106) u124 124),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2851,(R Z6900 u119 119),Z2851,Z2851⟩⟩,⟨⟨Z295,(R Z4554 u106 106),Z295,Z295⟩,⟨(R Z1126 u94 94),(R Z5384 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6038,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7406,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4926,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1349 28),Z5493,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6462,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3586,(R Z7732 u119 119),Z3586,Z3586⟩⟩,⟨⟨(R u7 Z707 7),(R Z5020 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5635,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6767,Z2619,Z2619⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4310,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),Z5307,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1966,(R Z5838 u114 114),Z1966,Z1966⟩,⟨(R (R Z2929 u119 119) u128 128),Z6952,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4594,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5407 u114 114),Z1182,Z1182⟩,⟨Z2194,Z6154,Z2194,Z2194⟩,⟨Z3382,(R Z7473 u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z525 76),(R Z4946 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1447,Z5514,Z1447,Z1447⟩,⟨Z2433,Z6610,Z2433,Z2433⟩,⟨Z3653,Z7840,Z3653,Z3653⟩⟩,⟨⟨Z758,(R (R Z5045 u114 114) u124 124),Z758,Z758⟩,⟨Z1791,(R Z5710 u106 106),Z1791,Z1791⟩,⟨(R Z2664 u119 119),Z6810,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4363 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5330 u106 106),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5857 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7056,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4665 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5436,Z1222,Z1222⟩,⟨Z2226,Z6262,Z2226,Z2226⟩,⟨Z3471,Z7548,Z3471,Z3471⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4966,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u95 Z1588 95),(R Z5570 u124 124),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u46 Z2469 46),(R Z6686 u119 119),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3743⟩,⟨⟨Z799,(R Z5202 u114 114),Z799,Z799⟩,⟨(R u36 Z1825 36),Z5743,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,Z6859,Z2735,Z2735⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4247 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5243,Z859,Z859⟩,⟨Z1894,(R (R Z5774 u106 106) u114 114),Z1894,Z1894⟩,⟨Z2826,Z6886,Z2826,Z2826⟩⟩,⟨⟨Z267,Z4458,Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),Z5370,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2070,Z5982,Z2070,Z2070⟩,⟨(R Z3069 u124 124),Z7276,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4707,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5474,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2259 36),Z6394,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3547,Z7670,Z3547,Z3547⟩⟩,⟨⟨(R u46 Z659 46),(R Z5006 u114 114),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1659,(R (R Z5615 u106 106) u124 124),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6750,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4290 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z5275 u106 106) u124 124),Z943,Z943⟩,⟨Z1928,(R Z5800 u124 124),Z1928,Z1928⟩,⟨Z2888,Z6920,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4568 u106 106) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5388 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6070,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3326,Z7418,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z478 76),Z4932,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u95 Z1384 95),(R (R Z5497 u114 114) u124 124),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u46 (R Z2370 u45 45) 46),Z6482,(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3594,Z7806,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z5026,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1724 36),(R Z5639 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2634,Z6781,Z2634,Z2634⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4330 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1012 84),(R Z5312 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1974 u110 110),(R Z5842 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2945 57),Z6977,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4610,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1204 u20 20),Z5411,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2202,Z6178,Z2202,Z2202⟩,⟨Z3388,(R Z7482 u119 119),Z3388,Z3388⟩⟩,⟨⟨Z538,(R Z4950 u124 124),Z538,Z538⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5532 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2438 109),(R Z6626 u119 119),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3663,(R Z7852 u119 119),Z3663,Z3663⟩⟩,⟨⟨(R Z783 u12 12),(R Z5049 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1808,(R Z5714 u106 106),Z1808,Z1808⟩,⟨Z2668,Z6815,Z2668,Z2668⟩,Z4060⟩⟩,⟨⟨⟨Z141,(R Z4382 u106 106),Z141,Z141⟩,⟨Z1053,(R Z5338 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R Z5861 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),Z7093,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4670,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),Z5440,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2236,Z6294,Z2236,Z2236⟩,⟨Z3498,Z7605,Z3498,Z3498⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4974,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u95 Z1592 95),(R Z5582 u124 124),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2489,Z6702,Z2489,Z2489⟩,Z3757⟩,⟨⟨(R u76 Z803 76),(R Z5206 u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1829 36),(R Z5750 u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6864,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4254,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z5259,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u109 Z1899 109),(R (R Z5778 u106 106) u114 114),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2834,Z6890,Z2834,Z2834⟩⟩,⟨⟨Z287,(R Z4464 u124 124),Z287,Z287⟩,⟨Z1103,(R Z5375 u106 106),Z1103,Z1103⟩,⟨(R Z2077 u100 100),Z6006,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3204 126),Z7288,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4722 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),Z5478,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2336 109),Z6418,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3564,Z7685,Z3564,Z3564⟩⟩,⟨⟨Z683,(R Z5010 u124 124),Z683,Z683⟩,⟨(R u65 Z1689 65),Z5620,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6757,Z2576,Z2576⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4296,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),(R Z5283 u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1951,(R Z5806 u114 114),Z1951,Z1951⟩,⟨(R (R Z2902 u54 54) u64 64),Z6934,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4574 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z5399,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2147 46),Z6086,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3351,Z7442,Z3351,Z3351⟩⟩,⟨⟨Z493,Z4936,Z493,Z493⟩,⟨(R u28 Z1395 28),(R Z5501 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2420,Z6506,Z2420,Z2420⟩,⟨Z3619,Z7815,Z3619,Z3619⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5037,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5643,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2647,Z6788,Z2647,Z2647⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4344,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),Z5318,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),Z5849,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z7011,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4620,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R Z5415 u124 124),Z1210,Z1210⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨Z3425,Z7493,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z576 76),(R Z4956 u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5545 u106 106) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2443 109),Z6646,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3707⟩,⟨⟨Z788,Z5053,Z788,Z788⟩,⟨(R Z1816 u100 100),(R Z5732 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u36 Z2674 36),Z6824,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4080⟩⟩,⟨⟨⟨Z194,Z4418,Z194,Z194⟩,⟨Z1064,Z5345,Z1064,Z1064⟩,⟨Z2030,(R Z5868 u124 124),Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7197,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4684 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z5457,Z1235,Z1235⟩,⟨Z2240,Z6322,Z2240,Z2240⟩,⟨Z3505,Z7614,Z3505,Z3505⟩⟩,⟨⟨(R Z625 u45 45),Z4978,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u95 Z1598 95),Z5601,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6714,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3778⟩,⟨⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1833 36),(R (R Z5755 u106 106) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2766 u119 119) u125 125),Z6869,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,(R Z4116 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4214 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5221,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1838 36),(R Z5760 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2800 126),(R Z6877 u119 119),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4436,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R Z5350 u124 124),Z1074,Z1074⟩,⟨Z2044,Z5954,Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z7222,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4695,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1268 121),(R Z5466 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z6350,Z2245,Z2245⟩,⟨Z3527,Z7628,Z3527,Z3527⟩⟩,⟨⟨(R u109 Z635 109),(R Z4985 u114 114),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u95 Z1604 95),(R Z5606 u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u57 Z2512 57),Z6723,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4270,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z5267,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u109 Z1908 109),(R Z5783 u106 106),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2848,Z6897,Z2848,Z2848⟩⟩,⟨⟨Z292,Z4535,Z292,Z292⟩,⟨Z1121,(R (R Z5380 u106 106) u124 124),Z1121,Z1121⟩,⟨(R Z2082 u100 100),(R Z6026 u119 119),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7393,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z450,Z4922,Z450,Z450⟩,⟨(R Z1339 u94 94),Z5490,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6442,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3582,Z7723,Z3582,Z3582⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5017 u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5632 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6762,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4306 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R Z5298 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,(R Z5814 u124 124),Z1960,Z1960⟩,⟨(R (R Z2925 u119 119) u128 128),Z6942,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4584 u106 106) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5404 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨Z3372,Z7469,Z3372,Z3372⟩⟩,⟨⟨Z519,(R Z4942 u106 106),Z519,Z519⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5507,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨(R u109 Z2430 109),(R Z6530 u119 119),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3647,Z7828,Z3647,Z3647⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5042 u114 114),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1765,(R Z5650 u124 124),Z1765,Z1765⟩,⟨(R Z2661 u119 119),Z6799,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5324,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5854 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7029,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4656,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),Z5432,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2222,Z6226,Z2222,Z2222⟩,⟨Z3446,Z7539,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z585 76),Z4963,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u95 Z1584 95),Z5556,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,Z3718⟩,⟨⟨(R u76 Z796 76),(R Z5198 u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1822 36),(R Z5738 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u84 Z2699 84),Z6856,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4240,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5238,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1844 36),(R Z5771 u106 106),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u126 Z2813 126),(R Z6883 u119 119),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z247,(R Z4448 u114 114),Z247,Z247⟩,⟨Z1079,(R Z5367 u114 114),Z1079,Z1079⟩,⟨Z2058,Z5970,Z2058,Z2058⟩,⟨(R u121 Z3058 121),Z7270,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4703 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5470 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2253 36),Z6382,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3534,Z7665,Z3534,Z3534⟩⟩,⟨⟨Z653,Z4990,Z653,Z653⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5612 u106 106),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6730 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4280,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z5272 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1920,(R Z5787 u106 106),Z1920,Z1920⟩,⟨Z2878,Z6902,Z2878,Z2878⟩⟩,⟨⟨Z296,(R Z4562 u106 106),Z296,Z296⟩,⟨(R Z1127 u94 94),Z5385,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z6042,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z7407,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z469 76),(R Z4927 u106 106),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u95 Z1378 95),(R Z5494 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6466,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3589,Z7798,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),Z5022,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z5636 u124 124),Z1706,Z1706⟩,⟨Z2620,Z6774,Z2620,Z2620⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),(R Z5308 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1969,(R Z5839 u114 114),Z1969,Z1969⟩,⟨(R Z2930 u128 128),Z6955,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4598 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5408,Z1197,Z1197⟩,⟨Z2196,Z6162,Z2196,Z2196⟩,⟨Z3384,Z7477,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z526 76),Z4947,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5515 u114 114),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2434,Z6614,Z2434,Z2434⟩,⟨Z3656,Z7844,Z3656,Z3656⟩⟩,⟨⟨(R Z779 u12 12),(R Z5046 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1802,(R (R Z5711 u106 106) u114 114),Z1802,Z1802⟩,⟨(R Z2665 u119 119),Z6811,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5333,Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R (R Z5858 u114 114) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7070,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4666 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R Z5437 u114 114),Z1223,Z1223⟩,⟨Z2232,Z6266,Z2232,Z2232⟩,⟨Z3472,Z7550,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z594 76),(R Z4969 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u95 Z1589 95),(R (R Z5575 u114 114) u124 124),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2472,Z6690,Z2472,Z2472⟩,Z3750⟩,⟨⟨Z800,Z5203,Z800,Z800⟩,⟨(R u36 Z1826 36),(R Z5745 u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6861,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4248 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5245 u124 124),Z864,Z864⟩,⟨(R Z1895 u45 45),(R (R Z5775 u106 106) u114 114),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2827,Z6887,Z2827,Z2827⟩⟩,⟨⟨Z268,(R Z4461 u124 124),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5371 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2071,Z5986,Z2071,Z2071⟩,⟨(R u28 Z3080 28),Z7283,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z422 65),Z4712,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5475 u114 114),Z1288,Z1288⟩,⟨(R u76 Z2275 76),(R Z6398 u119 119),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3548,Z7671,Z3548,Z3548⟩⟩,⟨⟨Z663,Z5007,Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5616 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6751,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4291 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),(R Z5276 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,Z5801,Z1931,Z1931⟩,⟨Z2897,Z6930,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z305 7),(R Z4570 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5389,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2141 46),Z6074,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3328,Z7421,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z480 76),Z4933,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u95 Z1385 95),(R Z5498 u114 114),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3596,Z7808,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5027 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),(R Z5640 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2635,Z6785,Z2635,Z2635⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),Z5314,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1975 u110 110),Z5844,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z6978,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4614 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),Z5412,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2204,Z6182,Z2204,Z2204⟩,⟨Z3390,Z7484,Z3390,Z3390⟩⟩,⟨⟨Z545,Z4951,Z545,Z545⟩,⟨(R u95 Z1484 95),(R Z5540 u124 124),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u109 Z2439 109),Z6634,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3665⟩,⟨⟨(R Z784 u12 12),Z5050,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1813 u100 100),(R (R Z5715 u106 106) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2669 36),Z6816,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4062⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4403,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1054,Z5341,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R (R Z5862 u114 114) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7150,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4675 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),(R Z5441 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2237,Z6298,Z2237,Z2237⟩,⟨Z3500,Z7607,Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4975,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u95 Z1594 95),(R Z5584 u124 124),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2498,(R Z6706 u119 119),Z2498,Z2498⟩,Z3763⟩,⟨⟨Z804,Z5207,Z804,Z804⟩,⟨(R u36 Z1830 36),Z5751,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2751,Z6865,Z2751,Z2751⟩,(R Z4113 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4255,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z5261,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1900,(R Z5779 u106 106),Z1900,Z1900⟩,⟨Z2836,Z6893,Z2836,Z2836⟩⟩,⟨⟨Z288,Z4466,Z288,Z288⟩,⟨Z1105,(R (R Z5376 u106 106) u114 114),Z1105,Z1105⟩,⟨(R Z2078 u100 100),Z6010,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7289 u119 119),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4723 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5479 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6422,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3566,Z7705,Z3566,Z3566⟩⟩,⟨⟨Z689,Z5011,Z689,Z689⟩,⟨(R u65 Z1692 65),Z5621,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6758,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4298,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R Z5292 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1953,Z5807,Z1953,Z1953⟩,⟨(R (R Z2904 u54 54) u64 64),Z6938,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4578 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5400,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2149 46),Z6090,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3352,Z7461,Z3352,Z3352⟩⟩,⟨⟨(R Z514 u12 12),Z4937,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1398 28),Z5503,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2423 u45 45),Z6514,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3620,(R Z7817 u119 119),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z740 71),Z5038,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5645 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2649,Z6791,Z2649,Z2649⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4346 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5320,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1984 7),(R Z5850 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z7012,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4650 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z5416,Z1212,Z1212⟩,⟨Z2213,Z6206,Z2213,Z2213⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z577 76),Z4957,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u95 Z1580 95),(R Z5547 u106 106),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2444,(R Z6650 u119 119),Z2444,Z2444⟩,Z3708⟩,⟨⟨(R u76 Z790 76),(R Z5054 u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1817,Z5733,Z1817,Z1817⟩,⟨Z2677,Z6825,Z2677,Z2677⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4426,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R Z5346 u114 114),Z1067,Z1067⟩,⟨(R u36 Z2036 36),(R Z5869 u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3030 57),Z7200,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4686 u114 114) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R Z5458 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨Z3506,Z7615,Z3506,Z3506⟩⟩,⟨⟨Z628,Z4980,Z628,Z628⟩,⟨(R u95 Z1600 95),(R Z5602 u114 114),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2505 u128 128),Z6715,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3780⟩,⟨⟨(R u1 Z817 1),(R Z5216 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1834 36),(R Z5756 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2767 u119 119) u125 125),Z6870,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4216 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5225 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1839 36),(R (R Z5768 u106 106) u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2806 126),Z6878,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4442,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,Z5351,Z1075,Z1075⟩,⟨(R u36 Z2047 36),Z5958,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3055 121),Z7265,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4698,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R (R Z5467 u106 106) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2247 36),Z6358,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3528,(R Z7629 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u109 Z641 109),Z4987,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u95 Z1605 95),(R Z5608 u106 106),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u57 Z2515 57),Z6725,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4274 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u114 114),(R Z5268 u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1909,(R (R Z5784 u106 106) u124 124),Z1909,Z1909⟩,⟨Z2849,Z6898,Z2849,Z2849⟩⟩,⟨⟨Z293,(R Z4547 u124 124),Z293,Z293⟩,⟨(R Z1123 u94 94),(R Z5381 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7397 u119 119),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z459,Z4923,Z459,Z459⟩,⟨(R (R Z1340 u92 92) u94 94),Z5491,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6446 u119 119),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3583,Z7728,Z3583,Z3583⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5018 u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5633,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6763 u119 119),Z2613,Z2613⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4307 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),(R (R Z5301 u114 114) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1962,Z5815,Z1962,Z1962⟩,⟨(R (R Z2926 u119 119) u128 128),Z6944,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4586 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5405 u114 114),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2190,Z6142,Z2190,Z2190⟩,⟨Z3373,Z7470,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z522 76),Z4943,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z5508 u124 124),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R u109 Z2431 109),Z6602,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3649,(R Z7832 u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R Z5043 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1771 36),(R Z5652 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2662 u119 119),Z6801,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4358,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5325 u124 124),Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R (R Z5855 u114 114) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7032,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4658,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z5433 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2223,(R Z6230 u119 119),Z2223,Z2223⟩,⟨Z3469,Z7541,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z587 76),(R Z4964 u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u95 Z1585 95),(R Z5557 u124 124),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2461,Z6678,Z2461,Z2461⟩,Z3719⟩,⟨⟨(R u76 Z797 76),Z5199,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1823 36),(R Z5740 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6857,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,(R Z4098 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4244,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5240,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5772 u106 106) u124 124),Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6884,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z261,Z4450,Z261,Z261⟩,⟨Z1082,Z5368,Z1082,Z1082⟩,⟨Z2059,Z5974,Z2059,Z2059⟩,⟨(R u121 Z3059 121),Z7273,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4704 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5471 u106 106) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6386,Z2254,Z2254⟩,⟨Z3545,Z7668,Z3545,Z3545⟩⟩,⟨⟨Z654,(R Z5002 u106 106),Z654,Z654⟩,⟨(R u95 Z1640 95),(R Z5613 u106 106),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2547 121),Z6748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z5273 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1924,(R (R Z5788 u106 106) u124 124),Z1924,Z1924⟩,⟨Z2884,Z6910,Z2884,Z2884⟩⟩,⟨⟨Z297,(R Z4564 u106 106),Z297,Z297⟩,⟨(R Z1128 u94 94),Z5386,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),Z6050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z7409,Z3323,Z3323⟩⟩,⟨⟨Z472,Z4930,Z472,Z472⟩,⟨(R u95 Z1379 95),(R Z5495 u114 114),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6474,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3591,Z7799,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R Z5023 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨Z2623,Z6779,Z2623,Z2623⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5310 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1971 u110 110),(R Z5840 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2939 57),Z6969,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4602,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,Z5409,Z1198,Z1198⟩,⟨Z2198,(R Z6166 u119 119),Z2198,Z2198⟩,⟨Z3385,Z7479,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z529 76),Z4948,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5517,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2435,Z6618,Z2435,Z2435⟩,⟨Z3658,(R Z7845 u119 119),Z3658,Z3658⟩⟩,⟨⟨(R Z780 u12 12),Z5047,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1803,(R Z5712 u106 106),Z1803,Z1803⟩,⟨Z2666,Z6813,Z2666,Z2666⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4366,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,(R Z5334 u114 114),Z1050,Z1050⟩,⟨(R u71 Z2007 71),(R Z5859 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7087,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4667 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5438,Z1224,Z1224⟩,⟨Z2233,Z6278,Z2233,Z2233⟩,⟨Z3473,Z7559,Z3473,Z3473⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4972,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u95 Z1590 95),(R Z5579 u124 124),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2485,Z6694,Z2485,Z2485⟩,Z3753⟩,⟨⟨(R u76 Z801 76),Z5204,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1827 36),Z5746,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6862 u119 119),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4252,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5246,Z882,Z882⟩,⟨(R Z1897 u45 45),(R (R Z5776 u106 106) u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2830,Z6888,Z2830,Z2830⟩⟩,⟨⟨Z269,(R Z4462 u124 124),Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),Z5372,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2072,Z5998,Z2072,Z2072⟩,⟨(R u28 Z3091 28),Z7285,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4714 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1290 28),Z5476,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6402,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3550,Z7680,Z3550,Z3550⟩⟩,⟨⟨Z679,Z5008,Z679,Z679⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u114 114),Z6752,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R Z4292 u114 114),Z35,Z35⟩,⟨(R u84 Z947 84),Z5278,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,(R Z5802 u114 114),Z1937,Z1937⟩,⟨(R (R Z2899 u54 54) u64 64),Z6932,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4571 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5397 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2143 46),Z6078,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3335,(R Z7422 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z483,Z4934,Z483,Z483⟩,⟨(R u95 Z1386 95),Z5499,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2407,(R Z6490 u119 119),Z2407,Z2407⟩,⟨Z3613,Z7810,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),Z5028,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R (R Z5641 u114 114) u124 124),Z1729,Z1729⟩,⟨Z2637,Z6786,Z2637,Z2637⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4336,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5316,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1976 u110 110),(R Z5845 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6980,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4616 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R Z5413 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z6186,Z2207,Z2207⟩,⟨Z3422,(R Z7485 u119 119),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z573 76),Z4953,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u95 Z1485 95),(R Z5542 u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u109 Z2440 109),Z6638,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3670⟩,⟨⟨(R u76 Z785 76),Z5051,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1814 u100 100),(R Z5716 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,Z6822,Z2671,Z2671⟩,Z4070⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4412,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1058,(R Z5342 u106 106),Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z5864 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z7181,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4678 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,Z5442,Z1228,Z1228⟩,⟨Z2238,Z6302,Z2238,Z2238⟩,⟨Z3501,Z7608,Z3501,Z3501⟩⟩,⟨⟨Z599,Z4976,Z599,Z599⟩,⟨(R u95 Z1595 95),(R Z5586 u124 124),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6710 u119 119),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3775⟩,⟨⟨Z808,Z5209,Z808,Z808⟩,⟨(R u36 Z1831 36),(R Z5752 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2755,Z6867,Z2755,Z2755⟩,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R Z5262 u114 114),Z895,Z895⟩,⟨(R u109 Z1902 109),(R Z5780 u106 106),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2839,Z6894,Z2839,Z2839⟩⟩,⟨⟨Z289,(R Z4514 u106 106),Z289,Z289⟩,⟨Z1108,(R Z5377 u106 106),Z1108,Z1108⟩,⟨(R Z2079 u100 100),Z6014,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3211,(R Z7291 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),Z4726,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5480,Z1322,Z1322⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6430,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3568,Z7708,Z3568,Z3568⟩⟩,⟨⟨(R Z699 u94 94),(R Z5014 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),Z5622,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6759,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4300,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5295,Z958,Z958⟩,⟨Z1954,(R Z5809 u124 124),Z1954,Z1954⟩,⟨Z2916,Z6939,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z317 7),(R Z4580 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5401 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z6094,Z2151,Z2151⟩,⟨Z3353,Z7463,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u12 12),Z4938,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1401 28),(R Z5504 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2426,Z6518,Z2426,Z2426⟩,⟨Z3642,Z7821,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),Z5039,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5646,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2655,(R Z6792 u119 119),Z2655,Z2655⟩,Z3875⟩⟩,⟨⟨⟨Z87,(R Z4347 u114 114),Z87,Z87⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5321 u114 114),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1986 7),Z5851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7014,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4652 u114 114),Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z5417 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2217,Z6214,Z2217,Z2217⟩,⟨Z3428,Z7496,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z579 76),Z4959,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u95 Z1581 95),(R Z5548 u106 106),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2446,Z6654,Z2446,Z2446⟩,Z3710⟩,⟨⟨(R u76 Z791 76),Z5055,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1819 36),Z5735,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2678 36),Z6827,(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4430 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5347,Z1070,Z1070⟩,⟨Z2038,Z5870,Z2038,Z2038⟩,⟨(R u57 Z3031 57),Z7207,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4687 u114 114) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5460,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z3517,Z7616,Z3517,Z3517⟩⟩,⟨⟨(R u109 Z629 109),(R Z4981 u106 106),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u95 Z1601 95),Z5603,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6716,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3782⟩,⟨⟨(R u1 Z823 1),Z5218,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1835 36),(R Z5757 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2769 u119 119) u125 125),Z6872,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,Z4194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36033 ok36033)
