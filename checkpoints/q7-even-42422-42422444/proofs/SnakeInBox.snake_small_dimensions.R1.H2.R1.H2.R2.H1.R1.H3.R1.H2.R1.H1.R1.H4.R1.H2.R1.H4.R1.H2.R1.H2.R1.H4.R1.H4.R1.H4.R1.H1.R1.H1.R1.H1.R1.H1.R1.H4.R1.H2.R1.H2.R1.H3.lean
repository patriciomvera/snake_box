import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s15601 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 855785095410728998) (lf 548883) (lf 548883)) (lf 15638077641) (lf 3293467) (lf 11543248940)) (node (lf 119307817394327) (lf 52232775721031) (lf 3457383) (lf 981886979388473402)) (node (lf 12215238823) (lf 13208400238163494748198) (lf 15435874315) (lf 119860189937736)) (node (lf 11437512784544503578662) (lf 1728691) (lf 8486529180390187106332) (lf 128658162139236))) (node (node (node (lf 385041) (lf 127556906319946) (lf 385041) (lf 385041)) (lf 14027432139) (lf 3424565) (lf 954857684774584364)) (node (lf 18143888236557) (lf 66526426767385) (lf 3424633) (lf 12482953274)) (node (lf 15704998060) (lf 61030076801099) (lf 837755296490520604) (lf 128656551526476)) (node (lf 12819325083) (lf 206716307161176) (lf 102258876825640) (lf 118753161674760))) (node (node (lf 3288473609) (lf 16040730831) (lf 3522881) (lf 8634103141776224976940)) (node (lf 10805829787) (lf 6241869909) (lf 3408255) (lf 954873077803057216)) (node (lf 1450159) (lf 69826438324303) (lf 7527109337371195686940) (lf 128657088397396)) (node (lf 175926223028256) (lf 3318163) (lf 112158239719464) (lf 104457765683220))) (node (node (lf 1237015) (lf 941365585509941392) (lf 3539285) (lf 8412634131997808754742)) (node (lf 725166411895472272) (lf 6913040483) (lf 981886979388424203) (lf 8456421440)) (node (lf 450611) (lf 1007735) (lf 112160655638556) (lf 1035953265466703958)) (node (lf 47833655337027) (lf 3244303) (lf 8456699944) (lf 972868784883023908)))) (node (node (node (node (lf 319495) (lf 972878685722574886) (lf 319495) (lf 319495)) (lf 99740291179273090748661770) (lf 3244321) (lf 7822320301741961707564)) (node (lf 1269787) (lf 103367511432038939215151174) (lf 3457387) (lf 102263037624378)) (node (lf 26940786663461) (lf 9076870068535266394310) (lf 1032203) (lf 13422805064)) (node (lf 7010591510958326464662) (lf 8121147495) (lf 1053928082765594652) (lf 15436021862))) (node (node (node (lf 1433745) (lf 127557845844056) (lf 1433745) (lf 1433745)) (lf 5436465223) (lf 3359031) (lf 954857687056285740)) (node (lf 10738704538) (lf 119311240331416) (lf 3539321) (lf 8412697184591615311930)) (node (lf 59926672416805) (lf 13355992209000575549514) (lf 1026906483658653724) (lf 1026932873280389196)) (node (lf 69823350956091) (lf 1007707) (lf 12482723880) (lf 127554489204744))) (node (node (lf 5436219409) (lf 14966972615) (lf 3342663) (lf 7379535399074901999670)) (node (lf 10671579287) (lf 6241820701) (lf 837755296490422283) (lf 112155958018112)) (node (lf 1564847) (lf 16040943847) (lf 837755300651417628) (lf 8634103163766457532500)) (node (lf 5570650179) (lf 3383707) (lf 1053958868151468072) (lf 130854232637460))) (node (node (lf 84022336846697872777953286) (lf 6107619411) (lf 3490135) (lf 12214517814)) (node (lf 6644080675) (lf 15772459235) (lf 112155286831115) (lf 15301640256)) (node (lf 3959840803) (lf 1007715) (lf 954848891365916700) (lf 128650914381910)) (node (lf 126457663258823) (lf 3178773) (lf 100067101294636) (lf 936845484885409828)))) (node (node (node (node (lf 9740205152083120300038) (lf 1044953871946547238) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129207314800843) (lf 3309863) (lf 8486403088396713525292)) (node (lf 120407194837147) (lf 48934106603593) (lf 3342703) (lf 900822188511789114)) (node (lf 1333091880732491784) (lf 9076870067985174806694) (lf 774702706844860440) (lf 8486457149184428113996)) (node (lf 1515702) (lf 8523800663) (lf 954857684640038952) (lf 1032312))) (node (node (node (lf 1695919) (lf 1044953874094030918) (lf 1695919) (lf 1695919)) (lf 6375989323) (lf 3359035) (lf 119858310889516)) (node (lf 1310877) (lf 104576584825608357357961242) (lf 3391869) (lf 128655343566906)) (node (lf 1351139264859242508) (lf 7315742821) (lf 774704902110019612) (lf 112158642733132)) (node (lf 69823216672815) (lf 208915397443676) (lf 125351036977192) (lf 118759604551688))) (node (node (lf 1543675923) (lf 12396576851988690042896) (lf 3211601) (lf 8486340043499488362550)) (node (lf 14966841503) (lf 69825364418639) (lf 837764092583575563) (lf 1035940071326974016)) (node (lf 35737416622121) (lf 16040927441) (lf 85767678853148) (lf 116556689244244)) (node (lf 15369674953) (lf 3260681) (lf 1053962166686400552) (lf 130857453862932))) (node (node (lf 18143619768341) (lf 48933972369429) (lf 3490139) (lf 126456051843126)) (node (lf 6778331173) (lf 1603340847750594596) (lf 981901273039798283) (lf 1032256)) (node (lf 3422855189) (lf 811059) (lf 85770363387932) (lf 128657491050586)) (node (lf 1646665) (lf 3162391) (lf 8043618180232095678508) (lf 118759604551716)))) (node (node (node (node (lf 9887652997286160605194) (lf 127556101013566) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 128657491869899) (lf 3522861) (lf 112161729380396)) (node (lf 119857371906203) (lf 48934106505241) (lf 3424627) (lf 918836587021303866)) (node (lf 15772115119) (lf 15638241481) (lf 10201251864) (lf 8412697194487219961932)) (node (lf 1414197357364863026) (lf 7986667575) (lf 837769590141796392) (lf 126452293894246))) (node (node (lf 2214731789) (lf 7449862223) (lf 3350935) (lf 126455380754476)) (node (lf 6375612447) (lf 122060489244874) (lf 3506557) (lf 1035930177333149754)) (node (lf 3288719399) (lf 7315693613) (lf 8633850931400998748188) (lf 119860995244116)) (node (lf 105015844192414) (lf 14093884496544902398014) (lf 954875276826345512) (lf 118753161674764))) (node (node (lf 1946329107) (lf 14027448521) (lf 3391829) (lf 1035927976698970166)) (node (lf 87045020344130017658339344) (lf 14967062686) (lf 11543085067) (lf 1026937269984591936)) (node (lf 11879702701) (lf 1908913) (lf 109961632350236) (lf 15435874390)) (node (lf 1745101) (lf 3260685) (lf 983080) (lf 828753601639006240))) (node (node (lf 48930482233365) (lf 1531274456545771540) (lf 3391845) (lf 1026920779055136822)) (node (lf 56628540153895) (lf 1892455) (lf 14630469643) (lf 8412634141893413404744)) (node (lf 1499191) (lf 2023635) (lf 126454307012636) (lf 1026940570264436826)) (node (lf 48933703852041) (lf 3162395) (lf 918828887084367916) (lf 127558247759908))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 891813892429758502) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15638143177) (lf 3391773) (lf 1026915279751872556)) (node (lf 119309428007063) (lf 52232775720983) (lf 3359083) (lf 12482773050)) (node (lf 15436464295) (lf 128108608643271) (lf 15704342539) (lf 125357748158536)) (node (lf 11437512784544503578646) (lf 135255098540210) (lf 8634103132980131954716) (lf 15301804132))) (node (node (node (lf 385055) (lf 972891881070067792) (lf 385055) (lf 385055)) (lf 13960323274) (lf 3473717) (lf 116559775957036)) (node (lf 15944730714125) (lf 119311307448473) (lf 3449251) (lf 1026922976333447226)) (node (lf 15704998062) (lf 109412288176133265261609034) (lf 85766202261532) (lf 13691191372)) (node (lf 104466155454618) (lf 25233924184) (lf 918836583665713192) (lf 15569551368))) (node (node (lf 5435957257) (lf 13893198023) (lf 3547567) (lf 1026915281094344748)) (node (lf 10805829783) (lf 6241869901) (lf 3441023) (lf 13422362688)) (node (lf 11879702695) (lf 69826438291535) (lf 837755298369716252) (lf 14228062292)) (node (lf 175926222913568) (lf 3449251) (lf 112158642372648) (lf 101166210138132))) (node (node (lf 47832447000599) (lf 1728595) (lf 3359063) (lf 918834387998048310)) (node (lf 88521290514576) (lf 7181475939) (lf 12482723847) (lf 14630469696)) (node (lf 483379) (lf 974947) (lf 8633995046589074866204) (lf 1053967664244621398)) (node (lf 56630687899719) (lf 3260687) (lf 6863008545114027376684) (lf 127554489204772)))) (node (node (node (node (lf 581639) (lf 999900283486847014) (lf 581639) (lf 581639)) (lf 120410416455883) (lf 3277089) (lf 900814489246040108)) (node (lf 50031738724379) (lf 103367511432038939215151126) (lf 3506539) (lf 109963645616186)) (node (lf 22542605918217) (lf 9076870068535266394278) (lf 125352782102539) (lf 109959619477576)) (node (lf 9076653869361651925158) (lf 8121147479) (lf 1053928083168247836) (lf 15436071014))) (node (node (node (lf 1695889) (lf 130857454469230) (lf 1695889) (lf 1695889)) (lf 6376005711) (lf 3408183) (lf 954857687458938924)) (node (lf 10738704538) (lf 1794139) (lf 3187075) (lf 8634058113476532584506)) (node (lf 59926672416781) (lf 16040943819) (lf 1053928081825529884) (lf 1035940072937799756)) (node (lf 35738356211743) (lf 1007675) (lf 102262634922024) (lf 101166881308680))) (node (node (lf 11879587985) (lf 16040714439) (lf 3293515) (lf 7527109351664846848054)) (node (lf 12819095707) (lf 6241755165) (lf 954848888546885643) (lf 981896874993221696)) (node (lf 1958063) (lf 16040943823) (lf 900805692213428252) (lf 1026937271326900308)) (node (lf 14295867593) (lf 3178761) (lf 704552) (lf 127556100014100))) (node (node (lf 84023517438318590189256710) (lf 5839151171) (lf 3359067) (lf 100064014549046)) (node (lf 3422871587) (lf 15772475619) (lf 116553870213131) (lf 15435874368)) (node (lf 3959840787) (lf 1007699) (lf 10469687324) (lf 8456699990)) (node (lf 15436677319) (lf 3195157) (lf 819749698637578284) (lf 972874282441244708)))) (node (node (node (node (lf 106507) (lf 1044957170481479718) (lf 106507) (lf 106507)) (lf 119860593524939) (lf 3522857) (lf 7822338316140471222316)) (node (lf 120409073885339) (lf 66526426882133) (lf 3482023) (lf 8043699252721969889338)) (node (lf 12550791341) (lf 15638257893) (lf 102264782405656) (lf 8634031101774372962380)) (node (lf 12416630936) (lf 8523800631) (lf 11543085096) (lf 1053967665184194660))) (node (node (node (lf 113261375897744) (lf 1044957172628963398) (lf 113261375897744) (lf 113261375897744)) (lf 7449731147) (lf 3391803) (lf 8634058105779951190060)) (node (lf 2214846491) (lf 104576584816600607743361050) (lf 3416479) (lf 12483231802)) (node (lf 11068532859376786243596) (lf 7315742797) (lf 94568469331996) (lf 14227783764)) (node (lf 105015911309487) (lf 69826438225983) (lf 8053588008) (lf 15570763784))) (node (node (lf 1812111379) (lf 1513254010252525584) (lf 3244369) (lf 900819985864589366)) (node (lf 1318945) (lf 12913148743045081579550) (lf 918828887084204043) (lf 116554004594752)) (node (lf 35737416605737) (lf 1958097) (lf 10469507100) (lf 14630469718)) (node (lf 1745097) (lf 3326217) (lf 15301640232) (lf 828753600967917590))) (node (node (lf 13745439023113) (lf 51133264076821) (lf 3318163) (lf 128655075131446)) (node (lf 6778363941) (lf 195719848542244) (lf 1026937269984591883) (lf 125352782102592)) (node (lf 20669939748) (lf 679987) (lf 119857237147676) (lf 14630715482)) (node (lf 48933703852103) (lf 3211543) (lf 102266124582956) (lf 15570763812)))) (node (node (node (node (lf 9887797112474236461066) (lf 972886383511928902) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 1679437) (lf 3178801) (lf 8412634126500250615852)) (node (lf 119859250970779) (lf 66526426882073) (lf 3252619) (lf 8043735281518988918842)) (node (lf 12483674284) (lf 128108541542600) (lf 125354526933016) (lf 8634058123372137234508)) (node (lf 11585104751532957909018) (lf 16577781943) (lf 100059853537320) (lf 128651317149802))) (node (node (lf 3288473613) (lf 14027448523) (lf 3375425) (lf 128654404042796)) (node (lf 4228112411) (lf 122060489244826) (lf 3539325) (lf 1053944575842664506)) (node (lf 7449485359) (lf 7315497005) (lf 774704906270769180) (lf 8634058127770183745620)) (node (lf 105015844126878) (lf 3162371) (lf 13690830888) (lf 101166210138124))) (node (node (lf 5704458261) (lf 14027432137) (lf 3424597) (lf 109963377180726)) (node (lf 10625473221738958618640) (lf 122610177917086) (lf 1026915279751708683) (lf 1035944469373550656)) (node (lf 11879686289) (lf 15638077617) (lf 8486403079600620503068) (lf 15704342614)) (node (lf 1876173) (lf 3326221) (lf 1032232) (lf 972878685319921696))) (node (node (lf 48929945329673) (lf 1531274456747122708) (lf 3424613) (lf 1035927978309894198)) (node (lf 56628540137507) (lf 61029808365607) (lf 1026940568519524363) (lf 116561655005256)) (node (lf 34638307680279) (lf 2023603) (lf 128653330300956) (lf 1053962168028708954)) (node (lf 14027399367) (lf 3195163) (lf 954857684640202796) (lf 828759099599880230))))) (node (node (node (node (node (lf 73735) (lf 909828290939273254) (lf 73735) (lf 73735)) (lf 1663051) (lf 3178785) (lf 94566456229932)) (node (lf 119309428072601) (lf 52232641470487) (lf 3391851) (lf 1035930175722225722)) (node (lf 15436529831) (lf 131407277777095) (lf 983047) (lf 128656283091016)) (node (lf 11437512780695877238806) (lf 2023543) (lf 1026906485403975708) (lf 15301853284))) (node (node (node (lf 81605370723245044590002182) (lf 127557308973136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1695823) (lf 3506485) (lf 8412670155297269645356)) (node (lf 18143888187405) (lf 14564360392) (lf 3473785) (lf 102263037804602)) (node (lf 1417261) (lf 13355992209000642732130) (lf 85767678656540) (lf 13691240524)) (node (lf 1564735) (lf 1040507) (lf 954865381221548072) (lf 101166210138120))) (node (node (lf 3288604689) (lf 14966972619) (lf 3162439) (lf 1026915281496997932)) (node (lf 12819112095) (lf 6241869853) (lf 3539327) (lf 109959619084352)) (node (lf 12819243183) (lf 69826438291503) (lf 102265050841116) (lf 14228111444)) (node (lf 5033746499) (lf 3514795) (lf 14227767336) (lf 104465953177620))) (node (node (lf 47832446984211) (lf 5839167571) (lf 3408215) (lf 116560447045686)) (node (lf 88521290481808) (lf 7181492323) (lf 12482723851) (lf 1026940568519524416)) (node (lf 3959873587) (lf 974931) (lf 918820093944234012) (lf 125352782102614)) (node (lf 98530627489893313900199942) (lf 3293455) (lf 819749694476828716) (lf 101166881308708)))) (node (node (node (node (lf 9740061028098951421958) (lf 127555698212902) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 129206509478091) (lf 3178789) (lf 109962706092076)) (node (lf 85232590831888008332066826) (lf 103367511405016791359471638) (lf 3285391) (lf 8633977048683239768122)) (node (lf 26940786663433) (lf 8781695141208057757862) (lf 7822194189957278826520) (lf 116561923440716)) (node (lf 9076653869361651826838) (lf 8121147447) (lf 85770363666460) (lf 15704457322))) (node (node (node (lf 1433759) (lf 7969885257028256448574) (lf 1433759) (lf 1433759)) (lf 7449747535) (lf 3424567) (lf 11543429164)) (node (lf 10738704538) (lf 52232909840411) (lf 3219847) (lf 125356808634426)) (node (lf 1351106279510409228) (lf 15772442827) (lf 85770363011100) (lf 1053954471044661324)) (node (lf 69823350956087) (lf 1007709) (lf 102263037575208) (lf 972874282441244680))) (node (node (lf 14027071633) (lf 16040845519) (lf 3391821) (lf 837769592020877366)) (node (lf 14966579355) (lf 1826911) (lf 102258474024971) (lf 13690830912)) (node (lf 1450033) (lf 16040943791) (lf 918820090991345692) (lf 1035944470984310868)) (node (lf 15369609417) (lf 3211529) (lf 8053768232) (lf 999907975236206612))) (node (node (lf 10604445847) (lf 14698586323) (lf 3391835) (lf 119858981978166)) (node (lf 3020234789) (lf 1876069) (lf 524299) (lf 15704342592)) (node (lf 12550856883) (lf 1007667) (lf 1035913683047989276) (lf 125358956118106)) (node (lf 126457663258823) (lf 3227925) (lf 837764092986343468) (lf 127555160375332)))) (node (node (node (node (lf 221195) (lf 972878686393663536) (lf 221195) (lf 221195)) (lf 128656686547147) (lf 3391789) (lf 918828887755554860)) (node (lf 120409073901723) (lf 48934106603545) (lf 3359091) (lf 112162668904506)) (node (lf 15772016813) (lf 128108608659657) (lf 109961363914776) (lf 13690912844)) (node (lf 1515672) (lf 7986798679) (lf 94566053412904) (lf 1053967665586847844))) (node (node (node (lf 1187857) (lf 1071984269562069086) (lf 1187857) (lf 1187857)) (lf 6375989319) (lf 3440955) (lf 981879284820557868)) (node (lf 2214846487) (lf 104576584825607806998102042) (lf 3441021) (lf 12483280954)) (node (lf 1441965) (lf 7315742765) (lf 8412490002516081475612) (lf 1026937269984608340)) (node (lf 105015911309471) (lf 14093884496544902529118) (lf 13422362664) (lf 999907975236206600))) (node (node (lf 5570207763) (lf 1513254010252492816) (lf 3342673) (lf 100061330014262)) (node (lf 35736342749213) (lf 14967062734) (lf 954857684640038923) (lf 981901273039798336)) (node (lf 91880723694654925561987088) (lf 1958065) (lf 1035913683047809052) (lf 119855223881814)) (node (lf 1876169) (lf 3195149) (lf 15435874344) (lf 8191246163922941165590))) (node (node (lf 48930482233367) (lf 1531274456747122770) (lf 3342687) (lf 12214796342)) (node (lf 10773348923201055662114) (lf 195720318328868) (lf 116556688949259) (lf 126452293746752)) (node (lf 20669939732) (lf 13651140118577370775602) (lf 8634058096983858167836) (lf 14630764634)) (node (lf 44535120453641) (lf 3227927) (lf 837764097147093036) (lf 127556636950564)))) (node (node (node (node (lf 9887797121270329483274) (lf 999907981276201030) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 44535388921869) (lf 3375413) (lf 8633995055385167888428)) (node (lf 1286173) (lf 66526426865737) (lf 3375481) (lf 116560715481146)) (node (lf 15704899756) (lf 1925227) (lf 10201530392) (lf 125358016593996)) (node (lf 1414197357364863002) (lf 206716307161176) (lf 12214255656) (lf 96760244764680))) (node (node (lf 5435957261) (lf 14027448519) (lf 3408193) (lf 11543707692)) (node (lf 6375596059) (lf 122060489179290) (lf 3359103) (lf 102263038083130)) (node (lf 7449468967) (lf 1957999) (lf 100066027552796) (lf 125358553464916)) (node (lf 35738356162593) (lf 3187075) (lf 1026932871938015272) (lf 118759604551692))) (node (node (lf 5704491029) (lf 14027432081) (lf 3473749) (lf 900819989488533558)) (node (lf 88521357631641) (lf 14966964382) (lf 918836583665713163) (lf 116556286296128)) (node (lf 97318457409680) (lf 1712305) (lf 8633977032190565351452) (lf 983126)) (node (lf 1876181) (lf 3162383) (lf 125352379449384) (lf 8191246169420499304480))) (node (node (lf 48930482233353) (lf 14564368595) (lf 3457381) (lf 900822184887844922)) (node (lf 88859811084653856798556166) (lf 61029808136231) (lf 15301640199) (lf 8634031099575349706824)) (node (lf 30239992635415) (lf 1859795) (lf 10469965852) (lf 119855224127578)) (node (lf 14564270279) (lf 3244315) (lf 94563771875372) (lf 7969786164642314584102))))) (node (node (node (node (node (lf 188423) (lf 936849888703545382) (lf 188423) (lf 188423)) (lf 58829979623499) (lf 3211553) (lf 7527172396562072010796)) (node (lf 101165808427158) (lf 52232641372183) (lf 3441003) (lf 102262634971194)) (node (lf 126456052433063) (lf 135805324288199) (lf 983051) (lf 13422755912)) (node (lf 11437512784544503480342) (lf 8523817079) (lf 1035913684658733084) (lf 128658296356966))) (node (node (node (lf 1302673) (lf 999917876880851032) (lf 1302673) (lf 1302673)) (lf 5436465227) (lf 3522869) (lf 8634031084182186917932)) (node (lf 10478164980977407000588) (lf 14564262040) (lf 3506553) (lf 119859250413626)) (node (lf 26941055082509) (lf 13355992207901063921738) (lf 10469310492) (lf 8634103159368411021388)) (node (lf 35738356244535) (lf 1007723) (lf 102260353220648) (lf 972868784883023880))) (node (node (lf 5436088337) (lf 16040714443) (lf 3260743) (lf 1053936878858616876)) (node (lf 14966595743) (lf 6241820749) (lf 774704900767711243) (lf 954875276826345536)) (node (lf 1433767) (lf 13503516619794991923246) (lf 8633913981795782049820) (lf 8486529211176512684116)) (node (lf 6644359235) (lf 3547567) (lf 1026937269984591912) (lf 122058139484180))) (node (node (lf 47832447049751) (lf 6107603027) (lf 3424599) (lf 8412670160794827784246)) (node (lf 2617548835) (lf 15504023779) (lf 1026922976333217803) (lf 1053962166686400576)) (node (lf 3691405331) (lf 974899) (lf 116558702215196) (lf 126452293746774)) (node (lf 13826064583) (lf 3326223) (lf 7527091331768779194412) (lf 891809487940616228)))) (node (node (node (node (lf 9740205143287027277830) (lf 1071957877524906022) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 129207314784459) (lf 3260711) (lf 8412616112101741101100)) (node (lf 102815008792731) (lf 1777753) (lf 3309935) (lf 900822188109135930)) (node (lf 26940786647049) (lf 9076870068535266164902) (lf 774702704563159064) (lf 8412670172889455689804)) (node (lf 9076653868811560468630) (lf 8523800679) (lf 94562295316520) (lf 15704506474))) (node (node (node (lf 1695903) (lf 8191327255104513048646) (lf 1695903) (lf 1695903)) (lf 5302214727) (lf 3522871) (lf 94566053756972)) (node (lf 1286298) (lf 104576584825608357357961290) (lf 3375485) (lf 126456320278586)) (node (lf 1351139265060642852) (lf 130857656139978) (lf 6862963500321660567580) (lf 1053954471447314508)) (node (lf 69823216705591) (lf 893021) (lf 524328) (lf 127555160375304))) (node (node (lf 14027202705) (lf 12396576851988690042896) (lf 3178833) (lf 102266795671606)) (node (lf 14966579351) (lf 69825364451415) (lf 116553870016523) (lf 1026932871938015296)) (node (lf 26941189365801) (lf 1958121) (lf 954848888547180572) (lf 1053958869493825620)) (node (lf 1679561) (lf 3227913) (lf 14630469672) (lf 127558247759892))) (node (node (lf 1253401) (lf 1744981) (lf 3440987) (lf 125356540198966)) (node (lf 55528357437477) (lf 195720318328930) (lf 1026932871938015243) (lf 983104)) (node (lf 12483739827) (lf 811091) (lf 1053928081825906716) (lf 126458467762266)) (node (lf 15436726471) (lf 3277077) (lf 7822257251347178405932) (lf 104465953177636)))) (node (node (node (node (lf 614411) (lf 972881985465417790) (lf 614411) (lf 614411)) (lf 128657491853515) (lf 3457325) (lf 8043699245025388494892)) (node (lf 102265185861787) (lf 66526426882121) (lf 3391859) (lf 918836586618650682)) (node (lf 15772115117) (lf 15638257865) (lf 116558433779736) (lf 119860458373196)) (node (lf 1531963) (lf 7986798647) (lf 94566456066088) (lf 125352782266468))) (node (node (lf 1140957193) (lf 7449731143) (lf 3522875) (lf 125355869110316)) (node (lf 4228128799) (lf 122610245001371) (lf 3473789) (lf 8486529196882861523002)) (node (lf 1433647) (lf 7315693645) (lf 8486276978811053899804) (lf 1053958868151484500)) (node (lf 105015844192430) (lf 14093884496544902529086) (lf 109959216431144) (lf 127557845057544))) (node (node (lf 5570224147) (lf 14027448525) (lf 3375445) (lf 12214337590)) (node (lf 35736342732825) (lf 122610177917086) (lf 981879282806915083) (lf 14227767360)) (node (lf 11215841098488869093392) (lf 1908945) (lf 85769960554524) (lf 15301640278)) (node (lf 15369674957) (lf 3244301) (lf 15704342568) (lf 828753601236353050))) (node (node (lf 18143619751945) (lf 12544200349672429731860) (lf 3514795) (lf 12214845494)) (node (lf 1368103) (lf 15571132642) (lf 8456421387) (lf 112163608428616)) (node (lf 20669825044) (lf 2023651) (lf 125354795368476) (lf 8486529214475047567450)) (node (lf 48933166964745) (lf 3277079) (lf 900814488306450476) (lf 127557845057572)))) (node (node (node (node (lf 253969) (lf 127556637884486) (lf 253969) (lf 253969)) (lf 12249124504285601153036) (lf 3391797) (lf 918828890439909420)) (node (lf 18143888236565) (lf 66526426865689) (lf 3408249) (lf 8634031091878768312378)) (node (lf 128655344124076) (lf 61030211084363) (lf 10201579544) (lf 126457528238156)) (node (lf 1414197357163462682) (lf 25233924214) (lf 100063611633704) (lf 12348325896))) (node (node (lf 2214731785) (lf 14966989007) (lf 3440961) (lf 11543756844)) (node (lf 6375596055) (lf 120410617757850) (lf 3383707) (lf 918844280247222336)) (node (lf 7449600047) (lf 69826438324327) (lf 8412535038512355262492) (lf 126458065109076)) (node (lf 175926223028272) (lf 3227907) (lf 1053954470104891432) (lf 127556905418764))) (node (node (lf 10182981046451145187346) (lf 14027399313) (lf 3490133) (lf 112162400469046)) (node (lf 88521223381137) (lf 1859683) (lf 954865381221548043) (lf 704576)) (node (lf 1466419) (lf 130857454665904) (lf 918820091662532636) (lf 1032278)) (node (lf 1630279) (lf 3211535) (lf 125352782102568) (lf 101166210138148))) (node (node (lf 101715631349911) (lf 14497259730) (lf 3539301) (lf 102260353269818)) (node (lf 88859811120685952352403462) (lf 13208400242012121219142) (lf 15301640203) (lf 13422477384)) (node (lf 11437260579116744491030) (lf 1859763) (lf 10470015004) (lf 126459138850916)) (node (lf 15638012103) (lf 3277083) (lf 981879282807078956) (lf 1044931881713664038))))))
set_option maxRecDepth 524288 in
private def p15601 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x246e0b681a28937093c24d8452889700bc015808101c90826104834708e6112a1f2c007017e0f9248cc49f08f20bba48bc2e305dd23f61b2836711f924560628148922708341114911867203bc0a98132921f06b40e0490d81f22032485c2c7113124260ba8907884e12a41ce490588fa108a481c16102e9108621088929203127c20f889291ff081c157427784ce09da24cc399093123f613b88fb82ea1186213846091f309b415f48f7892a11f417748f5871a23d2478c8f1030523d60c188f3873a23c61e384a890b7058c42d48ef828e040a476c00901ce0eea04bc0cb0342025a475c04b018a00ca25ec4bd093923a6423839e90f30b8c178418790f20ac20bfc17f06ce061a1eec21d003509461ee82509147228c00c4149829200ca445c0071115239e12181e890d7068443548e586e20bc2471c45f09692386136827e916f0cc445b48df88b211e4177836f04e9087e163821e856b0b3c15a48dd8352067246dc093015d23660b081ad03050c9e24a8489064d235e04988d5841e0afa469c43510de2252441c29311052346174832e919f06940d148cd841e0ae2465c0930575129e253839c91930e1c1ce41bb829206ea463c49f0739231613682b8914b056445242b385820aca461c43f0381230613482b4814f017405348bf8526226245ec489092922ee0d281c09173058c0cf48b7802e22ca44cc899073922d6250839c91670b8c19342b384ce0aca458c1fd03cd2246175832e90f7032404b485d847e0b723dfc35b0f7d21160a28870897f08ac1e044bb9146006a0fcc1f9001e0f4c22a82548973036c00d83d5080d12de44880da896709240f344b182c60662255c893083a0662204c28301b6102403544a380be01ac1f883e889370f3c00841ed849607b2249c85d05e112461d884410381063605e83c0831306241bd818c81fb002407e43b9874a0ee2207c38d081d03fe09e80fe891f08ac12a41b9874a06e2246c3a5108911ee1d2887a80230014008400d800a0032007c005001d0ca61d38328864f0e9c1934325874e0c92191c3a706450ad61d482b4855f0ea4157401d80260072046c0150119006600980188413005c10441e580160792035c00700d501a600380688037004c00d43b5874a0ed20ccc3ab03310ace1d482b285630ea4158419f8756067a0cec3ab0339066e1d5819a876f0e941db446b894611aa233c4a308cd10b6251842c88ef128c23d444d896612c2221c4b3089910562598414880712cc20140038936000a1f6c49b07d90f0625583c0877712ac1dd44418886110221bc443086d109e22184268833110c20c44138886104a238c47708e111a623b846888bf11dc22f448989261222240c493090111f6249847c86eb12fc1ba4483897e120a21cc439092111d621c847488ab10e422a447388e6123a205c48d08150ec625d83b0896b12e41d844b189620ec224ac4b707610efe25a83b086eb12541ba4003877e000a1ddc3bb000522be03e80da882f124c20b48ad818e0b721fcc4ab07f100ee009803b024e0062454c0cd115122ae078884887c7030c019402587c60092454c04f047e00ca1f7c48d07dd229e22283ca914b056c019488b804a222c03543e787ce00921eec3cf08a50f061ee802481fb0f0407e44978966125c1ba4449887211221efc3df0049228e1e783d69143054c0e1489f835206fa219c4b3086510261fa8408913b115421c83da847b08f40f3443f894210fa44dc39f11330ec424f84b309610f161e2845e912f0e1c1cf4879898211b6259846c886321e421844a1894612821f2c3e5004911662598458912b058c0ba443b887610c2449c16302e512f625f84bd1101103e0b1819b086212fc24e839e81ff00241f1840f004a0d0c07f489188120f3e24d83ce911f12fc218488d809a0392444c173095b21fc1cf43d5895a0f52425c88902ad0f261ba83b1109612521dcc3c907710f861f0802487eb126c1fa488b87ea126c1f043f189560fc2443c00d090b009444383ca87ff12341ff43fb895a0fea222c4ab08890ef601283dd077a101406d43eb895a0faa208c4b309090f06208802507820f92444c0250836221e25583dc908b0e1c1db84af90860e721e4c4bd079210be25783b083730e1c42241b7837200b40db43c7878e10ba20ec41d0861221607b8180910709dc1d0c45f07420f161e284a691030e1c43b487390e610c243fc49f083f12cc20f43c389420f0c21f81be90fb0e540f1828888770f2421d487b87260ee243cc3c908760702214c4bf085121de1d283b890eb12f420ec4bf0839216e0ba84218762216c210449980c6060a235c49906e9116e251845a88af115c25f846a90e712fc24e487180960572231c4bf08c521be251842090db018c145486b8292046a434c1470239219e1c981ad03012196148886384ca09d2430c1490239217e121821887ef12341fb485d876211ec42dc4a30969216612181e690af091410c42d7818e0b5a42ac02d01c50b66121821285ab0b6401782d490a7088411d821290a30ec40df84b1096610f2427c2c30752081c19982af109b0ec4235884b897e12ba424c39f05e2211e24f8479896611e2422c39f076e210e24e8841897e12f241fc38b05360e8241ec38d074120ee1b3817290730eac0b281a7033120de36f82970d85196e33482970cb5) (q (ReplayFast.packedGroup 6 0x1c9a30dc3350666186a3e5c20501310eb64ad836f91061f2c1b78967075a1d0c089820b040a1d143a08387006625944c382bb036a098c33281db02c21cf4171887b1165220e1b782c91106236c2be488386de0b243e589670416236c1d681130af615fc0198965070e261c15d81b504c615ac29e81db052605842bb88c307391f2e46d836f0e531ca42b382cb0e191ca616382c90ac114fe07885e088bf1f3c47e4279896a10940ba845f06e609e2294c33306621c7222bc33306621ca21b2c4b51132117c1b2827486df025c29f836f0ed21d04102870d08ae1cfa1b7c36f0f1a0dbc46d857b0f1e0e1c3e7805d0f950dbe29f809711b608143b4852906660dbc22b857886df0174193836f12e114a646d813506b20d5417b837d057606842b0805d0a521c923b4c2e706260bda396c23b04291096212842708be0ec41b582788b130cdc48c456392c609e229fc2050ac614fa22bc33308ad158e04b88db040a220c4b08563130a1e6c2c4872d0ed20e9402e833704ca15d22b1c9610ac6017447e879b0e5a0e9419b88e304f523f647e87ca8ac716242b7858b0ac60e2c1d289889107025c46d82051106262c4c2878291071e4c3b188830b05262e2bb8783074e017447e889906661c724c4c3371131261e15d838103452616149875b12c21d5a4c1c331089925ee149856a89270e9c1718331092524ae0b0892a92f30b3c157497587220b3c1dc451b8e060a8428d48b592ea1c1221ac435070e22d24bac2970eb51f1e0d687c692e30e9c2ba4969811222e2245c359026902664b08782812f025c04c820503b625a44bc897b12fe25c41c38205091622cc4ba898185261d5a4bfc20512fb25843c2497b840a25ec4b0874a92f70814245878311670cc4459497983b608144b0876c92d3025c04c87710e8208143c6878f070e1f3c4ba448b840a122c2388968876f0e4c0d683b692ef03740194975873a127c23689698566247604480ae8133025c04c891c92a30e9c1728389092e1f0220ec41d096124d61d5885a90e706a444b8873096121fe44a887f112d247609180310431217e4b484c28fa30a7438247cf85261d6a3e5c93507391f161d288d28f83127c1cf4779870e1d1e4a884868ccf02240d1458180ba05da2bac8e304f114a63e887cb07661f3a22bc2e5064d026604b8581048e00bc04c81348613099c159845704e902660a6885f040a02640ed83590aea0c244b88961034a1de2184c113040a068c48e837b06fe04040c883090a5225843a385c7121a199a294c9610a5201743e287848aeb1bb43e081a50e8206fc21e841f08b225d41b9826702ea01742ba497584f201742bd47c1822624743e0874092d71dbc167875891bf237c24f47798ef21e0c3b68757059e24ea3bcc7790eca099c4b547c18af61e042eb878f0ce6017407881ad0f81160604b82188a7f25c43a045298a521604486853e910709944414097812e236c4b9c123028204d249bc8b9083a224a04bc09705760df449b82050e8225bc4b8c9610e7912f625e839c85ff078c17f4937812e0aec1be826312e224da194c2e5067e0ca24b8c96f040a25843ab857711061e0a4b5c7971106161249bc0970576098c3ad857b0f1a220e02e838b1105230e24f82e3092d1f2649b883c8f8f230c41e47c58f8a1f241d987c692d3128444b487b88d6121a0cfc0c10065025e044820512d221ec4b5809712e225d40cf85450afe25cc2a949758d3a1d1436b8973917206a4219843d037e1abe0a68134833f01740cf805d0d661ad44b9849f083e10443574973870e0e7414986a08d5f05d4481837102be193c194818f07361aba4b8c7410af61ac402e819e92d3082c4b448d3889a127c44b4327874e0c9a0cfc16311a6067a4b7c13512db0d6417b414b82960d7a4b5c147024525a64b2896782b604d2357c6af067e1ad24b2c113012a00ca4b0c3a7066225824b1c37302e92586171832689370e941c388988467010c24d420984660822204c0b90811103e1d5840e915f00fc457428d87160a32475c331122d05160a288ea856b09a415a448f808e123a497c0cd125d257e0d6847a803b00dc00e495d828e046a4adc11d006208524acc0930579255e00a88b892ab09340a5803292a70924458413181e604c24a8c4a1073d253e04983b48287050c083494d85d20bda146c29304ca0a321dac26d05750c161c383b483db0c140f648a3806e228c006492f848a24ba4a5c04b01c924661c482e112320e7a4a4c16107912516160826704e912be160826712890ed625783b481fb039c07e44b9807212e24a3c0b5008a222a4a2c45904e9250e05f828700d5129e0d4893a88d30a2423484a687fb029401c801a87db017c1f683fc8973029425c4941884e05da49fc38b073924f61cf887f02e9241648282f4927712f444b40fd821203f249cc093123509de1608276920f241c44a4937893e107c4814935893e116413d47af85c60cc417847a98f5e1ea2187c41f02ed0c361878377061924ce1c383b49263083c197492f856e0b6a496c1a9110124ae24f8929883e05ca493c0f111251eb6084810b0f5924964828172906b06940c74813902620cc17e8834924706b423d81bf1243110426247af82121eba48fc093015511862308894865b043408587e482730cac196830881fb04e407e491d8246) (ReplayFast.packedGroup 6 0x26de3c78387119d01861cd8060906b171414985ca891312243a2406188c6210413482cf051621dc0308834936b024c0d149b3859e18b24d8c2c104ce1df616786348a3f0a6c28f4635893e127423688410efa0ac225ec387097911de23b886f0c6900b61c0802c935f105421e43c9871a0f224d5c3390662189a0c3c39104d20b3c0c38876924b16ec16185ce91f30224055487981e6054c097487592be21d4471432585c60c92016c093005a232a30ec92510f1186e04988f888df186c30e432383b60c8c049846f0f260e044ccc2bf117f091410a448387160e84432446f812611bc15e432383b60c8c3b984830f1a099c391879111d2213a241c1dd0e850c8e0ed832303ba14fc4cc877b03ba1ce445f87528647076c2418322917f0e2c45f448383ba14fc1d489a9090626ac103832706c6226a4d5c72509361c4e149871489071e3c0ee853f13521f3c24d432383ba1c4c1d4853f0e1a10bc241874503ba1d0410383230ed21cfa29fc53f135526b64a2866c8e271c4c19d83330c4d1c4e38983350c2526ae38682c30e711dee1d3877a9333266419983350c2d26a64d48333066a18624d4c721067618ea4d3c70d06661d024d2c161071a06024d1c2c10ee526860a981be90c30b0437142919342218414849a18e661d0c14b86fa85231c1c148875c933f0e1c1c683890cf5146603681888a2b091416e42a18a2a0a6c15086fe8a2b145414b8518933b0e2c1c68668929f09b44a78093005b0afc122802d05b9266e172833f06492666319833b0e35265e1c5829711312656076817293270e443ae4991859e24ca125c24b03cd00b6016811c931f19b4161865e92f309a44bc477b874a0ea43bd495b81da238a237c1db12b5119e144846708dd23ee1c58898919f225c424c849093e0dc4494421786ce249204bc097042d115e23c841f0c69025e22b8097119e07743c6894f0f1e1c843c0857b074a0e1c19b82cb11f526362c183390a71262e13482ae931303cc078859292c71dcc16187228b2b03cc078859491d30b3c3ae48bd8ee60b142be48b3870e1c941618774908f1b3416186e28f971c74161876c8eab0e1c1c587548c8321241c5875e88af115c10bc8cf042d1176423839c88af025c4a787cb08ae19044be8769040a0e9c391833308b91906474809688bb22f432044578f96025c22b81d708b91de61c3872a88bb025c4a7820511661da422e877911660ebc4b1445d875e0b2c22e871e88af025c22b88e983ae1f2a22bc0970f960e9c22b876911d2126c44c872b87121e2a22bc333040a1da439587250e3e0e7c22b849e8e570e1c1c4872a930f21641864985852e18b24bfc0ed0ba514d619883350a691f2e3e588cf83b2025a3e5c097129e233c3e5897d8afa0b2c39146418c821e42467c8cf012d25c6151827e922f1b341658552919f253c4678387122e0ebc4b282e31156259e2dd82cb0a4d259638e82cb0aed245e1c383a70a5223ee44c88e9851e2382472c28f04fd233e4bf88b38e4a0b2c2bf477d9102026604488ce812f026404b8740878706b4428436f87860e7a04bc36f01321df410b87690e8622cc04c8205012e0ebc22e873e812f0e9c04c8205012e259c31148b381321d123bec0990efa1d0c3a2883b870e1e5e19888e9122d1df604c873c8b1f05344c2430985820c2210cc0f301e2163a04cc36f013208623a3c33901e611f61d88495084e11f431ac8e502e5124e213883a81330dbc04c88fb08d70b043b8409986de026410c445d8ef20c8a22bc4110651026604c836f08ae076c29f445786de23ea1e4c161092e231a13cc2cf0ead026622b836f040a117423582c10132099c16083a7070e124c19882e304f20efc1e484770e8d124e31b83351302126a235c46b075e1dcc31889650ed911ae235863509261e0a235c3a7070e1db419882e304f20efc24d827108ee11ac3a3c1710f5d1176102845d12f9115e1b78457042e1d1c3b982c1012d1d1e1b78205070e025c160876d0e8e22ca29fc2c1058e1c5a22bc36f08ae025c22ec2c10ee9115e1d3820508ba1e5c3be845705820efc23b853f0f5d11763c287250eea0b1c133845d09130a4c3af445d84ea117424488b291f7025c10b464186461e2210cc641043109e61d3827891770cc41d389708e9703b42e3445f91f609ea1d6c0d311750e5e0b0839706e90bfe172833f05fd0dbe1b781db07590dbe1b7845f0e8a1d2c1d787410e7a1d0c311896581e60b8c1c3884891870cf44b2474b8e82188c1d28335092a11f44b088c30e9525861d2833511a5117e1d681db08bd220e29983350af52186149829d0dfd117e441845f06de21842be488388be0dbc44188610af524ae079892b1079220e22f836f110621844bd857f0a660e1c079839d093e11e43d748838aee218604982bb07021e4e43081a288bf0dbc4b0845f00ba0b243c9864701e60ce4441879a88bf0174164845e92c30dbc4b08783074e0b2419883bf08ee230c31e4279866209e24b0c2050592258402e82c9130223f24c2c0d3038525c61df847711d5259e19a849509120c8c39f449381e6124a4b2c14d06bd258e1918578928303cc471c16102e5230e07987ae91070e9443dc94107611c9e02e85628c370cc430d432385ca0cfc191415d809e0572320c031023918763208339066e1872320c6410676))) (q (q (ReplayFast.packedGroup 6 0x6bc34145578dba01742ab41f9808607e2352c0f10bb107961a4885e800300040f2410b8fe6203408587b28d0f06a434345b3835a16ca335c6a50cd6069c37045b1843216c2303c3370c0d241619b844c920303cc20e450f8716143a436c86d12bd23fe13482b08143028406d48fb874e0ccc165844c91a30e2c22ec45d11d5233e1d787ec883310643b8458588f20bce494837105e50b5e15b82d681d70cdc10b40e781ce03ac0b9452d8b0a03c429644ad871a12b447148c7931225fc31b48a7914e1fc23ffc3390ffd22be2be805d0e85190607886408957058c25547ff81e6085a3f6c0f1042d1f8e10789588f53093412288908257033409547a38fc61ea43d147e38fc6043408587ec8fc71f8c08787fe88e30e1c19c8470833306bc0b281988deb09a447f46858692224232cc6f50d0a06bc32c48a3806e0042436c921121d084e12282b7042507ee0fd823c833705940cd4849808e036a121c147020107be12181ee830b001c004818480070fd4001826b00d5085e4248363042d2126424839e878b017416488fc853f0f1449f4295853e0a52432c6ad035e19ba42fc2eb06151b5614986d511910bf617e881e90230464089802c8fef014c04f803f011a032c00747f1845e07140f247e983f612ca3dec053016602323dcc0b9115d0cae1c58906842b0cac10a47b7886606723d7c05d12051e7e164827a8f3b0eac0b183748ed70b1c43146d5893e1aee22c88628bc701c42f1432586620c9216dc3a505b5178e05a806a8b5b0b0c1df45a780ba22522d2c2c710c9167e1c588c68b33257418841218b321b2c16386d481970fec1e640c18376031406580ac80ff07743b4812100fe167a04dc0c1013501fe03f8121026a02bc058808f1295168612b891280ff048403f859f89160bdc174897280ff0484152829100de049404e813511de0d6417b837f06ee02bc058859f034201fc3ce459f8f621fc43d7810b1011166e3fb87b7021620422ccc2c105861b1a090c12103ba0a4229fc1e30ed50b6e1d583a70d7504860ee81210f22048416d802d0fd21bbc20e86b2898706a44d043098e860b1c39142db929a04843c882db119e0c4c090886d11ce0d5c05780890b4218f216dc121069e234410280af0112024c18441c385b624bc095c0d1034504a60d681a90bc50486094802d024104a64a681db09860e8c2548441093e10cc094812b042602c405780d30112024c2cc88b90bea22842d6412b8252084c1c383a5074612a4220849f086602c405780d30112024c29f88dd0386217c2cd88a10256168c2d2850f0b4d14fe24f84330b3d04a610283a3093e116410887bd074a14fc1d184a90882127c05880af01a6022415288a30f3e070c226812b02521ee23cfc49f08da1e7a451c53f0c02228c36648f186ba088a467c2e912d922ae064806c91470cec24d43098e860c243b9489d8d160a7434e486d90da234208dc031023521e62e280f90e7d01ae028806a8fd318f407685d88f3f18c415986228317062c041818e8f3b063c0c8468f87262362344c1a903811a1e0d6864e8c930e1c47888c88b6706a432445a18b421a1c2d980ed126d16862ec81530b421e7434745a18352268421dc43b0339167e45c86828b37127c219859b11ba16a22cdc49f082a04b22ccc8b90d110cb62d0859b0b3221cc2cf40dd81ba1e7c19687de825b03b40a9812c8fcf03b4449479d81da1fa43f381f50f3921b61a6811a90bf127c21988dd0be5130e1a788d081bb037426145a1835a06bc2d04815870e264a055c2d501560b723edc8e90ee5037608781090f4902ae04880dd01551f46086880c8e9f1e443a787448f7b1dd44a287448f5f1ec445187bc8c9b06a40d6864c8f571bbc36b829d0d851d3e14e8708837b205c40a81bd0fb51ce60d481988e6f1ccc167873889871fec19687aa885b10b4261472b84fe021405840df81be25da20ec89303521072333c16302c2193a320c901112d18be07c88668a330b0c4ba4195832a1462314c39f112e1caa305c1a90371143e149890a8a1b217c499429f8a1a0a4c14f850e8a1b188414d850c8c13182414e82930c15182631082970c1114463e886fd052e1cda14ac6290c5e0a5428844b5920a05ca238c0f3119d0c8e04982be84a70b3c1294321874a0e9c3a742f1835a06fa129c26910d9026644e8252805b0c8c178878308e200b425a80610e3a0b0c4a7876c80c31d5c14b8666805b11c41788323096a01840ec871d058600b43b6406186460bc43c18785070e12d44a7876d0eae0e741678387093e12744208061013221da030c8410f0218dc19a841113361dfc231846d070e0e9c13482cf056a0a2c43b89330642125c0bd886900c219ba25ac47105e20c8c39e82c111b61db2238c4b5051e0bc4191878308e20e044c0827f0e7911c617883230f020e9c31b83350c82253c3b687850eae0b3c238466783961c0a320c4b505e20c8c3c1859393021cf225ac2f106461e041d38637066a1e0c47d875688ff109c254838d073d1066161872085e3106431d80f3067226dc3c64217842e0bc220cc41906620b8c23f83871156164c20c847f070e03cc19888ce88ff106419882e308fe18b41c588ab0b2511fe20c82e3066203cc32044198c7a03cc37783310f5e11fc20c88790bb111c613484b512ea11c40d286670561) (ReplayFast.packedGroup 6 0x48c0b68242814302cc05042538166094a204c2c30de9029e16480a680db030c03643ed806e003a1ddc09f0f79070e12281c286830cc430e4131867204c211ec859047a088a050c03901410cae15b885680eb01d4204431591be0e8a182c39903c60b8407c830085f309b44b842bb80ba1e7a15ac38d11350a6e078847c85170ce4079845684f702d406d407980f22122129c0770fed071e0b184b4838b0c644a641b186320bda0bdc1a7035e1b120b2c3bf06d20bba09cc64d0ca903a63ed879081571a1416c813881230b2402e846104f501960b6832280c70de405588e50a2a0be41bc837b070a186c055806301220194074832312561db40e8870103e201fa074c125005a0c7413482cf11ca232425e8305093e127407b81a5036211b423182c303460a2404482b5038a0822032c09106f20dec031832301561454032863111ca0dec46480f70586076430c40658c360584048837906f6018c055826f0a2a0e9404e838511ca232424f849d083e11b42148463030a059413482cf04a60f2414584bd051201940d281c702e605d40d180e900be02241f482b5002e0eea0b2c51506f20dec05580630646024447288c90952110424e84291082127c20f81170c3605841c282f909f21dc437183b711c6236443387c705e201141a0806701f903de134877c81230de4055861b0a2a0e1407b849d012206b436f40f791ca0e72048c61b02c20de40558515070a02440b088e5121102461c284290306210444080bf04de02741bc805104fe03dc153806f0945018e055861b0a2a0e141bc80630d4205940d7809101ef0e141bc827f051e07f410188c9091a127419e8429110a0c32048c26f013a09fc0d78165051e0a9c25e88f5120e01bc05f80510945018e055861b0a2a0e1403180f70a260a6c41f849f093a11e423182530d4e253c0bd86ad0d62024434a833705ea018c055894f0d5a066607885a882f7018c1c280ab129e1e5c35640f780c602ac30d851506f225c413f828f02f603dc16682b90576066435842bb84220aec35687ff0be602c409a814101bd0aee1bc80ab12e201fa07bc5150c3602ac031837904fe0a3c464849d108203da0ccc07f11a21ab20bdc8c9093a210435382cf01ef257c3414063815609bc30d8515013a0de40b281af00c609fc14788c911ea12f424f806700ca0b3c219832b033a0fb404640ab8c3614541bd837908d6066419180ab0d3a06bc07b893b035e05941c28379059a0a0c15d818301121edc21540f7835e0c52055c37906f6145430d846b03320c8c14988c9093a2104055847b12be1b72055c515059a02ac30d81ad035e06641bc837b06461a0a055c19906f20aec04482b90a2a11ac14988c9093a10a41bd839b0c3602ac191851702f6123419e86350cda03dc4d2466d930e073434a82c70da918d614988c9093e10cc0cd45178e7a1ab44328981062b232425e849f059a10cc15d80890339066623580ab0a2a0e6c1bd81990e7a1db44c082cf119212f418a8864833306640bdc515112e0dec1bc846b015605ec1918313062b1cf44d8876c82f7145444b849d0852210423580ab0c360e141bc851702ca06bc0bd864912760a1c16682cf062a1db415d8089081d0c56183839b062a0a940db882c8a2f02ac18986ac88d702ac3ab831301561d5c0ccc37705ed02ae1c280ab0f8105ee0c1828308f502ae30d85150866066428a861b0cda02ac2368459074a145c0bd875305822514148846b120a1c52235c0af01120acc12d8205044505ee22c85170a2a0dec1498265119205ec31885f3059e0b0431a417b84ca0a4c22c861b0a2a0e9439b811702f60b3c343877082f70a4c464849d08c609941d2838506f612f4145817b092e0b8c23586350ee11cde4a286a68a2f186c28a83a506f60de428b859f05260994191869501221ac4343c2e30791145e19186a0815702ac39b893b035a1b5a055c73308660dec1bc83230d3a06bc0318517033a022415d82bf048a02aa031c1af02ca018c14d86488cdb107c4a0861b8736186c337866d0ffe17a2336c39b0c3619bc28a8897093e116433483850cda1994149876b0cbe1a1c3cb86728d0f0e6c3328091135919b61cd861b0cde145444b849f086619a41c286570f2e19cc08b864f0d0e237449d8089059a0b3c1da866c8c3701fc28a8897093e11641cd8669039a197c2cf81d10cc9176e0e6807e8b3f0994149859e81230de446a88cd01221ea22cfc2c704e914563b4859e8647232c28a83228b3f0de43af89290b3e1d7c30d874504ca0de449485da8f531ea416e45db88b21d143c28275119e176a30dc933073619dc1bd83790ebe24a449f849f08661bc441c86b51196186c28ac12b0a2924ce3ba875f12660de4494849f08b2107c4a2874512961e144a7c1d100fd252e1cd867711c624de07885da92671d7c1cd867706f220f4494c28f052609fc3a249218afa0b243a1491393461d0a446c045111912fe02384be921707c442c48ad847e22b2036c08100d9223609d83e085af091416b424d849a0b7242fc1a302451ae601f807d80fa003a33dc08111190f8e02583e28cb3012412a465184421cb20f6c1ff03d9181619c83370c3d17b632c86b9034e19ea2f2c659035a06a43284129825217942f681af0c0904a609485eb034e17d233cc83d0cf11b8634386570dbb)) (q (ReplayFast.packedGroup 6 0x1d02085c05902c2042c082838d073e24f424f841f03b2050c02e85c882cb0e7c24f8479094205920a1c38d073e127c20f8583072214aa083c059021615ea082c107020a01640b0838d073e127421487690bae1e1c317878e820f016439080590216041c3908143059615ea0a1c38d073e127c23c82b506d20bbc3c0410b871a1d240824107866e1e02082c0590dd903d6139873c80b30164135810504d6016407a838d073e127c20f81070d6223ec3d7870c820f0a3c470810b03a2041a085c38d073e128424f833311f6125c2b941078dee0a5c38a410583ae073414840f5871a0e7c24f841f1206058402c826b093a0e9c4a78769071a0a4418c81b105be064441a88ef06ea2434138873e81cf0b1c30c405981ce0a8c0c1826b00b21da40e682a5032207ac40d810501ea14542bc81e30cb904161c6836b101206940a181070b5a06f207ac38d073e127c22c8879078a218c2b680f90a49039e15181830e5209ac1c68059073e127c22c83a711320cd4199876901ce0a940c88105101203d41e288630abd03d638880f90b71039e2568769071a0e7c24f841f12060bb418c81b105be0f2402a80e70e5a1df439240e783220414410880d002e072407388ed021603d2151c26b051b075403f41ab84d20e5a0c1c1dd04d5019e0d58067030509ae02c838d073e1274214849f083e1e5c2e9828d035a1e12091c757052e1c0a02cc6bb0a1e20dc33e840d05460bb41c6839d093a118c2528481093e107c1d3890311c6113419a876902461ebc02c86c10da613ac36d82e503c609ac1cb41238a9615442a781230aa9103633e82ed071a20dc1ce84a50902127c20f849d074e238c0eb8769081a245c44d440d92060e9c19a83330d7e13a436486d10a9a0b940f1839700b209ae180826b01f223b407380f5881a03d233ec8370cfa1ba235dc50f0f8207440e6838d0d8a0e7424f8917083e1b1436386bb0f5e1542363c54f11f61b1a3e0c50f071a1f040e586c5073a127c15186e9074e260a3e0c50f122e0e9c1c686e90662226a287c50f00fe1fda287c7f70f821b5c36f850f039a1b32287c3a70a1d1fde3e0838d0d8a20b23e0c38d107a20dc3fb87c0907b253c41e483f84da26641da483d871a20b61ce849f08f223ac37447f788f223ac0e886e88fb70e9c3dec99d11351ede2b582c50ea51d261cf858f895211042c745c98e9217241c8c0f111c50dbe2ed879e851b0e34471836f02122692116c857012d05f619d82c706c9048e132838d05ca25440f1830102fa0a32024c0490459015e1c881228007015c00147a9800a221a25fc0b9097d10861d584208c13182431e467d8746127c23c88ea8bdb19f42e245798e7e0b242bc44618aee0b143b641018202118215ec5290f01025604a85ed057a0e0409545ed812a0afa2f2c5e50bd91a1e343871c8f4f0e9c3c7479f8cbe0b1c33247958a7a0b2c32f46dd8dba19923bec83d0952110423488c305e114d629a898c8edf26ac31283350e9118d631a873c8deb1bd42e2476b85861dba39bc2c900ba117a1b5c8f313490d961b2836b04e91bd616485268dbb0b2429e414b8c460b04318414181be02c208ec11d0282052a362c6df05261b5a358c97b0acd1a9e45f809684bb097412b8032805f00ac01780e28d232324344c49f086606a425843ad875a24e213cc2790ed91a1e163873c8cfb0b1c2dd425f84da0e0a12cc25904be00ca336c89f0dd119762b583c50e6519560d981b500650b7616a82dd019a0afa28fc51f0ebd0eb61d6891e830f0b140c3418f9156063a329c3a5074e1e5231ac2c90aed18762d987068a2b145437d461b8e020b3c37f45b38e121a2c38186410b69066e436819b059a02241da443f8486261a0bdc43f0ca610fc0bd867c887f10fc0d385b30cb915d62ba88908c0f156416586f68b5b00a442a459991c2026e04d80ae8b1f02c42c781348a1f0ccc287457590b20c4228bc3390c0d145616485588a270bac2cc44b5874a1c2204dc09b0161128e09a815902b602c4057819f04ae088c1068245012e25ca24bc3a90b59007e00f800e853f0a4c14f84258592109206dc0b901b51236498837d119910961498862821f043c3d34175884a05d41b683730ae911f631682930c45061e0458186845b08b412a4467874a0eac35e40cb8776032c233446b8056009c16e42478592017443d4215848e08520c6c015031909e613c878488d320f442183b688cf00fc03b800c88cb0a84383446186f60dfc185443b841e2242218c0890875066e0d384310335115e2ac82c50e0110fe2d98690886b06a421a443b8876070221ac1c1087e225a204c3370535066e0d3819a8683058c078834086270b2402e885a85471b5c164855285131cf41988740849710d446e4249813e1a22091c269059e0a22018c2a310b207ac34280310546076442c81e70492231414781df04961e343ae80e90f221c8c1c8812284970a3c0ef824b0f1e1d6c167838704d211a2125c1df051e092c18987150ebe0b0c199849a86270ea4147815f03be0e2c13483130e4a0b3c1448465092e0b8c0ee871c86270ea41618333132d048e134812284971c1c37f87090e0a1bdc1c38269059e048e233840880630a8c0f388590492231401881eb04960a3c3a987730d0a23143b884570626048a22bc8d10ed9048e1bf837b0616) (ReplayFast.packedGroup 6 0x11ea125c459083e08d616487268433110421384370209067e0d1811702ab24bc04b41278452095201dc045024e00ec06b8154832708642d880ed0c0505be3a5862480cb05bc02c81d90326067c136806512e5067e0b781d9033e059410bc33104230cdc390419385da11bc4c48216823f00b408f416f83260bac0b7839b02da045c12f81d9033e0a840b2419f919e24920c9c16f03a61a140c98115013604d405880af0422056c0cf41938736041a0b7c16f046a0d24125824301be0c341cb82f9032607f4414416f862e037c342834905d6090c12d806306220e0c16c88db02dd096e1bc836e846b0bac1a48685051e090c06f88e105b20c441bc827e80030fc42228287046a00044a1425782a60daa126c25d044509260eb810c83cb0e6c4ae81e4841b171416085ce81cf039c31141f5919a24c446a846b019a25520dbc3190f3106ae389870c8307218436b412982e600b2083c2490d0903be19085ec81bf016406f811701be03bc1ae813481df016406f82ed026a0d64111820d0322073c2d981e70305037e04580df01de07d4094819305da041a094c257035503be0fa81b705da064440c87f3025203bc196836483eb037c12d82ed00b20d4418d82eb0d0a24c442941ab9022050206fc40f01160164176819101be073c0d5831b03ea076412641f582e607d434241ab85da0644083c8c70fe5037e0458059081e041c34280b11022083406f4107811601640b98107035612720fac2a710b207d2207c2ed036e064446381af0fdd06ae3ff81ab0c7d0e46219813882e7235c1be8172852b1fb441a424d8ffe0a520d5c3a5035505ce10789310fc60254126415790ba088a09cc8f90339022e15182bb054604e40ab8677035e15fc35a808b0ee9055e09288970952110424f841f035e199c49d81b902e608e40788391037e0704022813b0172055c439841b09ca138c1e043918d06195c2a986e30117022c20742bb822e016209cc2a30576016408b820f0d0a267c1cf849f086604e413688c511aa0b3404488b90d6a06bc49d41398576073c15d80590546083c342811705220a940f5819102710a8e28784eb08e20e7c2548441093a10a4420849f083e17a40b08391030a1804347895f05e2243c1db80bf047204ec02282a28a1f1ffc31f44eb870e0e3427541ab8c7217a431681ab0c6113ae3ff85ea858b18c4162853288ff12b4086847f0e3912b6086847f095a2594287838b09d6226a287c10d08fe12b44b287c50ec913ae1d2847f021a1e12256c33b095a043423f84eb022e0af2275c47f021a18da256c10d08fe126e3748785112e15dc3568483893e12a420f84330882041223fc47f0fda259c0b2447f89360cc4390847f022e0a8223fc47f09361c9223fc49b08fe225c24f841f095211042198695020a1b3223fc54d10e61502206c7550f2d0aee24188cf0936120c15d840d0cc50aee241849b112e1f1424f82bb083e0e4424180590c8211fa24dc483119e0d8a241c5bb12ce0d8e19b816582ca0d8c1b088f688ff045c32541ab85c206aa001c0070005103607884ac873b0a740bd42bb857611fc2064373858e2412124c85904910d962cb87ff0bbd0c86467868685770e4420641c5853a120a086c76903aa01fc086418f82da063c0d1410d83ba1ca40868291091207143e289a70e260a4c199875a821b1de43948321021a269c15d410d86421de41cf84a90882127c219841f021a045c36b869d0e8a04142b343218ef20e7c24f845908661ca408683210576218c1b283330e290d960bd856e8643045c13a886306e60d94190873907390996132879c873b0f142b8436582f6150a190c17b0aa1043608687290ef226a4138889a8577226424d83a7064205ec2c5410d91de07144a68291054a1de41ce849f08b20d9415d8359021913a638482970ebd07d616a88271036208c3d881f50391119624b861888bb0ba40d8417b80ba23f209cc1b7102e206c09c817b03c617921b2c72906ca126c3a242bb875e117443182bb0a4911762c8833b0b7106c60d8807e887f0a744a2440d866e0ce42f3439786921a1412182d906190dd631d83310c6d0dbe175857486d704bc4d789a086d31f3c3a043198a7e1c2a177c3a907561a02172c6471176190a133c2670e690ad619b83b0835f1b840d742a389b2212a150c339066e18620d7c6b50de2069c33b41398cd604e40d7864d0cfd09ce13983370672184a14cc5170df20cec30742738c4a0cec38741e9823607a2138c3a50f4d09ae4b5878a84970d2421f868484930d24289410f821e1e920dec465054206f2087c80303ea201a086c10f0f5a1e8408687ea821f1ff408787e08393186c38441bd8a3a0a643ae41838f6620940fa881e82871dac38f410b82160b0c1658572821715841628716820b2374124889480b30164339810b00b204140a181d706de1b720a1c10b075e016433787ed0b39042e0a1810b020a01643328669053e176c29e4143820a075c085c059074e19bc19887bc820b0164082810b0f3e1e544c781d1107e0224049865b0cae193c12586768217016432f83a706661ef2082c059020a1e7c334838b131e2384147845d0cdd041602c81050fb5041e4ce839e820b0cc4199866080b301641c68105073e127c20f863b12b601642eb4105871a01640b0893d020a042c0eb810700ba)))) (q (q (ReplayFast.packedGroup 6 0x202c011822f044e200c3f48806804700e440780231012012c07a87a4809700e440780231012202c00387a5007e1ae41e8840b00ee255201cc04d100202dc01188090002201400b813f0f7600e402587a5000a013a025c0231012202c0f887a503ee012a027c4850d71013640580d1000e013411f8148809b008c404801d0132201a025c4b31005008e4058953004600f601a810e8047202c01187c3003a001c3d2803f001e0f341ea801b047e098410d80a080371eec3e180a50021000602587c3003a1eec06788030036201c008803d014a028c3ec87d70f4a043c00783cb00da1f4c00080bc80971eec026880b00e6012c3ec87c3014a004402980b300fa01e2025c8090f8600743d2804f100607dc1f6804b0fae028c05d807b0021012e102804b017b0b5c405404f840a012c40587a5009e0b5c3eb404f8f86028c485804e809b0814025c809100a1e9400e801b009a201a00dc0070476088402582608023201c01e801b017a2024403801d0022202c11580988023036c485880701ba1f6400887a481bb036c48587a5009f00741f6804f04360b6410982ab01761f5a06dc0bd100e200c1148809003a02660fc87a48037201410e82270132006a05ec807003a1e9405e83ed009e0f4c10e8455100a033c401803d024d033e0fe8858817b07c40878031901a07ac1838303054a0a9c13e8031070502ee3e180a300a60f2c1fc808d000e02f405d880b1002091448a40cd800e039205fc0a50f7501f620383fb00f901e63e1809f101201e43d240a187fa1eea03cc7c3016601e440387b910161fa44298803055607dc129407d811a01ee155885280ef1f0c00e80cf018e03343e987d90fae027c13d403786b61fea008c037003a0fb400883d11016102c06d4073925e1f5a027c3ed006e12ea023c1ff10190046023801d07da0f341e883d50816006c1ee80a104360042026c22b03f1012e100880c80930d743fd403b83ee229c1f6403586ae2032015c1fb1005008e101880c803b1e94011801d0fb200ac03687d280571e9403987c28047202403d87c2803b01343d240118fae084c402400788d6202c00388030f7600743ec804b0022060c40240118f4a012c008803b100e08ac097802301b9007600e87a48047086c10a401d802200ec403822b025e00d400e84530222093a00ec12f0039004640780110ff61e9402587d9025e00ec403848f08a600761e7804e8023004c005803b100e08ac097803502760124229844f079e0f040c680bf0fae1e943e981f307d9001e3dd880b0076201c115812f000e0f5c1ed83cf08aa00443fd804b0fb2013c3d240079016001c3d2802b100a008c01d8807045604bc01a801d0ff6012c3ec87c300ee029425b83ec803b04bc09d8011101e114c10a83cf0436228c0a7801c805700ec403822b005611441ea807d0ff6012c3dd87d9043a0ff43e1407d8276069c406402b825e00ec4038035049e00a610e87ba800f001c3dd4011825e00ec32c8806800f00ec403880b045604bc01a802b002600443e98007017e0f041f3844f08ea093c10d821d100a0b6415582d3050622c440440118076201c405822b025e00d4015802900fa1f641f187a50ff600140f6818d0fae083400883d308aa1962106c7a50ff604bc01d88070fa207cc1f683d308aa01240d341f380de22aa0f6c12f0076201c01a83cb089e004402487d1034f07b440741838f4a00ec403822b025e087406ec0dd046501f6009803b100e202c03e84bf000a1e9203ec12f006a00ac1e588b1101201f43d2412f8076201c01581f1025e20240f981e7100504be097802b116104be01d810e8223086c10e8215100903d60fb880d03da200a01dc03b06a6203a027c3ed009b01dc3e1403b83f6200c11b804f0ff604ec3dd804d0fb200d407a80130f4a00141e0841b07be0f543fd80dd0fbe00ec3d440f5809a1f6405c846b101503be02c85d881cf044407783930bb604bc1c980ef01ce049409480f5072603bc07381250252060c35989010ddd060e3ff80e681eb1ba4356878310fe03d4348412f81ce1e443ff878482230834489818301de086c07380ed075e054c088839f06ce04bc4ca411182a603b41d7849f0952105420f81110265067e49c81a504ad04be2118417025d056e107893106fa045446a836f0269039e07380ee829725a405740ef8612043407740e781ce0f0c0ad80df07261bbc33a81a70295056e073815b033e069c359419f8f221bbc1a8839282b7039c1e183af02b60d940c186f1070e1e5c376820f0d0a2464375415b82da045c09a815b11e2025c0cf812b048a05221b2c0e707860ebc1b284138fda16a21b2c0e70726103c2448364881f225c21a81a9093e034c1c843c38726176c37487830726176c2c983658b1e0e8a0d3c91311b60e4a0a5c6b3034e0d92073c63d0726052c07381290be6180431f81a9070e0f0c16681b9067a123431d85db0f2e18da1e1c63d0726052c07381290be6129c300439786a6088a1c9c3970c6a0e4c490439783b61ca21c9c8cf0de904460bb81530882104c4d088a1022201dc05b84b886df088c45482b886d70ec421b84b086cb02c405780d308610d460d48351087a10cc48e819c86a31abc44f432d874a0f0a190c03f07790c6615582d484b716542ee80ed0c8509561d88493113506061c98181085a) (q (ReplayFast.packedGroup 6 0x137400b80eb021a01da00bc43312ae004c283810d00ee03c42664013802a005c28384150026043427f813109b100560ec8014802f045c0334015806e0054219806700a6005c033811700e9005e03380170026083c09a87bf0445014e4ab8052802b01b420a84ed002601e400a84d51222133a00ac079082a004c09884d3002e005423682b309ae10cc20180670026255c05384d102e6131a036c4030a0e0054009810d00da1054276801300e604b42674073802e005423682b30a0e043403382e9036201cc00284f880f311b421984ed002a005c27984ef056613ec002850b11ba139a01bc507043600dc03c82c700f6043426d833b089a0e94285407b8866255c035806680f3086c283810d09e500de2838037088601e427a8507088601e419b84a9088210cc276801511ba137c03d87c505960eb4265407b866e128424b84f080cf01ec283850300ce22da03dc5030a0e01ec033c4870942019a03dc07b0a021da427f407b802e0ca42844079802e004c19b821e80e710cc20180150026255c039407792ae139a03ac46d0866005400b807712ae01d203bc43312ae137a03ac2b309c101ce05384c880db135405385db098d019e02383a280a7045c26e404f929e039a01cc0590546045c027833712322674011839f093e10cc01c86eb107219c2027c7ff01be1864027805905da045c029861c807300e401b406184da045c04d405381be26741cf84a509021c5432f8053060a16ea029c08b006e037c0304037809e037c0738007006e1bdc0e28714806f001c02780e700b21ffc1768337006e183408b85b2809f074c033804f01be014c366406b822e008a033c6df009f074c027406180ca1c7a029c0070716167c14983a0809f039c1b180df03560e8c24f87ff0c320aec21980df009e21cc34a404f8cc620e434c404d83c20822025c58700ba1d32023c0470096164c00782908097011c1b483310529011e023824903a622d445d812280930af42948210808f039c14788e1008e039c0e581d1083222cc3cb87ca808f011c073828f116a13a413f8263070e1e5c073804904921db4427871c8093075c030404781ce01240738047049209e2023c04711661e5c20c404781ce176c02380610ebe20ec3ad404982161edc023c29703960722021c16110ea06b44918109030101064498022807b0cc4469403b88f203c4179403980ca022a01bc29d0629007600e86a6806b0a740be40318732019a015c4830d8100a6073839d000d008e359802301ce001c35a86d50d41008e010802303a21ab2011c6b30046233c2d440238d6600840e583630d29008601180210bb6043435940238a8a1acc01180e7000e22740bd40238d660924010c68b0d66008414b86a080431acc1d1849f0042008c35640218d5a008435980290a8a01740ec800680531a0c3ff83a30b1e17ca011c199061d008635986950d5a0cdc209401f843612b200ec0050459006e02e817480330cec1df401180ca11fa002c1d9000a004400e81db039e008400c8651023900660108005012a088c478835304ba077c09481470f460c3400d82b904c6006400f4021841e0254111811904b900761ab801d044500660738779073e127c22c8019089a0594329401f8f1217340f185b68033039c3b7801908fa09d200ec34f0022077c002820f03b6073c18d809706561e4c1bd837f10d20c42008c0e7000a00441ac834f06ae076c0e7831b044610ec04b832b0f2605b402c80ef0322096c17286ef02a61f9200dc09502ad00460e7823d0021006629a876f066a0ce414f876280230a441528830800b00441058019056e083c09a835502b222941ac80d10256246c0808191048601640f78001000a1e2200cc117012e004604a822302260972007c1cd0219001e3a280070e821d0c0738387112e1f14252828909021da439f873305fe075437d40078e861b5c3a2800710e61a72003c007022e188a003c00706721cf419d81db0e19001e3a180e70f8a1d12002c2fd1055000600080470f4a000400e81fb03ce201c112800503f22022002c0310003001c00287d90032030c40187a5000207dc33d88088003001c00d8001100a200c00e87f108920f4c00780410091001e003809d00221eea003c01b000a1f6400c80c300022014401801d000e03843d28081101200ec3dd401b800a1f6400c80c3000e038c00287d90032030c00d8081000a03343ec401b813a200c404828110161eec00287d90032030c42e801080331f4c4018001100a1f0c00e87a5003200f400d87f080331e9400c87d3100600143ec82871016031c00f885d021d007e0008805100608bc00e801f100e010c128800e803f001445687d88037111c22483f707a6007c0354019803200d44034019800200a440240058036008c06987c3003a00e402581f1000a1f4c02880190bc60fcc1f5802b004201d4404808700be09bc154402b804600143e980190f8601440008805046202e400b801d111600fc3d24019850e00aa002c7a5101a00643eb8005007200044028023046202e400b801d06420324003813700660904407813b006d00663d2803f0f86001401c8001100a008c11880b9002e007415680cb07760ffc1fc83d9004a101409b80d902a21fec0ae812500321eea025c0390f4a008c05c801d007e12dc0074039817e1f0a011c001100a) (ReplayFast.packedGroup 6 0x10fc0e7801880e30cdc17a406b828a04d2033c7ff008e127c22c841f000e08d42994061800e15dc4638580806f1a9401b4055893e011a029c047093e107c05b404f8016181424b828b0c3d009601c80038dd21e1433781ad02c2013c28d80250f8e1f2447a849d095201c4001404f8cde01bc0918025093a12a4001c8410852000a022c6451342177a001c7c902c20e340c28441074a1f1c23481ad097a192403b82f110ce08e409d80b905f603ec022806700060f22012c8c90cf100861d2802080171dd4012806b0ee6002c02c845d0ed900963b9803900171dcc01287ff001600943b9806b12c2013c029877310e61b92029c00b004a0cd4092831d0ee601ac040802d009e1aa2012c02500e6008a012c63100d6002c18e8773032e029c01283af0662015401ec01d022605b4126808f036a217a012c773008e127c208800b13360e1c01287970eed00963b6800b0ee60e94035806501ce00f2005c773008e12a4220849d10821294240849f086605e41c3806b013a009403a80530bfe17c421a889f0c1624b405c813b008a08e400540538ee6011c03a806b00c211743ff805280c301d40128773008e12a4220806080eb0094035802d00d600943b9845d0c621ffc3b640618dce1aac31984c30ba1014e37286890d51009603c876d004a076402981170ee1014e029877310e6008a029c7730d960cdc4238080804b01ac251802500f21dcc023849f074a1db4029811700ea1c6a029c69306e61a6a012c07900c1002e0d48739033a0dc40b58169011a10041ff847300a600941a3800b060101860cb806b0ee6011c24f84330946022c03080be81171dcc035840f0dca0cdc36540798ee6003c035407586e61cea039c77300d6225c24f8433029500ce0b686550346046404780328057127c219873880430084015406b8dc615cc3b9806b0ef61dc4023849f11f61c5c3ba807301ce00a401e8019039a1db2039c5730ee2011c24f88fb0e2e075c206876c80d71dd42b9877300e609242b9876d0ffe011c318848300d501ce003829f0ea501b6198899a80ab1f1419986170d26029c38c400982f2022c374817901161e1402a81ad02f201641c6839f037224ec24e84a9085211040df813b047206b418e890f017201141a3843908e601b4039800902fd01560bc808b071a0e7c2548441093a10a42528481035a06e41a1893b09fa15dc48781bf01ae035403c83f50ba603e4317817f06e2059c4a18300806309b41914013835a10ac21e84c110ce126401881bf12be0edc09e804505a2004a015c44d0762130403b40218762109c22684c108560e3c1708949076e240c0d6868f12be12441968055068a0d0c038828500e9006604f870300fe027c381801901ce075c30340198e0e006401084b5008e127c2268705066a1832010c707013e1c0c00c80a7012204342ed81d70e0e011c24f841f0e1200843b480b10b4e00aa058c54b0142156a048c0a70d1a04340eb84a30dfa1444048855c813f006438384b5008e128404f83bf06621c1204fc09f0e0d018621a80d30191006600c87030e0e00e400c8707096a011c25080610e1202c41df8703066e02c438380470952156436186f70432008c0b680050dfe03dc38040b18e0e1c0c04fc8cf0b6901863838019013e01840ec860d022e02ec0588701041e0e5c0ad40bb8f561d3c207889c81631c1c02380bb093d01863838019013e033c03080cd054e1662030c70700321c0c0668065013e0344030829912321842030c7070e0601942cc80610162045447781410e560304225818881a31c1c00c809f019f045c30640cd8e0e006402384a10e0612d407383bf066e1bda064c1a90271027e3ff870280331c1c25a8047093e128420f80c900fe16d40768177013e181c00c409f8e0e011c24f841f0b6a1f9c03f809f000a008204fc5590e0e011c24f85b509521104236870108ae1b0c45086ff0392027c47f40cb85d225ba064c94d0916183200cc0190ded031e049883e80370b2400d40c3853a001a05fc12105de113205ec29d078902ee2578006816f231c02040b38a8e0cd429740a3872a099204dc10d03ba029c16d872301461acc073809b126a155c055c1a906d5028e16d86bd014616341898750814f122c17b81d505ce044c081848b03b604340ee80a70522166c2ec40a783ba0a92051c73106661e6a050c33f0c15026e199878c80ef0edc4af8239035a05842208427078e06fc0e088e310ce011405c8076810f021c4da8098810f00d40438099036606d418b834904b20d7c438891e8133001423f4087800a021a04ac539078a189a043c47f0366047a01ac0050ed2011c2548441093e116423f8035075a021a01ac47f1272069402384a908821ffc38180350d9e26842de4035808e127c22c8035067605bc36c819f0b8d021e2fc85fb0bfa16942fb400f801e01fa040c047093e11343e283a90ee901f60ed810c808f0e8c023839f07120e2c1c2889709d2122428f876705f20c5c0ec80aa80f709541b0836d1111004e00983bc80f3004c44640038026000a03bc01301f901d6009894680e7004c1f2406d80260f9a012c0130049019e00983e080a7004c07f40378956008a00bc77f0ba603e4337401588ba00b2009c5070026127c00a40138026141c00ac897073e0e2c27b4013802a004c21989570a0e))) (q (q (ReplayFast.packedGroup 6 0x940148021018e0162018c035008e00c4038806d006a008c1a08032806305b4018800b00c609a4427804080e3075c4a7809a800300044574037800200da036c0010f05019e000851c80cb00040db4063800203a2030c00108cd017600088e880b300044b14055800222f2029c00112f9012e0008504808f00043ae404580021bba020c0010e4500f60008564807700042be403580021e32019c0010bb100b600085e08057000431e4029800219d2013c0010e6100960008790803f00043a8401980021a5a00bc0010a91004600085aa801f00042c6400980021702001c26d0015000603e80110f0a0004011801110e61ba2000c00f0002117400c40018012000c008819111de005c00040098032236c008800f003e011c24f846d022e05b413c8025034a068c04481d30011009602384a90882004449d802a803f003c08b8029004a05b4001831b003e0044013837711de00b40c7818b0246166a016c02900060064477831b006a007a013c019001e00a4012800311de00ec19e834d069600b401981a5004e05040ca403b805200940b68003003223bc0078047093e11b418d801f00220cbc10288e7006a26d40d1800b038609e4044881311821d8201ac86b015221143d1402d808e12a42208011037200ae02286f2805301fc00cc47f0052073400c800f0052075c0018629093e116406180e705d200ac00340298022126c0078117005100ae21f82750016098c0fa4029805600a400880030c52127c20f8060805700a40088637005211fc0e58047093e107c001831b0022007c07687e70056001413c82d50ff100ae0e5801903d21adc3fa81e30d4500a6015801f01da011c24f841f008211fc015821b000a0734005801903ae00a42bf801f01da039c03d80c3008e00b42b5402b88fe07340eb8609000e0f1429940098016039c13c82b111fe099a001c00f06921da40158003006a018c0044035802219ba001c00f05d600ac12187690022000c18b830a805700ac0b6815f008e127c219876900221ab401e87848057014c0258769001e0e6c17583830d0a08141318047093e11b4008803504be002c3e5802a806b0e6c175838304c6011c073803b00aa0c5c01a810680ab021c0f2405383b2003c175839b0706098c023849f08da1da400880e706921a1421d82050056002a025c00f0ed2045c0088047093e10cc3c2802302c600f639c86e88077127c236801100161a14102802b84f20aba007c02b021a075c01e8023005604340e68019005200ac00f803b001e00f408680530916011c24f841f05ee0b7c3b48895093a01540258569014615c202ac03b075e21cc00386d50dbd014e023849f083e073400c81d70186014c3f380950ed20154298853b014214da02ac49f083e169c0034053816602f42f783350d3d00f6007803b0056029c01e89a9014e011c24f8459039a001400c800b053a09dc02e8882807b00ac01e81d7000d00f601580a7135200ea007c00f005500ee015810d008e127c01d8081089a001416d403b805600e60eb80e6805b1274420849f08da00b401c402b805600443c2402b802200ac3c0402d859e262c18f8990805700ac016805902da00442bb8897093e23ec38e8757000a002c23080f6805b00440158577112e12a4220849f0866107c01181050dd100ae016802b007600f402c403b805a01240088785112e127c329805902da113407380310f9500b601580110f0a008c44b84a90882004409a814d0cd900ae0168052803f00ac023849f08b2149c00f8007084a172a00fc02b08fe075c00f402b8022003c2e9401f8ba6004600f85890076004407885d4802300ac02a80108077011c24f847900e2007e00f80550d99007e00f80550e49007e4398023003e016444b849f08220154015803b00ce24ec39082cd00da231423f806504d5019e02a802b00b2225c24f841108da069448d80890e4201b419283b308fe019404987590016050c47f403b807606940aa891a807724ec1668096803f045c00f402b81ce015401587c50fda0d8c2e1402b803e0154023849f083e019c015801f00aa0cc419b803b0b7e045c2d1403b808e00ec24f406786620cdc39785c3124e045c34c402b808e19040b1802b0b5d0156023849f007611e447580550bad015e0f588590d0901560ec806700aa0064023849f08b2015c10788f080cf04d400f4057801610fc0034055808e127c2c2801f007611e447580550396039c003849f08b2107c176824b0ac6148c296852b02e200ac08b852080ab128c00f404f8572002a026c3b50015007e3ff801f009e17d402780550ffe0132027c01f00460bb40238055083e058c449802b0325013620f89270b2d00e624e84631082127c2368991059e013409f8880803f007c01c8066803f00e4027847f063a072c00f80050ffe0064023849d08c6210424f846d0c7e0b1400580731102143409f89850c5a0136134805710fa01344c54073801626cc31f404f8072013c00583a9008e127c17687ff058a0dd4226404f813200e6027807305da00e43ff80e7008e05b431587c504e604a400580f70c41013e46d81d90072011c250849f001605b43ff8465009e0ebc19b80f70c2901ce039826f00cd01ce01c87ff005a011c254844100e601d400583ad0c0101d613780e705560a840404073808e127c22c81730016) (ReplayFast.packedGroup 5 0x1c0e5800f003a004c02b8025008a002c18c805d103a003413f8379020e0c6c419400d813a001c13782a700de1f3404280830f6a1f743ea803f016a014402f83e907de0fc41e8806900860032009c00f000e072c005823d022a168400f81410632017415381bd105d003e0128045000e004c036801d00462404015400b80160074010800b003a00e2005c04500920004030800b000a01b4026800f007a005c19b80aa809b01240058005009a0004030806d009e009c19b89370841013e10c82b500810136024800100c2002c002806d00320cdc1df801100c611da024c025006f00ac1d28031800a01aa005c00b000e072c1d283a904e20154032400b80160014036802f8e8e00aa005c00b000200dc036400b804a01dc0184003800e000c026800b059a014c1dc83310069007e001805305ba00560298014803703b401540158006013a003c045000e039c00f83ab085e223c0b187390049001e00380150045001e00f8007003600ea00fc02f003e0cec015401f803e0102017c01f005e0124146809a805f007c065802e803f01cc03a81cf03b601b41988035075e058c03c801f0e9e1cdc22f800f00b6045403385a1028101e603a819703b601b401b807500ef06a4022407583b601b419c8031005501ce0ed806d067200aa018c0230003045c1388001014e01b401a833100b200ec0038031048d016608b805880ab014c3424039805601b419c802301e6071a00ac001002a007601c805500da01cc00e83a90e8d00e60ec8007007201ca02ac055003901ce000802a8073007416083a9007201ae3a3806c8073000400a401d807202ba000c01d014e01b408b803505c601ac01c82170002068c009838101ce002c102832680d70074020802500d6045c01a406b814e01b419b801d00aa0e94426820712f2011a00ec117003a044c126808f015d018e078806c80bb0174012405585860102005c2bf0015014e107800a8073024c0054005800a00e4029400580a60154002804b80da0ebc011803301e2071a017c06d066e0102014c3a50049000600081a1005e02b408b80a7009204d40a68035034a0e9c02988510089000608b81a1005e02b40028055006a0e9c053802900da0cc41df886f08b6001c0008562805f018c017806b022e00d400980e7009501ae0538062805f00bc0354063818a06ea02cc0130052014c01a8071009722ec036403181e200ca014c071006a01b4009800500aa22ea009c1d900250086022802306a20092009c03500e201b41988031004201140238041004a06bc28c800b005206bc04e81610096008c0cd80d30722004a010c045006200d4038806d0662)) (q (ReplayFast.packedGroup 3 0x94015800300120cec0204003874a00ac00180050762110424a84170066006c43d8153114204cc052803a801300040eb800680070a34000c06d000e000402c801d000a00a4017400180c2012c000800300210006022800100da002c19b80270012018c20e400b808a01b414d80ab0059000e030800100da102400c4001800200ac0058003075200c2000c001008a003401281a9004500360008003001a0094023818700450036005803a8007009400580070006016401b4003804a008c03b800b00c200140368815000e000c044819d086e13141d8887706620b3400a80348017004c007801d000e002c08d801e8017) (ReplayFast.packedGroup 0 0xc0008007091625340384003808a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15601 : (runProg 6 (evenMask 217) (s15601,get4 s15601 0) p15601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s15601 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z7588 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u98 Z1856 98),Z3447,(R (R (R Z5240 u48 48) u96 96) u112 112)⟩,⟨Z579,Z2194,Z3789,(R Z5513 u96 96)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z2637 u52 52),(R (R Z4655 u48 48) u112 112),(R (R Z5680 u48 48) u112 112)⟩,⟨(R Z1363 u28 28),(R u121 Z2963 121),Z5042,(R (R Z5839 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z7757 u28 28) u52 52),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u98 Z1951 98),Z3566,(R Z5268 u107 107)⟩,⟨Z654,Z2262,Z3860,(R (R (R Z5552 u48 48) u107 107) u112 112)⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2731,(R Z4907 u84 84),(R (R Z5734 u48 48) u112 112)⟩,⟨(R u85 Z1487 85),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5102 u84 84) u96 96),(R (R Z6802 u68 68) u82 82)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z2013 71),Z3619,Z5299⟩,⟨(R u71 Z733 71),(R u62 Z2354 62),Z3882,(R Z5588 u96 96)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z2839,Z4968,(R (R Z5770 u48 48) u112 112)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3326,(R (R Z5146 u84 84) u124 124),(R (R Z7086 u74 74) u82 82)⟩⟩,⟨⟨Z493,(R Z2078 u112 112),Z3715,Z5458⟩,⟨(R Z806 u112 112),(R u57 Z2509 57),Z4391,(R (R (R Z5624 u96 96) u107 107) u127 127)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z2938 57),(R (R Z5005 u48 48) u112 112),(R Z5802 u107 107)⟩,⟨Z1767,Z3385,(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z7497 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7593 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1894,Z3471,Z5248⟩,⟨Z599,Z2210,Z3806,(R (R Z5520 u96 96) u127 127)⟩,⟨Z971,Z2660,(R (R (R Z4671 u48 48) u112 112) u127 127),(R (R (R Z5692 u48 48) u112 112) u127 127)⟩,⟨Z1388,(R u57 Z3020 57),(R Z5052 u124 124),(R (R (R Z5845 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7764 u28 28) u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1984 7),Z3572,(R Z5275 u124 124)⟩,⟨(R (R (R Z700 u70 70) u74 74) u110 110),(R (R Z2294 u112 112) u124 124),Z3864,Z5560⟩,⟨Z1089,(R Z2745 u21 21),(R Z4915 u84 84),(R Z5741 u124 124)⟩,⟨Z1557,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5108 u48 48) u84 84) u112 112),(R (R Z6816 u52 52) u68 68)⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z2021 71),Z3651,Z5419⟩,⟨(R u71 Z742 71),(R u62 Z2367 62),Z4067,(R (R Z5599 u96 96) u107 107)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R u120 Z2852 120),(R Z4977 u124 124),Z5775⟩,⟨(R u1 Z1677 1),Z3341,(R Z5153 u84 84),(R (R Z7136 u28 28) u74 74)⟩⟩,⟨⟨Z514,(R u57 Z2095 57),Z3722,(R (R (R Z5474 u48 48) u107 107) u112 112)⟩,⟨(R u1 Z821 1),(R u121 Z2538 121),(R Z4427 u96 96),(R (R (R Z5632 u48 48) u96 96) u112 112)⟩,⟨(R u57 Z1253 57),(R u57 Z2942 57),(R Z5020 u127 127),(R (R Z5812 u107 107) u124 124)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3412,(R (R Z5215 u48 48) u112 112),(R Z7517 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z7628 u52 52),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1911,Z3505,Z5253⟩,⟨Z629,Z2244,Z3825,(R Z5531 u127 127)⟩,⟨(R (R Z996 u28 28) u52 52),Z2665,(R Z4782 u124 124),Z5712⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R u57 Z3030 57),(R Z5063 u84 84),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7828 u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1992 7),Z3589,(R (R Z5285 u48 48) u112 112)⟩,⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z2318,Z3874,(R (R Z5568 u48 48) u112 112)⟩,⟨(R (R Z1101 u21 21) u30 30),(R u62 Z2777 62),(R Z4924 u96 96),(R (R Z5752 u124 124) u127 127)⟩,⟨Z1571,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5121 u84 84) u96 96),(R (R Z6844 u28 28) u68 68)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2053 u56 56),Z3690,Z5426⟩,⟨(R u71 Z751 71),Z2418,Z4199,(R Z5603 u96 96)⟩,⟨Z1187,(R u120 Z2910 120),(R (R Z4982 u96 96) u107 107),(R (R Z5788 u124 124) u127 127)⟩,⟨(R u98 Z1752 98),Z3355,(R Z5168 u84 84),(R (R Z7172 u52 52) u74 74)⟩⟩,⟨⟨Z547,Z2140,Z3739,(R (R Z5489 u48 48) u112 112)⟩,⟨(R u26 Z879 26),(R (R Z2582 u52 52) u58 58),Z4559,(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127)⟩,⟨(R u26 Z1296 26),(R u57 Z2946 57),(R (R Z5028 u107 107) u127 127),(R (R Z5819 u48 48) u112 112)⟩,⟨Z1818,Z3422,Z5227,(R (R Z7527 u28 28) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R (R Z7739 u28 28) u52 52),(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R Z1923 u69 69) u97 97),Z3534,(R (R Z5261 u48 48) u112 112)⟩,⟨(R (R Z647 u69 69) u73 73),Z2251,Z3837,(R Z5541 u127 127)⟩,⟨(R u85 Z1064 85),(R u120 Z2704 120),(R (R (R Z4869 u48 48) u107 107) u112 112),Z5726⟩,⟨(R (R Z1469 u21 21) u30 30),(R u57 Z3034 57),(R Z5088 u84 84),(R (R Z5868 u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1997 7),Z3613,(R (R Z5293 u48 48) u112 112)⟩,⟨(R u7 Z714 7),(R (R Z2342 u110 110) u125 125),Z3878,(R Z5580 u127 127)⟩,⟨(R u7 Z1135 7),(R u62 Z2790 62),Z4933,(R (R Z5761 u48 48) u112 112)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z3234 u64 64),(R Z5138 u84 84),(R (R Z6955 u70 70) u82 82)⟩⟩,⟨⟨(R u26 Z446 26),(R u120 Z2062 120),Z3708,(R Z5438 u96 96)⟩,⟨Z779,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z4227 u48 48) u112 112),(R Z5611 u96 96)⟩,⟨(R u120 Z1212 120),(R u128 (R u120 Z2922 120) 128),(R (R Z4995 u48 48) u112 112),(R (R (R Z5797 u48 48) u107 107) u112 112)⟩,⟨(R u98 (R u66 Z1756 66) 98),Z3376,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R Z7413 u28 28)⟩⟩,⟨⟨Z559,(R (R Z2161 u34 34) u58 58),Z3776,(R Z5498 u127 127)⟩,⟨Z926,Z2613,(R (R Z4623 u48 48) u112 112),Z5657⟩,⟨Z1341,(R u121 Z2956 121),(R (R Z5037 u48 48) u112 112),(R Z5827 u127 127)⟩,⟨Z1836,Z3441,(R Z5236 u96 96),(R (R Z7564 u52 52) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7590 u28 28),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u98 Z1858 98),Z3452,(R Z5241 u96 96)⟩,⟨Z582,Z2196,Z3801,(R (R (R Z5514 u48 48) u96 96) u112 112)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2642,(R (R Z4659 u48 48) u112 112),(R (R Z5687 u48 48) u112 112)⟩,⟨(R Z1364 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5043,(R (R (R Z5841 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7759 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1974 u70 70) u110 110) u118 118),Z3568,(R (R Z5270 u48 48) u112 112)⟩,⟨Z657,Z2283,Z3861,(R Z5553 u107 107)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2740,(R (R Z4908 u84 84) u96 96),(R (R (R Z5736 u48 48) u112 112) u124 124)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5104 u84 84),(R (R (R Z6804 u52 52) u68 68) u82 82)⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z2016 71),Z3620,(R Z5301 u124 124)⟩,⟨(R u71 Z736 71),(R u62 Z2356 62),Z3883,(R (R (R Z5591 u48 48) u96 96) u112 112)⟩,⟨(R u71 Z1161 71),Z2842,(R Z4970 u107 107),(R (R (R Z5772 u48 48) u112 112) u124 124)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3333,(R (R Z5147 u84 84) u127 127),(R (R Z7097 u28 28) u74 74)⟩⟩,⟨⟨Z503,Z2083,Z3716,(R Z5463 u127 127)⟩,⟨(R (R Z808 u96 96) u112 112),(R u57 Z2512 57),(R (R Z4393 u48 48) u112 112),(R (R (R Z5625 u48 48) u96 96) u112 112)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z2939 57),Z5008,(R Z5803 u107 107)⟩,⟨Z1773,Z3386,Z5208,(R (R Z7499 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7594 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1899,Z3472,(R Z5249 u107 107)⟩,⟨Z609,Z2212,Z3808,(R (R Z5525 u48 48) u112 112)⟩,⟨Z973,Z2661,(R Z4691 u127 127),(R (R Z5707 u124 124) u127 127)⟩,⟨Z1389,(R u57 Z3021 57),(R Z5053 u127 127),(R (R (R Z5846 u48 48) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7768 u28 28) u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1986 7),Z3574,(R Z5276 u127 127)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z2295,Z3866,Z5562⟩,⟨Z1092,(R u85 Z2761 85),(R Z4917 u84 84),(R Z5746 u127 127)⟩,⟨Z1559,(R u62 (R u57 Z3131 57) 62),(R (R Z5113 u84 84) u124 124),(R (R Z6829 u28 28) u68 68)⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z2022 71),Z3668,Z5420⟩,⟨(R u71 Z745 71),(R u62 Z2368 62),Z4083,(R Z5600 u96 96)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R u120 Z2854 120),(R Z4979 u96 96),(R Z5777 u124 124)⟩,⟨(R u98 Z1749 98),Z3351,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R (R Z7143 u52 52) u74 74)⟩⟩,⟨⟨Z515,(R u57 Z2097 57),Z3733,(R (R Z5480 u107 107) u127 127)⟩,⟨(R u1 Z825 1),(R u121 Z2544 121),(R Z4431 u96 96),(R (R (R Z5633 u48 48) u96 96) u112 112)⟩,⟨(R u57 Z1254 57),(R u57 Z2943 57),(R (R (R Z5022 u48 48) u107 107) u112 112),(R (R (R Z5816 u107 107) u124 124) u127 127)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u107 107),Z3413,(R Z5221 u127 127),(R Z7518 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7630 u52 52),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1919 u69 69) u97 97),Z3515,Z5258⟩,⟨Z635,Z2245,Z3830,Z5534⟩,⟨(R u85 Z1051 85),(R u120 Z2693 120),(R (R Z4819 u48 48) u112 112),Z5713⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R u57 Z3031 57),(R (R (R Z5066 u48 48) u84 84) u112 112),(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7830 u52 52),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u7 Z1993 7),Z3591,Z5288⟩,⟨(R u7 Z707 7),Z2320,Z3875,(R (R (R Z5570 u48 48) u112 112) u124 124)⟩,⟨(R Z1102 u30 30),(R u62 Z2780 62),(R (R Z4930 u48 48) u112 112),(R (R (R Z5754 u48 48) u107 107) u112 112)⟩,⟨Z1590,Z3231,(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R (R Z6846 u28 28) u52 52) u68 68)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z2054 u48 48) u56 56),Z3691,(R Z5431 u96 96)⟩,⟨Z758,(R Z2423 u48 48),Z4211,(R (R Z5608 u96 96) u107 107)⟩,⟨Z1193,(R u128 (R u120 Z2912 120) 128),(R (R (R Z4984 u48 48) u96 96) u112 112),(R (R (R Z5789 u48 48) u107 107) u112 112)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z3359,(R (R (R Z5172 u48 48) u84 84) u112 112),(R Z7217 u28 28)⟩⟩,⟨⟨Z548,Z2149,Z3756,(R (R Z5490 u48 48) u112 112)⟩,⟨(R u26 Z882 26),(R (R (R Z2584 u34 34) u52 52) u58 58),Z4567,(R (R Z5642 u96 96) u127 127)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u57 Z2947 57),(R (R Z5029 u48 48) u112 112),(R (R (R Z5821 u48 48) u112 112) u124 124)⟩,⟨Z1823,Z3424,(R (R Z5228 u48 48) u112 112),(R (R (R Z7529 u28 28) u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),(R Z7750 u28 28),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1924,Z3545,Z5262⟩,⟨(R (R Z651 u69 69) u73 73),Z2252,Z3854,Z5543⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R (R Z2716 u84 84) u124 124),(R (R Z4883 u48 48) u112 112),Z5728⟩,⟨(R Z1470 u30 30),(R u121 Z3059 121),(R (R Z5089 u84 84) u96 96),(R (R Z5871 u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z2007 71),Z3614,(R (R Z5294 u48 48) u112 112)⟩,⟨(R u7 Z719 7),(R (R Z2344 u110 110) u125 125),Z3879,(R Z5583 u127 127)⟩,⟨(R u7 Z1139 7),(R u62 Z2792 62),(R Z4936 u127 127),Z5764⟩,⟨(R (R Z1603 u96 96) u127 127),Z3317,(R (R (R Z5141 u48 48) u84 84) u112 112),(R (R Z6961 u28 28) u70 70)⟩⟩,⟨⟨(R u26 Z456 26),(R u120 Z2068 120),Z3710,(R (R Z5447 u48 48) u112 112)⟩,⟨(R Z780 u48 48),(R (R Z2451 u112 112) u127 127),Z4231,(R Z5612 u96 96)⟩,⟨(R u120 Z1224 120),(R u120 Z2923 120),Z4997,(R (R (R Z5798 u48 48) u107 107) u112 112)⟩,⟨(R u98 (R u66 Z1757 66) 98),Z3380,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R Z7449 u28 28)⟩⟩,⟨⟨Z561,(R (R Z2162 u34 34) u58 58),Z3778,(R Z5502 u127 127)⟩,⟨Z932,Z2626,Z4627,(R (R Z5665 u48 48) u112 112)⟩,⟨Z1353,(R u121 Z2957 121),(R (R Z5038 u48 48) u112 112),(R Z5834 u127 127)⟩,⟨(R u98 Z1845 98),Z3443,(R Z5237 u96 96),(R Z7578 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1871,Z3469,(R (R Z5246 u96 96) u127 127)⟩,⟨Z591,Z2202,Z3803,(R Z5516 u96 96)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z2645,(R (R (R Z4665 u48 48) u112 112) u124 124),(R (R Z5689 u48 48) u112 112)⟩,⟨(R Z1365 u28 28),Z3018,(R Z5046 u127 127),(R (R (R Z5842 u48 48) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z7761 u28 28) u52 52),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1977,Z3569,Z5271⟩,⟨Z663,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3862,(R (R Z5558 u107 107) u127 127)⟩,⟨Z1076,(R Z2741 u21 21),(R (R Z4912 u84 84) u107 107),(R (R (R Z5737 u48 48) u112 112) u127 127)⟩,⟨Z1553,(R u62 (R u57 Z3125 57) 62),(R Z5105 u84 84),(R (R Z6808 u28 28) u68 68)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z2018 71),Z3642,(R Z5302 u127 127)⟩,⟨(R u71 Z739 71),(R u62 Z2358 62),Z3886,(R (R Z5597 u96 96) u127 127)⟩,⟨(R u71 Z1163 71),Z2843,(R (R Z4972 u48 48) u112 112),(R (R (R Z5773 u48 48) u112 112) u127 127)⟩,⟨(R u1 Z1672 1),Z3337,(R (R (R Z5150 u48 48) u84 84) u112 112),(R (R Z7128 u28 28) u74 74)⟩⟩,⟨⟨Z509,(R u57 Z2086 57),Z3718,(R (R Z5466 u48 48) u112 112)⟩,⟨(R (R Z809 u96 96) u112 112),(R u57 Z2518 57),(R (R Z4395 u48 48) u112 112),(R Z5626 u96 96)⟩,⟨(R u57 Z1248 57),(R u57 Z2940 57),(R Z5010 u124 124),(R (R Z5806 u107 107) u127 127)⟩,⟨Z1787,Z3388,(R Z5209 u96 96),(R (R Z7512 u28 28) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R (R Z7595 u28 28) u52 52),(R Z162 u2 2),(R Z162 u2 2)⟩,Z1900,Z3488,(R (R Z5251 u48 48) u112 112)⟩,⟨Z621,Z2213,Z3823,Z5528⟩,⟨Z976,Z2662,Z4774,(R (R Z5710 u48 48) u112 112)⟩,⟨Z1392,(R u57 Z3022 57),(R (R Z5056 u124 124) u127 127),(R (R (R Z5848 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7778,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1987 7),Z3575,(R (R (R Z5278 u48 48) u107 107) u112 112)⟩,⟨(R (R (R Z702 u70 70) u94 94) u110 110),Z2310,Z3868,(R (R Z5566 u48 48) u112 112)⟩,⟨(R (R Z1097 u21 21) u30 30),(R u85 Z2764 85),(R (R Z4920 u84 84) u127 127),(R Z5748 u124 124)⟩,⟨Z1560,(R u62 Z3182 62),(R (R Z5114 u84 84) u127 127),(R Z6835 u68 68)⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z2023 71),Z3672,(R Z5422 u107 107)⟩,⟨(R u71 Z746 71),Z2401,(R Z4135 u84 84),(R (R (R Z5601 u48 48) u96 96) u112 112)⟩,⟨Z1182,(R u120 Z2855 120),(R Z4980 u96 96),(R Z5782 u127 127)⟩,⟨(R u98 Z1750 98),Z3352,(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z7155 u74 74)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R u121 Z2115 121),Z3735,(R (R Z5481 u48 48) u112 112)⟩,⟨(R u26 Z875 26),Z2560,(R (R (R Z4443 u48 48) u96 96) u112 112),(R (R (R Z5634 u48 48) u96 96) u112 112)⟩,⟨(R u121 Z1274 121),(R u57 Z2944 57),(R Z5024 u107 107),(R (R Z5817 u48 48) u112 112)⟩,⟨(R (R Z1816 u67 67) u107 107),Z3415,(R Z5222 u96 96),(R (R Z7520 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7693 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1920 u69 69) u97 97),Z3528,(R Z5259 u107 107)⟩,⟨Z641,Z2246,Z3833,(R (R Z5535 u48 48) u112 112)⟩,⟨(R u85 Z1053 85),Z2695,(R (R Z4842 u48 48) u112 112),(R (R (R Z5718 u48 48) u107 107) u112 112)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R u57 Z3032 57),(R (R Z5071 u84 84) u124 124),(R Z5859 u127 127)⟩⟩,⟨⟨⟨Z334,(R Z7852 u52 52),Z334,Z334⟩,(R u7 Z1995 7),Z3593,(R Z5290 u124 124)⟩,⟨(R u7 Z710 7),Z2321,Z3876,(R (R (R Z5571 u48 48) u112 112) u127 127)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R u62 Z2781 62),Z4931,(R Z5755 u107 107)⟩,⟨Z1591,(R Z3232 u64 64),(R (R (R Z5131 u48 48) u84 84) u112 112),(R Z6866 u68 68)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z2055 u48 48) u56 56),Z3696,(R (R Z5434 u96 96) u107 107)⟩,⟨Z761,(R (R (R Z2448 u107 107) u112 112) u127 127),Z4215,(R Z5609 u96 96)⟩,⟨Z1203,(R u128 (R u120 Z2913 120) 128),(R Z4986 u96 96),(R (R Z5795 u107 107) u127 127)⟩,⟨(R u98 (R u66 Z1754 66) 98),Z3373,(R (R (R Z5173 u48 48) u84 84) u112 112),Z7275⟩⟩,⟨⟨Z553,(R (R Z2157 u34 34) u58 58),Z3757,(R (R (R Z5492 u48 48) u112 112) u124 124)⟩,⟨(R Z887 u2 2),(R (R (R Z2586 u34 34) u52 52) u58 58),(R Z4587 u127 127),(R (R Z5646 u96 96) u127 127)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R u57 Z2948 57) u58 58),Z5032,(R (R (R Z5822 u48 48) u112 112) u127 127)⟩,⟨Z1825,Z3425,(R Z5234 u127 127),(R (R Z7550 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),(R Z7751 u28 28),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1928,Z3563,Z5264⟩,⟨Z652,Z2256,Z3858,(R (R Z5544 u48 48) u112 112)⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z2719,(R (R (R Z4887 u48 48) u112 112) u124 124),(R (R Z5732 u48 48) u112 112)⟩,⟨(R (R Z1471 u21 21) u30 30),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z5095 u48 48) u84 84) u112 112),(R (R Z6795 u68 68) u82 82)⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z2010 71),Z3615,(R (R (R Z5296 u48 48) u112 112) u124 124)⟩,⟨(R u7 Z720 7),(R (R Z2345 u110 110) u125 125),Z3880,(R (R Z5586 u124 124) u127 127)⟩,⟨(R u7 Z1148 7),Z2825,(R (R Z4959 u48 48) u112 112),(R (R Z5768 u48 48) u112 112)⟩,⟨Z1614,Z3318,(R Z5142 u84 84),(R (R Z6997 u28 28) u70 70)⟩⟩,⟨⟨(R u26 Z459 26),(R u120 Z2072 120),Z3712,(R Z5453 u127 127)⟩,⟨Z785,(R (R (R Z2452 u107 107) u112 112) u127 127),Z4379,(R (R Z5615 u96 96) u124 124)⟩,⟨(R (R Z1229 u84 84) u96 96),(R u128 (R u120 Z2924 120) 128),Z4998,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124)⟩,⟨(R u98 (R u66 Z1758 66) 98),Z3382,(R (R Z5181 u84 84) u124 124),Z7471⟩⟩,⟨⟨Z564,(R u98 Z2164 98),Z3780,(R Z5509 u96 96)⟩,⟨Z940,Z2632,(R (R Z4649 u48 48) u112 112),Z5668⟩,⟨Z1355,(R u121 Z2961 121),(R (R (R Z5040 u48 48) u112 112) u124 124),(R (R Z5837 u124 124) u127 127)⟩,⟨(R u98 Z1846 98),Z3445,(R (R Z5238 u96 96) u107 107),Z7584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7592 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1879,Z3470,Z5247⟩,⟨(R (R Z593 u68 68) u74 74),Z2207,Z3805,(R (R Z5519 u96 96) u124 124)⟩,⟨(R (R Z968 u67 67) u84 84),Z2647,(R (R (R Z4667 u48 48) u112 112) u124 124),(R (R (R Z5691 u48 48) u112 112) u124 124)⟩,⟨(R Z1366 u28 28),(R u57 Z3019 57),(R Z5050 u127 127),(R (R Z5843 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7763 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1981 7),Z3570,Z5273⟩,⟨(R Z677 u30 30),(R (R (R Z2293 u107 107) u112 112) u124 124),Z3863,(R (R Z5559 u48 48) u112 112)⟩,⟨Z1088,(R Z2744 u21 21),(R (R (R Z4914 u48 48) u84 84) u112 112),Z5739⟩,⟨Z1554,(R u62 (R u57 Z3129 57) 62),(R (R Z5106 u84 84) u107 107),(R Z6814 u68 68)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z2019 71),Z3647,(R Z5308 u124 124)⟩,⟨(R u71 Z740 71),(R u62 Z2365 62),Z4055,(R Z5598 u96 96)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z2848 u56 56),Z4975,Z5774⟩,⟨(R u1 Z1675 1),Z3339,(R Z5151 u84 84),(R (R Z7134 u28 28) u74 74)⟩⟩,⟨⟨Z512,(R u57 Z2089 57),Z3719,Z5467⟩,⟨(R u1 Z814 1),(R u121 Z2535 121),Z4399,(R Z5628 u96 96)⟩,⟨(R u57 Z1251 57),(R u57 Z2941 57),(R (R Z5014 u48 48) u112 112),(R (R Z5810 u107 107) u127 127)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z3390,Z5211,(R Z7515 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z7596 u28 28),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1905,Z3503,Z5252⟩,⟨Z628,Z2242,Z3824,(R Z5530 u124 124)⟩,⟨Z982,Z2664,(R Z4775 u107 107),Z5711⟩,⟨Z1393,(R u57 Z3029 57),(R (R Z5060 u84 84) u96 96),(R (R (R Z5849 u48 48) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7827,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1990 7),Z3579,(R (R Z5283 u107 107) u124 124)⟩,⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),Z2316,Z3873,(R (R Z5567 u48 48) u112 112)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R Z2766 u118 118) u125 125),Z4923,(R Z5749 u127 127)⟩,⟨Z1566,(R u62 Z3191 62),(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),(R (R Z6837 u52 52) u68 68)⟩⟩,⟨⟨(R u71 Z370 71),(R Z2052 u48 48),Z3689,(R (R Z5424 u48 48) u112 112)⟩,⟨(R u71 Z749 71),Z2413,(R Z4151 u84 84),(R Z5602 u96 96)⟩,⟨Z1183,(R u128 (R u120 Z2909 120) 128),(R Z4981 u96 96),(R Z5785 u127 127)⟩,⟨(R u98 (R u66 Z1751 66) 98),Z3353,(R (R (R Z5165 u48 48) u84 84) u112 112),(R (R Z7170 u52 52) u74 74)⟩⟩,⟨⟨Z546,Z2136,Z3737,(R (R Z5488 u48 48) u112 112)⟩,⟨Z877,(R (R (R Z2581 u34 34) u52 52) u58 58),Z4531,(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u57 Z2945 57),(R Z5025 u107 107),(R (R Z5818 u48 48) u112 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z3417,Z5225,(R (R Z7522 u28 28) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7737 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1922 u69 69) u97 97),Z3531,Z5260⟩,⟨(R (R Z646 u69 69) u73 73),Z2250,Z3835,(R Z5540 u124 124)⟩,⟨(R u85 Z1058 85),(R u120 Z2698 120),(R (R Z4861 u48 48) u112 112),(R (R Z5725 u48 48) u112 112)⟩,⟨Z1447,(R u57 Z3033 57),(R (R Z5072 u84 84) u127 127),(R (R Z5862 u124 124) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1996 7),Z3596,(R (R Z5292 u48 48) u112 112)⟩,⟨(R u7 Z713 7),Z2336,Z3877,Z5572⟩,⟨Z1129,(R u62 Z2789 62),Z4932,(R Z5757 u107 107)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z3233 u64 64),(R (R Z5136 u84 84) u124 124),(R (R Z6879 u52 52) u68 68)⟩⟩,⟨⟨(R u1 Z402 1),(R u120 Z2059 120),Z3707,(R (R (R Z5436 u48 48) u96 96) u112 112)⟩,⟨Z770,(R (R Z2449 u107 107) u112 112),Z4223,(R (R (R Z5610 u48 48) u96 96) u112 112)⟩,⟨(R Z1205 u56 56),(R u128 (R u120 Z2921 120) 128),(R (R Z4989 u96 96) u124 124),(R (R (R Z5796 u48 48) u107 107) u112 112)⟩,⟨(R u98 Z1755 98),Z3375,(R (R (R Z5174 u48 48) u84 84) u112 112),(R Z7322 u28 28)⟩⟩,⟨⟨Z557,(R Z2159 u58 58),Z3763,(R (R (R Z5493 u48 48) u112 112) u127 127)⟩,⟨Z917,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z4619 u107 107) u127 127),(R (R Z5656 u48 48) u112 112)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2955 121),(R (R Z5036 u48 48) u112 112),Z5823⟩,⟨Z1827,Z3427,(R Z5235 u96 96),(R (R Z7562 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z304 7),(R (R Z7752 u28 28) u52 52),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1949 u34 34),Z3564,(R Z5267 u127 127)⟩,⟨Z653,Z2258,Z3859,Z5547⟩,⟨(R u85 (R Z1073 u69 69) 85),Z2722,(R (R (R Z4888 u48 48) u112 112) u127 127),(R (R Z5733 u48 48) u112 112)⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5100 u84 84) u124 124),(R (R (R Z6796 u28 28) u68 68) u82 82)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2012 71),Z3616,(R (R (R Z5297 u48 48) u112 112) u127 127)⟩,⟨(R u7 Z723 7),(R (R Z2346 u110 110) u125 125),Z3881,(R Z5587 u96 96)⟩,⟨(R u7 Z1149 7),Z2836,Z4960,(R (R Z5769 u48 48) u112 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3321,(R Z5144 u84 84),(R (R Z7025 u52 52) u70 70)⟩⟩,⟨⟨(R Z462 u2 2),(R u120 Z2075 120),Z3713,(R (R Z5457 u48 48) u112 112)⟩,⟨Z795,Z2507,Z4383,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112)⟩,⟨Z1235,(R u120 (R Z2927 u118 118) 120),(R Z5003 u107 107),(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127)⟩,⟨Z1765,Z3384,(R (R Z5182 u84 84) u127 127),(R (R Z7491 u28 28) u82 82)⟩⟩,⟨⟨Z578,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3783,(R (R Z5512 u96 96) u107 107)⟩,⟨Z943,(R Z2634 u52 52),(R (R Z4651 u48 48) u112 112),(R (R (R Z5673 u48 48) u107 107) u112 112)⟩,⟨(R Z1362 u28 28),(R u121 Z2962 121),(R (R (R Z5041 u48 48) u112 112) u127 127),(R (R Z5838 u48 48) u112 112)⟩,⟨(R u98 Z1847 98),Z3446,(R Z5239 u96 96),(R Z7586 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15601 ok15601)
