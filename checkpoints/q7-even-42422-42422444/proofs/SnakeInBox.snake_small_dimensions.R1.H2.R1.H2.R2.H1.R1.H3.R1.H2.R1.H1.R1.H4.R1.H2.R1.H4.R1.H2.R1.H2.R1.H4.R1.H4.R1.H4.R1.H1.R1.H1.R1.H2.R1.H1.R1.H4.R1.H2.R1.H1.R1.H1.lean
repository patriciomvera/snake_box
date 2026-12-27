import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s12499 : Store4 := (node (node (node (node (node (lf 90117) (lf 52232641372183) (lf 3539321) (lf 125358687682646)) (node (lf 51129505521677) (lf 15369789603) (lf 131950456012912) (lf 999907975236206600)) (node (lf 12819226795) (lf 1657386792662171728) (lf 94563637493800) (lf 8781541988576371720240)) (node (lf 1646665) (lf 3326217) (lf 1008923970718318646) (lf 1646665))) (node (node (lf 188423) (lf 66526426865737) (lf 123154362793995) (lf 15704457322)) (node (lf 53330676293661) (lf 128108608643239) (lf 1080958476085461020) (lf 1071953475719790614)) (node (lf 131953275027600) (lf 9445818464107209818288) (lf 94562295398444) (lf 8781560015069509140550)) (node (lf 129207314768067) (lf 3522861) (lf 15301640256) (lf 129207314768067))) (node (node (lf 11543879818) (lf 15034196186) (lf 11543085063) (lf 2416099336)) (node (lf 26940786663461) (lf 13355929156955920744490) (lf 13422362652) (lf 114355115524128)) (node (lf 35738356211759) (lf 8121147479) (lf 125355869110316) (lf 35738356211759)) (node (lf 14966972615) (lf 3359067) (lf 1080981565829988416) (lf 14966972615))) (node (node (lf 3288473609) (lf 53332287299617) (lf 15301640203) (lf 891803990382395400)) (node (lf 90673421238059478307651620) (lf 16175177957) (lf 128649974677532) (lf 882796792335859750)) (node (lf 55531042054213) (lf 2105581) (lf 109956800512054) (lf 55531042054213)) (node (lf 1728595) (lf 3457387) (lf 109959216529480) (lf 1728595)))) (node (node (node (lf 155659) (lf 122060220809414) (lf 3416479) (lf 128657491050586)) (node (lf 2214846487) (lf 15772442787) (lf 117653515862044) (lf 999913472794427400)) (node (lf 16040583343) (lf 141303419363561) (lf 5637668904) (lf 1071953475720118320)) (node (lf 48933703852103) (lf 3293455) (lf 123153356161078) (lf 48933703852103))) (node (node (lf 1630343) (lf 52232909840411) (lf 229387) (lf 117655797940308)) (node (lf 15235080355) (lf 8781695141208057757862) (lf 5637586972) (lf 1071965570347876374)) (node (lf 34638307581975) (lf 811091) (lf 11543248940) (lf 999907975236354118)) (node (lf 5436465227) (lf 3440961) (lf 983104) (lf 5436465227))) (node (node (lf 1302673) (lf 105784551419033653416149022) (lf 1105984) (lf 5905760264)) (node (lf 1400875) (lf 1062978719843958954) (lf 688156) (lf 127554489204772)) (node (lf 1441187619047702576) (lf 974903) (lf 11543707692) (lf 1441187619047702576)) (node (lf 53331750412361) (lf 3440993) (lf 1053968763756265536) (lf 53331750412361))) (node (node (lf 11879456909) (lf 123710025212113) (lf 117656804573268) (lf 891809487940616200)) (node (lf 96768634470540) (lf 62129856929895) (lf 1035945568885194780) (lf 8781541983078813581350)) (node (lf 125357748953282) (lf 210014640652382) (lf 14362001462) (lf 125357748953282)) (node (lf 6107619411) (lf 3408241) (lf 8634058121173113978952) (lf 6107619411)))) (node (node (node (lf 77978150488493595035746308) (lf 53332287348821) (lf 3359103) (lf 128657893703776)) (node (lf 6375596055) (lf 1062977070778040516) (lf 94562295316508) (lf 15569977352)) (node (lf 62125695672361) (lf 132507057856689) (lf 15301640232) (lf 891820484265033796)) (node (lf 44535120437257) (lf 3277079) (lf 109956800512064) (lf 44535120437257))) (node (node (lf 352267) (lf 999919527894007962) (lf 9060679708) (lf 125352379449428)) (node (lf 56628003282983) (lf 132506789404901) (lf 524316) (lf 8781541976481743814682)) (node (lf 1556650) (lf 2023635) (lf 1035922479140831276) (lf 999913472794493008)) (node (lf 6375989319) (lf 3227975) (lf 125351037141056) (lf 6375989319))) (node (node (lf 1302663) (lf 123710025162911) (lf 1008916276754251848) (lf 108856349032456)) (node (lf 15772016811) (lf 7315742765) (lf 15301640220) (lf 936857579513495588)) (node (lf 13356277955) (lf 1693419988264583256) (lf 8265105209906579554348) (lf 13356277955)) (node (lf 132506252353743) (lf 3424613) (lf 117661166649416) (lf 132506252353743))) (node (node (lf 1812127763) (lf 140752589668560) (lf 1008923973335646294) (lf 104459510726664)) (node (lf 3288719399) (lf 7449960527) (lf 1053962166686400540) (lf 7305766433879904206896)) (node (lf 1630279) (lf 3260675) (lf 15704342582) (lf 1630279)) (node (lf 102762974726248130400632900) (lf 3391859) (lf 14362001492) (lf 102762974726248130400632900)))) (node (node (node (lf 2483101701) (lf 66526963769431) (lf 3473791) (lf 131956697071716)) (node (lf 35736342749213) (lf 61029808136231) (lf 963864884028997660) (lf 792724797103849494)) (node (lf 132503030849709) (lf 132506789224625) (lf 128649974677544) (lf 936856480538820676)) (node (lf 114362699792580) (lf 3244321) (lf 109959216431168) (lf 114362699792580))) (node (node (lf 1400971) (lf 6510321749) (lf 123154362794024) (lf 1008923972329013334)) (node (lf 95668720124038) (lf 131957033582792) (lf 126450682822684) (lf 91265370996768)) (node (lf 4362575917) (lf 958565) (lf 109962706092076) (lf 4362575917)) (node (lf 14027448519) (lf 3424597) (lf 8053751872) (lf 14027448519))) (node (node (lf 1695903) (lf 1843297) (lf 1106004) (lf 114354578292744)) (node (lf 33538393350187) (lf 13429734148749317144620) (lf 983068) (lf 7674638259462424887334)) (node (lf 13624729795) (lf 893021) (lf 5637668918) (lf 13624729795)) (node (lf 1008921229322158224) (lf 3457383) (lf 13422755912) (lf 1008921229322158224))) (node (node (lf 10256777044239291965446) (lf 7181492323) (lf 1035951068658057312) (lf 999906875724562440)) (node (lf 11879702695) (lf 1080995317913600174) (lf 1080990361923141660) (lf 7674737344151785357360)) (node (lf 127008023060679) (lf 3514795) (lf 123151745450038) (lf 127008023060679)) (node (lf 1761367) (lf 3424633) (lf 15435874388) (lf 1761367))))) (node (node (node (node (lf 155653) (lf 103367511432038939215151126) (lf 3187075) (lf 131955757547606)) (node (lf 10478164998020239958042) (lf 15772475619) (lf 4295295004) (lf 127556636950536)) (node (lf 16040452267) (lf 1657386792662171696) (lf 94566053412904) (lf 936845485422542896)) (node (lf 44535120453701) (lf 3162383) (lf 1035945568885194806) (lf 44535120453701))) (node (node (lf 319495) (lf 66526963769417) (lf 9060024348) (lf 16107110512)) (node (lf 10625612834976808796176) (lf 135805726957799) (lf 94566053412892) (lf 936857579513495574)) (node (lf 131953275011216) (lf 9445818463007429755056) (lf 11543167020) (lf 936857580050448454)) (node (lf 981897982089117834) (lf 3359031) (lf 15435874368) (lf 981897982089117834))) (node (node (lf 81605370723245044590002182) (lf 1826911) (lf 11543085067) (lf 91262015422472)) (node (lf 22542605918217) (lf 131407411765419) (lf 109956800512028) (lf 792724797103849508)) (node (lf 4362592311) (lf 8121147447) (lf 126455380754476) (lf 4362592311)) (node (lf 16040714439) (lf 3391835) (lf 117655797940288) (lf 16040714439))) (node (node (lf 5435957257) (lf 12986944728738600517712) (lf 15436144742) (lf 936839987327189000)) (node (lf 90673421238059478307651596) (lf 16175177901) (lf 131948912214044) (lf 7674737338654227218470)) (node (lf 55531042021381) (lf 2105565) (lf 1008916274136809526) (lf 55531042021381)) (node (lf 5839167571) (lf 3342701) (lf 8265105225299742343240) (lf 5839167571)))) (node (node (node (lf 548875) (lf 135254830145746) (lf 3441021) (lf 131956025983066)) (node (lf 6375612447) (lf 13134604257418382426180) (lf 131948911853596) (lf 127557308121096)) (node (lf 1450033) (lf 132507192074449) (lf 117653516058664) (lf 891817185730150462)) (node (lf 44535120453641) (lf 3326223) (lf 125352379449398) (lf 44535120453641))) (node (node (lf 9740061023700435124228) (lf 12765570287955625000986) (lf 117656804573212) (lf 1053965465221333076)) (node (lf 124256223805603) (lf 9076843046387410583718) (lf 123151745204252) (lf 114355115524118)) (node (lf 11437512784544503578662) (lf 679987) (lf 94563637657644) (lf 127556637098054)) (node (lf 5436465223) (lf 3522881) (lf 117653516222528) (lf 5436465223))) (node (node (lf 1433745) (lf 123710025195735) (lf 9328820288) (lf 2416181256)) (node (lf 11745468587) (lf 1941613) (lf 14362001436) (lf 891809487940616228)) (node (lf 1441187619047702560) (lf 7986798647) (lf 963864884029325356) (lf 1441187619047702560)) (node (lf 62128917192777) (lf 3490145) (lf 1080990361923141696) (lf 62128917192777))) (node (node (lf 14026940557) (lf 141302345490641) (lf 119855827861588) (lf 936845484885409800)) (node (lf 129754184655018) (lf 7584211051) (lf 1053959967663112220) (lf 936839987864404006)) (node (lf 125357748953282) (lf 210014640652350) (lf 14630469686) (lf 125357748953282)) (node (lf 14698602707) (lf 3457393) (lf 8634085142770878251080) (lf 14698602707)))) (node (node (node (lf 1597575) (lf 48934106603593) (lf 3383707) (lf 131956428636256)) (node (lf 12819095707) (lf 129757943210210) (lf 900814488306286620) (lf 130849266401288)) (node (lf 62126769446957) (lf 132507057660081) (lf 15704342568) (lf 8191246189211708604484)) (node (lf 48933166948361) (lf 3293463) (lf 963880277192015936) (lf 48933166948361))) (node (node (lf 614411) (lf 1810525) (lf 109960223064104) (lf 1053968763756265556)) (node (lf 56628540153895) (lf 128108608659657) (lf 5637668892) (lf 91262015537184)) (node (lf 1556634) (lf 1859795) (lf 1053936877918748716) (lf 127557308186704)) (node (lf 7449731143) (lf 3260743) (lf 126450682986560) (lf 7449731143))) (node (node (lf 1433735) (lf 122610245099679) (lf 1026930675263766600) (lf 114354578259976)) (node (lf 15771984035) (lf 7584194661) (lf 15435874332) (lf 108857557303332)) (node (lf 13624713411) (lf 206716307161204) (lf 1053936878858616876) (lf 13624713411)) (node (lf 132506252353737) (lf 3457381) (lf 123158724870216) (lf 132506252353737))) (node (node (lf 3422740499) (lf 140752589652176) (lf 1080981567373705302) (lf 891820483057057800)) (node (lf 3154468903) (lf 7449960495) (lf 1026943867054456860) (lf 855780692129726512)) (node (lf 56630687899719) (lf 3285391) (lf 16107044918) (lf 56630687899719)) (node (lf 12544308438262711230546) (lf 3252619) (lf 14630469716) (lf 12544308438262711230546)))) (node (node (node (lf 4630585349) (lf 66526426882121) (lf 3506559) (lf 15301804132)) (node (lf 53328528793629) (lf 13208400242012121219110) (lf 1008900880973791260) (lf 855780690384781334)) (node (lf 132503030833297) (lf 141303419117745) (lf 131948912214056) (lf 999906875724726340)) (node (lf 127556839325892) (lf 3162407) (lf 688192) (lf 127556839325892))) (node (node (lf 1663115) (lf 6510321693) (lf 131950455947304) (lf 1080981566367072342)) (node (lf 1035923583015338118) (lf 131957033566408) (lf 128649974513692) (lf 936857579513495584)) (node (lf 4362575901) (lf 958549) (lf 11543412780) (lf 4362575901)) (node (lf 14966989007) (lf 3490133) (lf 981902372551442496) (lf 14966989007))) (node (node (lf 1695919) (lf 53332690018385) (lf 14362402902) (lf 5905874952)) (node (lf 33538124898341) (lf 16175177963) (lf 117653516222492) (lf 792724799788285990)) (node (lf 14161633475) (lf 892989) (lf 123151745286198) (lf 14161633475)) (node (lf 1080978823360086160) (lf 3359083) (lf 963880277192114248) (lf 1080978823360086160))) (node (node (lf 1269787) (lf 15504023779) (lf 123154362990688) (lf 127556502716424)) (node (lf 12819243183) (lf 1076488969238724782) (lf 128650914381852) (lf 891809489148756016)) (node (lf 7896134315035445444742) (lf 3178761) (lf 126450682986550) (lf 7896134315035445444742)) (node (lf 52232775721031) (lf 3449251) (lf 15704342612) (lf 52232775721031))))) (node (node (node (node (lf 286725) (lf 103367511405016791359471638) (lf 3375485) (lf 14362280022)) (node (lf 10478164998020038606860) (lf 15504007363) (lf 327708) (lf 1071965570347876360)) (node (lf 12819226791) (lf 1657386792661942320) (lf 8053506088) (lf 999895880608448560)) (node (lf 48933166964805) (lf 3244303) (lf 1035951066443415606) (lf 48933166964805))) (node (node (lf 581639) (lf 12691900407449987498056) (lf 109960223064092) (lf 1008923970718318676)) (node (lf 2617548835) (lf 131407277777063) (lf 4295409692) (lf 108857557303318)) (node (lf 34638307680279) (lf 958563) (lf 94566053494828) (lf 1044949476047454278)) (node (lf 1053955576127045770) (lf 3350935) (lf 15704342592) (lf 1053955576127045770))) (node (node (lf 1187979) (lf 6510338135) (lf 109960223064118) (lf 96760244649992)) (node (lf 26940786663433) (lf 1071986469458690250) (lf 963880277192015900) (lf 891803990382395428)) (node (lf 12819218590) (lf 974951) (lf 128654404042796) (lf 12819218590)) (node (lf 16040845519) (lf 3277151) (lf 1026943867054456896) (lf 16040845519))) (node (node (lf 5436088337) (lf 12986944728738600517664) (lf 1106040) (lf 91265370996744)) (node (lf 90673421238059478307602444) (lf 15906676909) (lf 8053751836) (lf 891803991590617126)) (node (lf 125907571876035) (lf 1941725) (lf 109959216431158) (lf 125907571876035)) (node (lf 6107603027) (lf 3285391) (lf 8634040106774604464200) (lf 6107603027)))) (node (node (node (lf 286739) (lf 135254360342726) (lf 3473789) (lf 14630715482)) (node (lf 2080595991) (lf 13134604257418382426148) (lf 8053391388) (lf 1071971067906097160)) (node (lf 35737416622121) (lf 132507192074417) (lf 8053588008) (lf 936853182003937342)) (node (lf 48933166964745) (lf 3162391) (lf 131949449314358) (lf 48933166964745))) (node (node (lf 9740205138888510980100) (lf 122610379350171) (lf 126452897726492) (lf 123153356161108)) (node (lf 55528088969251) (lf 9076870068535266164902) (lf 8053506076) (lf 1044942876024799258)) (node (lf 11437512780695877238806) (lf 13651122103079349665842) (lf 963864884029161516) (lf 1071965570348023878)) (node (lf 6376005711) (lf 3547567) (lf 119852807913536) (lf 6376005711))) (node (node (lf 1695889) (lf 123710025195679) (lf 117656804573248) (lf 91262015504392)) (node (lf 11611234467) (lf 7584194667) (lf 14630469660) (lf 96762929217572)) (node (lf 1441187618913386528) (lf 16577781975) (lf 1008900880974118956) (lf 1441187618913386528)) (node (lf 53331750363153) (lf 3514795) (lf 131949449314368) (lf 53331750363153))) (node (node (lf 14027202705) (lf 123709958095056) (lf 123154362794068) (lf 96762929217544)) (node (lf 129753983303820) (lf 7584211047) (lf 1080981565829988380) (lf 999890383050309670)) (node (lf 15302435010) (lf 210014640521278) (lf 15033172022) (lf 15302435010)) (node (lf 14430134467) (lf 3482023) (lf 1008916275747618888) (lf 14430134467)))) (node (node (node (lf 1597603) (lf 66526426882133) (lf 3408255) (lf 15033368672)) (node (lf 14966579355) (lf 129757741859012) (lf 11543085084) (lf 91262015537174)) (node (lf 35737416572945) (lf 141303419314385) (lf 16107044904) (lf 1044943978355015748)) (node (lf 48933703852041) (lf 3391773) (lf 1008916274136809536) (lf 48933703852041))) (node (node (lf 1155211) (lf 6241869909) (lf 1105960) (lf 128650914381908)) (node (lf 88858040197222780681601030) (lf 132506789404873) (lf 117653516058652) (lf 96760244764704)) (node (lf 12752076954) (lf 16510632146) (lf 1080958476085624876) (lf 1071971067906162768)) (node (lf 7449862223) (lf 3375445) (lf 128649974677568) (lf 7449862223))) (node (node (lf 1695879) (lf 1008928926440472734) (lf 1080973870792310856) (lf 5905842184)) (node (lf 8633859947400709554314) (lf 7584194605) (lf 15704342556) (lf 114355115524132)) (node (lf 14161584323) (lf 1693419988264583256) (lf 1080958476622889004) (lf 14161584323)) (node (lf 123709085524113) (lf 3359079) (lf 125357748158536) (lf 123709085524113))) (node (node (lf 10256632915856606773254) (lf 6913040483) (lf 117656804851798) (lf 936856480001851400)) (node (lf 4228243495) (lf 132507192090855) (lf 1053965465221333020) (lf 882802289893998640)) (node (lf 98530627489893313900199942) (lf 3318163) (lf 983094) (lf 98530627489893313900199942)) (node (lf 12544308438262509879364) (lf 3375481) (lf 15033172052) (lf 12544308438262509879364)))) (node (node (node (lf 4630814725) (lf 53332287332425) (lf 3539327) (lf 15436021862)) (node (lf 35736342732817) (lf 13208400238163494748198) (lf 1035922479140667420) (lf 891809487940616214)) (node (lf 97318457409680) (lf 9445818464107210014928) (lf 123153356161064) (lf 127556502880324)) (node (lf 127557309112518) (lf 3309863) (lf 14362001472) (lf 127557309112518))) (node (node (lf 1155085) (lf 6241820701) (lf 9060679720) (lf 130849736343584)) (node (lf 126455045701766) (lf 1925227) (lf 131948912050204) (lf 108857557303328)) (node (lf 4094009373) (lf 991351) (lf 117659287601196) (lf 4094009373)) (node (lf 13893198023) (lf 3359063) (lf 1008923970718318656) (lf 13893198023))) (node (node (lf 7600842271574581133446) (lf 53332690018337) (lf 15033491552) (lf 15569551368)) (node (lf 33538393350181) (lf 15906726117) (lf 125351037141020) (lf 8191147093527231856678)) (node (lf 1613893) (lf 761917) (lf 8053588022) (lf 1613893)) (node (lf 1080987069898670224) (lf 3391851) (lf 1008916274136907848) (lf 1080987069898670224))) (node (node (lf 14698143899) (lf 15772459235) (lf 125353386246244) (lf 936857579513495560)) (node (lf 16040468655) (lf 1974385) (lf 131949449314332) (lf 8191246178216592326704)) (node (lf 8486430125394151096454) (lf 3227913) (lf 131948912214070) (lf 8486430125394151096454)) (node (lf 52232775720983) (lf 3473785) (lf 16107044948) (lf 52232775720983))))) (node (node (node (node (lf 548869) (lf 122609976631495) (lf 3391869) (lf 125358956118106)) (node (lf 10478164998020239958028) (lf 15504007331) (lf 5637472284) (lf 114355115524104)) (node (lf 16040452263) (lf 1657386792527724592) (lf 524328) (lf 127555160703024)) (node (lf 40136939708425) (lf 3260687) (lf 1080987063388209206) (lf 40136939708425))) (node (node (lf 1368199) (lf 1794139) (lf 1105948) (lf 1053959967663112276)) (node (lf 11476983971) (lf 9076870068535266394310) (lf 442396) (lf 999907975236206614)) (node (lf 30239992635415) (lf 974947) (lf 900814488306450476) (lf 8781587036667273412678)) (node (lf 1053962173398212746) (lf 3408193) (lf 16107044928) (lf 1053962173398212746))) (node (node (lf 1187975) (lf 6376087639) (lf 1105974) (lf 108856348950536)) (node (lf 26940786647049) (lf 1071986469458690218) (lf 109959216431132) (lf 91265370996772)) (node (lf 35738356162593) (lf 974935) (lf 131952938975276) (lf 35738356162593)) (node (lf 1712209) (lf 3318163) (lf 123153356161088) (lf 1712209))) (node (node (lf 5436219409) (lf 12986944728738332016672) (lf 983051) (lf 127554489204744)) (node (lf 130304007577771) (lf 1957999) (lf 1026938369496236060) (lf 8191246172719034187814)) (node (lf 13423386818) (lf 17181802716) (lf 688182) (lf 13423386818)) (node (lf 5704933395) (lf 3375473) (lf 963880279473832008) (lf 5704933395)))) (node (node (node (lf 548883) (lf 135254830145734) (lf 3539325) (lf 125359358771296)) (node (lf 4228112407) (lf 128108474425541) (lf 94561624227868) (lf 122052099637256)) (node (lf 35737416605737) (lf 132507057856721) (lf 688168) (lf 7674737355146901635140)) (node (lf 48933703852101) (lf 3227927) (lf 13422362688) (lf 48933703852101))) (node (node (lf 221195) (lf 999920078253867210) (lf 131950455947292) (lf 1080989262411497556)) (node (lf 55528357437477) (lf 9076870067985174806694) (lf 109955995140124) (lf 891797394520850458)) (node (lf 12819194011) (lf 2023651) (lf 1008900880973955116) (lf 1044957172628963398)) (node (lf 7449747535) (lf 3162439) (lf 123151745450048) (lf 7449747535))) (node (node (lf 1433739) (lf 123710025162959) (lf 963880280480464968) (lf 96760244731912)) (node (lf 15772000427) (lf 7315742821) (lf 15033171996) (lf 127555160375332)) (node (lf 4765294659) (lf 16577773782) (lf 1080958476085788716) (lf 4765294659)) (node (lf 123709085573321) (lf 3391845) (lf 13422461000) (lf 123709085573321))) (node (node (lf 114361021636748) (lf 140752589668572) (lf 9060679764) (lf 127555160375304)) (node (lf 129754184654988) (lf 7449960551) (lf 117655797940252) (lf 891806190613872682)) (node (lf 15302459589) (lf 17248952545) (lf 15301640246) (lf 15302459589)) (node (lf 14698569923) (lf 3359091) (lf 1026930674257133640) (lf 14698569923)))) (node (node (node (lf 106663500660870) (lf 53332287348809) (lf 3441023) (lf 128658162139236)) (node (lf 14966841503) (lf 129757943210180) (lf 94563637493788) (lf 96760244764694)) (node (lf 62126769446953) (lf 141303419314353) (lf 983080) (lf 1044946177378304068)) (node (lf 1044949476249747652) (lf 3522845) (lf 1035937872303685696) (lf 1044949476249747652))) (node (node (lf 1269899) (lf 6241869853) (lf 117656804573224) (lf 131949449314388)) (node (lf 88859811084653856798556166) (lf 132506789388489) (lf 123151745286172) (lf 792724797103849504)) (node (lf 1392794) (lf 991349) (lf 94566053576748) (lf 127558247759960)) (node (lf 14027448523) (lf 3391829) (lf 131948912214080) (lf 14027448523))) (node (node (lf 1433759) (lf 1004422578034032798) (lf 109960223457352) (lf 108856349065224)) (node (lf 26941055131685) (lf 7315693613) (lf 16107044892) (lf 7305703377987562766374)) (node (lf 15235326147) (lf 206716307144792) (lf 524342) (lf 15235326147)) (node (lf 132506252353681) (lf 3408231) (lf 128656283091016) (lf 132506252353681))) (node (node (lf 10256777031044682629126) (lf 7181475939) (lf 1026943869403299936) (lf 107758045659144)) (node (lf 11879702699) (lf 132507192090831) (lf 123153356161052) (lf 1044942877501194288)) (node (lf 98531217785703672605851654) (lf 3482023) (lf 117653516222518) (lf 98531217785703672605851654)) (node (lf 12544308438262711230532) (lf 3408249) (lf 15301640276) (lf 12544308438262711230532)))) (node (node (node (lf 73735) (lf 66526963769429) (lf 117656804573195) (lf 131957099724906)) (node (lf 53328528777233) (lf 131407277777123) (lf 1053936877918584860) (lf 96762929217558)) (node (lf 131953275027628) (lf 9445818464107210014896) (lf 131949449314344) (lf 1044957172494745668)) (node (lf 129207314800843) (lf 3391789) (lf 15033172032) (lf 129207314800843))) (node (node (lf 9664831626) (lf 15101305051) (lf 900814492534374444) (lf 1071961172771455038)) (node (lf 126455515504774) (lf 13355938164705535475754) (lf 8053587996) (lf 1071965570347876384)) (node (lf 1564735) (lf 8121147495) (lf 123156845821996) (lf 1564735)) (node (lf 14966972619) (lf 3342681) (lf 1035945568885194816) (lf 14966972619))) (node (node (lf 2214731785) (lf 53332689952801) (lf 15301640199) (lf 792724797103849480)) (node (lf 26941055082509) (lf 15906726061) (lf 126450682986524) (lf 1044931881713664038)) (node (lf 55531042021443) (lf 1711431637323710524) (lf 13422362678) (lf 55531042021443)) (node (lf 8855446076609906933904) (lf 3441003) (lf 1053952271081701448) (lf 8855446076609906933904))) (node (node (lf 119857371897994) (lf 15369789635) (lf 126452897874022) (lf 108857557303304)) (node (lf 11745452199) (lf 62129856946225) (lf 11543085096) (lf 1044943977012838448)) (node (lf 8486466157489772093574) (lf 3293449) (lf 8053751862) (lf 8486466157489772093574)) (node (lf 48934106488855) (lf 3506553) (lf 983124) (lf 48934106488855))))))
set_option maxRecDepth 524288 in
private def p12499 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd5c1ff83cb04c608cc187407183021e6a006c00d00aa01443cf819504aa11ca015c33d06d100363cf81950f3a07240e681f900521af401486a50112009c37286d3018600341bd838d005601e40048071025202d4357870b01e604bc377479f8f3e1e8611184648f3f1e74014867e82d3004c17081688f3b060c0c581890d2a19da39bc01302cd1a56009818102cd099611c826488e700a4347818b0e5107c60f181f0829f07fc34a401b829e006a226c44d022e11ca362c6c5018e1b5a39ac029004e06240ca866088a31144108821d089d1146228821308e11a4e06080c30cd90a660148693053219fa1c8c05100521aac391812905321c341c887348e0b1cdc18d87048f37015402381d88f33052420ec3ab08391e5e060866e8f2b09ec155478d80aa011c3c64389809a012c17d4091804202441c4479382c20a2e13b828a877308e41dc416582ca005a3c8c2d7027202bc08780e4859300ec01c82c88f1f0bbc14d478d8616077a3c5c2e106cd1e261d683f706ad00d601a803905ca03b23b6c3370ed91e1e13b828c8f0b07940f9429f853e0cd23c1c3e306ee0c023c0c3e307a60a2a3bfc3db057d10261dd83ff06a90de61bc81f286e310241b8477d866e00ca344c0ff014e02ea130c25d04c21a223bdc34506d50e661cc83f48ef31cfc1a943838706017401b813687db0fb415f441186060efe1bb83fc875f0ebc0ba4381882208aa112c225077e0e023bbc02904110e0e01c810100b90706010838282ff07040bf417d837a05f23bac2bf0ee704fc193c0c90261048e1938368823f048c025811e8ee30bb4181476b86ba1d8412283b50e720da21e4c35d04220f223b0c1e3042207ca1dcc1e30771106e1e5841a877308441b681f30772105a3abc2eb06d51d36080814482fb05640be473d85ca0d9a37ac3cd07bd104e1f18377060d00c61678030881f0dbc0e9827287f30fe43b4440d87f20d4a205c27d058910261dc81f2880f04fc0994405850209fc00b438582320e121fdc23306cd0b061cb835e80671dac1a84031806600c416043ed87f20f7a160c277058105de14182c48037006c0c38177075f0ebc0164363830e063437a427184e20d8c136422f83d608fc125822e87cb0b741f2437f82ae059a0eec05b03b90c6e036837e86270c6c189836685930a0c16443e584fa0b22008c75100210c3e18a830f06cd0f860a881668387070c0a8817c87a3074c191439d86be0eac0a543918212051205ac089072100ae044839c800b0224002401f803e00aa016c01f0059008e01180b482ef00940bb4175804a05d205bc023016d01de010807680f3008403c41f7867607da0fac33b03e907ce19d81f286a70cdc1a94357866e0d5a0f8c33b03e10a2e19c828a851b0ce414643cd87f60f421d6c40908090e7e204839e872b10241ca43ab875a0eaa1d0c3ad07410e5e1d6839687970f341e543bb879a0eea1edc3ed07c10f661f683d887a70fb41e9432d88260cb21eac41307b50e9620983d485b30e9416c43bf874a0efa1e2c3e507890d7e207835e880b101c1af43ef880a0d7a1f1c40d06bd0dc6205835e865b0fbc19642d987c60b62008c3710021028e02f801f0145100e01c8756834700ec0d14041806a010205cc0270171069601d81a4817b009c05e40bb804e02ea05fc027017d035601c80d482fb00a40be403f806a00fa03fc03700fd05fe014817e82f700a40bd43f382b21d32051c0a300550fc60bc820c870f040c17d4043870e010a1d8c08f00050ebe1d7837a871f0cdc39e4385823601721c1c043071e01da003c04307060e1420183f306f60ec4016800702e906fe20a8368834f00ec0df81a6837706ec12b40038252000a1e3c04d02410e2e1c58042873b007c03b439388120fc4196437f86320482006c01f01860064015400580be03140788003803e000c1e3839d016a003400287608007007c1bf8393000503f607e82fa8edf03f418e437d8ede0532051c37d01451da619b87688edf0fe41d4476d86a61dae1af83f70812101a1bcc37907751da619e8352882310541e1c40907850fe61fd83f887130e2402143b788120eda1b6c347048a0db21ccc41308221d721bec39907e60df23b3c03b034d1d0e1b6835f0e8610423b2c38500850fae1f983b080eb01c41b940038056000c03a437386e6010a1c7c38f07e60e121b9c373070d0e36201838c8723008400c805f0056010c1f5837a86e70dcc1c880748737100c1cd43af88060eba3b1c04902391d8603a802b071a100c1bd437586ea0e721eec40907b90fae201838286ef0ddc1f5473b867a0dac39d83508e7b0cf439e475f81520cd21bcc37907fd1d7619e836c8eb7042c0a443c984ca0cec0f183c9077207ca3acc34906d90e8e20983a287730fec1dc43c188260f021dec41307791d5e07f80d48eab0cec10981e303e1083e0ac820e8ea700a40be834d02f51d461f283908e9f0d7c1e883fb08151d3601481bd02f51d2e18e832301fa071402e4331865e0ccc105415782aa055c19a420f807606f40d14209841e0cc4104474984d61d1e1348366836f00ec0a981b703451d161af8149080e10241d34743882610123a0c33706a60a3439fc3f7079f10241e741cf839e075402e473d86a60dac39dc3f50e73104c2084355866e0d0c1aa4351866e0d420e5c1cb0c29) (ReplayFast.packedGroup 6 0xe6e14a8293056e059a1ccc399099208ec2fa4399847208f4267439381420e721c8c14302950e3608580ea86fb0b3c2d0437b859e183a1bac2cf0c3501ae035803e86c70b3c26842a784f60ac414941a5869a0a9a0acc159037a0692199c07f026d0cbe13b82cf0e9e0a3218dc34d055d0c461a382470e85098e20d8262861f0f7c1e6828a861307b400b42f986fa0d42156c34902860daa154c34306a5099613c833f0726099212ec25d05430fe420b426d843e08842f5426b82ba0a52019c215006509961fb835284c305740fa425f80f604ca12ec34505da0da2036c06d0241096e10c82230bb5095610f81f6841b0db420d8264840b1bd414641fd867a1db20fdc0030849020e050808283b7087410f82110bcd073616682cf0c5d06b608182f883270d1c3b5412f868204ba048c2df012106461678792831f0dbc1e8418782861d620c2c2390ec1060e16e840a80e30a84038400781f202fa000c0070002002c1d7418184fa0b7414940f1846a03c20b4c16903020b4c30b41818c3e05a616682cf0c3104be10a81e3040903c611e84cc816f01b413840b5850e005a052c0a70805008e36280c50045028e1b782588123033c0754071865e0ccc3af80f90175019e1fc83a880ab044c09c814c8047030c365400586120d9a001c0050006090c3bb8023047e116c02a824708d501860b986e480ab000c1218777000a08cc02a845b03c607cc1dd83ff08ca0d041a84055830a11a41108474804701c400182430eee00a4138802300aa073403087230d7a097c0514061830200a422881950d4607f42344023848609c43bb8181004611440fd84688047090c3bb802700c2062c37586ab04021b540618436800b000c1218777004e00140b480b5025e06c405b866d0d0e1924332806701e2080420f80910cb60dd405280c1004604a40c78670816f04bc1218777031207ec13680b708e104be01482430eee19f433f864704b607f41368470816b090c3bb8029030e073405a81950d461be40fe8182816b00a40e682430e461bec35281ad018a03c4097826d0d7a097c21080b4830f090c3bb8027031a062c37586ab030e1c0a0c7c05300a205120c3c2010307031421b416980e2000c121818f06de09ba07ac44d086d02de12e8652800b000c01480b702d2077c18b800501ea1a0a002c0050d220624345416980a6011c1898120816f090c0c0802906ce09bc3cd81df02d20c4405b80f500a902de05b8005831a001205bc2a900c3090c3bb86550d0e192412f820108e1015612187770052194433f82610c8e07f4238400583161cca001c1810006060c030818b030e063400287370e3609a438c400583060184001800504e606340c3818100aa011c1b381db016e1c72030c183030200a403081910326065439b870e832300a40c0872303221cdc388406180520184106872a80c3060c0c9800300c209a400281810052083438a836703b70154023816903b508360c1800300c209a4106418f8302015402381da830b086c109846e80c30604014872903261cdc389400580a600a41b7800500c2061413586fd06361cba0c2c02903be1be40ca86fa80c30dbc029818b031a018413581df0e0501863828730800b0dbc0c08055008e009c030818b031a061400281db0e610016029805104d61b0435580050252051438641858dda09ac37540618052009c03086e704d60732030c0f1018a061403083b104ce10f20c2c0290d4a1a9c0ca826b0d45060e0c0802904aa060c33f867d031e1cdc33941838302061434381830e6e19da0c2c1810312061439b867484cf0e643b44255800609541338047030201540ed82ad0302011c02a81db02d21d22156c299055300a434181850cf50a66134830e84cf011c0c0805503b609a4187869084b30b8c1b34255830200a43478681030a1cdc33c420d8302015402380b683bf014c0238120839308d43c240b7861e076a001c1c9000611ec0c08055008e009c2368221016e199434a867703060584343869108ee077c3c682b1053211e205bc00308f611b411081c90302004c0b381870316060402a8047004e1c7438c86e103be0c6405b83628393000c0e481c708f600a42368221041a07320e4c00308f611b41108055008e060412a81df005219fc3958027039210e212ac029004e1b8c051867c841b19fc051c0a3025d073601480270dca1cd4371412f8da6065436840f58e4a065439540b7818a10e2051c0c3087100261d983eb0ea21d94004807680070964001407984ee0b3c146405f84f60a4a00fc333065e0832006c7970ccd000e0018071001a1e843434003825e00340c08079031a07341ab83ff08020f2c1d5826704c60d74119823b004e09540e4830f00be009c35586eb0daa022400c80a5003e028c1bd839b016e052407a800284ab017c02a8053008e009c0ef86eb0daa006406180a5003e0dec1cd80b702421c0a05bc0270dd61aac0788005072202da0e6c079031a00340c08055008e009c0e681df0dd61b54061843c839b01e40c6812f001a009c21e81c98392030c06386eb06321b6a0e4c6c70daa031418c86cc80f31e84097800d030201540238029004e1c8c37281df06321bec062843d005201e4391412f801a04bc0c08055008e00a40ec8724825f06340c08055008e00340ec873281e70ab419782a880f3)) (q (ReplayFast.packedGroup 6 0xc241f841ef83de005a019c4c909b2132c0788032835f132426583b9099d06a60d581af03521c8228fc51f0a06044c28641c5838a095a1f6c33f07d919b60eb8320858317fc11e84d885230b9415b82910bc60592041c08304760b02333c61b05ae15221d7c339075d017e159805e8cbb09ec1e14659891a045c27e406780ce052a148c405052113362f184cc872708ec1c940a9867e02a21c8c0a10721193e2fd82cd0bf9191e1a2864687e30d341f8408980ca02221fcc34707f104ae166812a83ab075413840ff85b603fa019c33b00650e6e170839a861f0b3c1874227812a089a326c595017500ae173802a883b028420e437186760dc2208c41106a5192e0ae81f68c930eac203431d82760c7220ec187083a0e42323c2790f1d10de13d84368c73034c05542a585c20a4a082c0a7026204dc08280930289083e16e820e841b084410640db854a036a297c13d027614ba317c2eb0a7d0e1e15b81808373093c13881b9041104261c38109026118b620283c28b6316c4316864f01861ada316c0c7018219322d8c6b50c96031435943a1859e0e82206c1790f290f0e1728294875307a41e143a5881a0ea214fc14304a908b610c821f0b5505ee0a8817a844f08b403f4089835602240c481ff044e002c0074227831202240ff8008841f09f414a4175844e083a004c00902e90706151829e82a7171410f85b081530f2c1d282750539005600a80a902a605b2007c1c10012003c0ba4625826e024c0984493827204ec249461f83c608540f945e5847e0d9a115c1e90455113617585e485171134145403b807200ec1f24091819e0244034c0ed00d200fa2f3c2cd0ef9018e16983028037018c00d43af859e0eba163c283058d0a6e1a5829a87db09e417483ec87d703ac1f58130871b03241c645618cb20634368450185ca017a22dc2e505250d8604a845a82b707ac0ad400d86c2003432e436186c2031406186ce86c31b2406386de82ef140408b854e825b0644110844c82570bac15f41078506158207fc2f502ed00b619d823d0759006600c802c8173089c03f40a7814e03fc05c407180e20a5203bc2dd0bcd00861b080ea802304b403b80210021036e08380be811f078c10a80da80ef04ac096808f00ed0e4609d83908bd70f6420c43a186720e822f3c27d058d179608882d508d108060a181870de2080434d40838276020a2b0c2db0ac114fe167853e85170b3c14545e385ca16521b9c02106e5002601080088b73045c183c30706a50c7608b874481fb03f418e426d84da177c111862a852f1884166862282cf0a5c149827f02cd085e121826e83b7076c10b459585020a4a2c9c28102a5158e05985a2887f10fc10a82210b25158617a82c683470b442d24037806e00e409b415385c2068a027c03b02a50116022804f02390a8602d82a08807015c3b142a1809a04720ecc04b00b60764190415382a6005a0d1c0150735056e0ad81a283b7076c11182a084ab04e412a40498092100a084c10905f504d61048134854315842b1821f0ac9099619b878884b70cdc132421d848600aa10bc25b0afd009601285990b7208742e34025842e088410f859480030094000402b854200aa2eec1430e75176e009802902da06621dfc2eb077d16ee2dd8221042a17922ddc5df0436189a21fc591043616aa1c1c003087d07460e881d70705152e1218186832f074c15a8196880f050c0a4438183ca078c2dd4369868e091c0f4838106d1100e026825687ab05842ec4285869a0cd405ac28501690f0e12383c2878b0d0c1e243c387ee0fd41e18739080e08aa1e2c277059e100a1bcc219043e152a124c2cf0491048e15a8122832f05e40cb432f83da0a1421b40d985d6036206dc37906ad036616b833901b20eb41f7832f07d20f5418180d70a7d036606c83e9079e0f743c380db0a7d0c3e187853e84930d4439f8786840b0edc0f9404380860f14124412382f203ca06ec123057d036613b830301b20374102853f84ee0afa1d7c74f05150e861f182770efd0e7613c834b05d20a6e059829a864f0e741d7426186720cba11ac23503ca098414a40e1821e0d7c3a283a1027e0c9c07043bf82860e3a183c3bf060d13360b2829088f70bac1564479826e1d34099447785d60d241b441bf875a06fa0d2c1a508eb041c05c447382f20692019c34100650a9e17082a688e317ec168853a88df1844168853e87db0fb41a9425b8b1208742b24217842e16ba12ac10f0291085e111859083b715e41108562826b085c0ed825b026908e611c8254842f11c4237821688e31894316821b0bb911be10a82210bc5085e2f682130c7104d631482170bc103de01b80390269035607b80d488a3114416882cd0a8d01d6010807488db09e417787750ef511ae31082d10a910dae3cc836a88d310443b4445b812e04ca228c61f05aa1512041c23b01050db60a1836c889b1cfc1a8443985c209ec1588290886f0d3419a44258b3e08ec25844078eba01ec203442182861d1220fc2cf0bed106e173810b0641105e16787790515102e0b085d6880702bc3a043ff83a609c21fcc24506d10e961d283f487d704fc3ad43d18ede0c8a07ec0fd06450836122820c810f00f404343cb867e0d4a1ddc2e706410ece17382ac873b0b3c1ce43b183a60c721d7c61705ae15121cec2d10a81) (ReplayFast.packedGroup 6 0xd0c1d6823d0c3d0116170836f03a60adc19f818f07a2011408e81d500a601221d9c48308aa12e21c0c5a106860d4c1fb8381079e11f42cd438186860d4c1fb820d07020ecc0ef85c087670d0c106835307ee0e041a983f7076e0b3c183876d0c3e0e941d9835287030edc207823308ca166a0f4c38103d108e611c815d0299111e223876c875b16442d984530a11059630f8164841b1674212820d06860d4c1fb841b0b3502a605980a883370b8c0cc819b063201ac077437d86fa0eb2247c483097a0e7425c4481819a11fe09b862500fd11f62d081910b1d0f0e07983c282cb0b94225811702d605942db850905660e742d944658c3e1672231c46d0b2d11761ce85be88b308fc0514457889a12420d2c2b303491156059864688a709e4059829d82e60a721c6c2bb015e12540f7853a80070e34001444f85a20b3429a444985a214a2223c2cd0b4d1116236831a887b11b42e5443b825a163a213c46d09a5049e0f18343024d07c61aa83f7076e0d0c2f381f10c050ec6168852284b704ec09c8496825f109c1d8412784f2096c0b9829d024e04ba21ac13b0272123a219c36f0cd90fb616683ec88630944138442f866e16b207cc0f90c99024616f8090829b00d40a6442d894a04f4290442b8a5e12da213c52d027a12d2211c4e10c3e13aa20dc1e304091046295813d0965103620284b1081304f42944405827204ec24a43f387e614cc09e84ba87e704e409d849e87ab132409d859a877f0d4c1df81df074d0efe26a813b0b490e9e2d3813b09ad08b61d3822c8767077c2da43b18b5600b425a43a785d20dc41df830683d307a42d543a589c604ec2db43958b4204ec268438589e604ec2e2434185d6177217cc0f30299021e1a882f907ee042c1ca808701dd093612684d0843308641a085788433087c10c85768707193c10f861286f3161c10f857c806703c401982370be50dc626a823d0bf500ce1ae8032845b08b42fe42a98b7e04ec27441a582f2178c13d81a505510d96098862502890d0610a8580867f00dc0b54305860a17da148c33f05210c6e18d849d027212e218dc13b027a14c2184c585043e15ea11dc4a7047615b2183c59b047a12c2182c23d09a10ba62b3823d094d0aee287823d09090aa61a6840c85230d041a18582850b1724168853084bb14e416885d6849b08dc303422d847a135a114c2e301d508961b785e4842f0b9407741dd80960772106c22d0b7a08542d7420188de087c2384047808e1752029c23f04e609bc126805283f70ab420d840683df04ec01641ed83da04a20efc3f50e720fdc1ee862f03a31dcc3ab41cf842e1d0a0d8c1b1098506f619c878083670d9407741b1898e085426241ab86821db2000c00103dd0676000867082d700041484165800213320a6c0010c5905060008308816b000405a412980020a1208bc0010809013e000804e81eb00040e840f380020592044c0010709018e000874a80bb000402e40538002073a00bc001002d014624984af027a149a023c2cf0bad00ae38f871704521ab2014c5e107aa17ba013c36f0761007e0f183708037045c031401381861a62006c36f0f15000e19f80128003000c000845700060004222844906860034085835308020eac0fd813b080d00360018001088a0034001843308920e0c087813906860d4c3248400801b003402382e3007e03ba009c2cd05d21042006c00100061154222844900a6011c013843302420aa408b83f50e72004c00682b9076609ec00184450892014c0288029004e0c6c0a28201089d004e001845508660d0c01480270026114c0b582bb05a61bdc37f86df0cde0c1c0d580b300350006000845880330d0c3b6400982860832000c447005203cc00c80f5033a0004217842b0412007c121802b04ba10b2000c1bd08920d0c09d8001074a0532000c21f08ba0d0c1a98053008e04842248099013a04ec0018029004e0fdc1fe840106ee0eac0a4814100021a6436b802d0012022416581b10db21d2436e4001805204a4322869d0d2e000406181b303560c1421d41bd889204ec0298047004e0d5420083ab0292048436d81290d3d067600c8447042a03d407981df00a6014401386db0d3e04a40a286f281eb006407984470892067411e81bd028e03d410a84090c3d03d607a80290412090c13341bd888e006422480f3033a04ec0338143089106762118117085d00660798447033a06f422484310006014c0238029004e10f409080b30d6e1a6436b865f0142027436d86c303fe089400c41bd890206f4224419d81e61124240819d037b045c21e419d889203cc2238481086204ec23f8053008e009c21e8121001a0acc23e82d3005a0e9c20340f388ca0674223844906f210b407982b503790de6223819d06f2087c1f9845c86f308f41aa83f7076e0de415a846286f300a4325819a81e703cc216419d888e109c2328449004e06740e9845d086a087c050837881e700a401382b501e60b9c2ee455186aa153620083ab07210fce0e9819c86f302cc35c419d8052067415b85da85371a8438081ff0e1106f6014821f033a074c22e415b818e1992015c029004e00ac18d407587b20a6a007c3790aa208542a6400b837a056c1f94009801e002c004402f805e01d2339c10f022e15522d6c339067618c20f4c1e90b5907be0f783348ce3))) (q (q (ReplayFast.packedGroup 6 0xd4c1fa873902760ab417784d2804b0d0c00e835307ea1ce40128169045a006423d83a6804b0d0c00e835308020eac1fa873907ee0edc00882e306de116401280f1004e0064167860703f6074c023803384420722013c34306a60fd439c83f707ba0f3c09d8027072a0644260402782760d6c21382ad056a0b9c0134025801e00441b782e3003a107c01283fb003100961a1813b09ba009409684c2803b0d0c0198307088e007415385070b460f2c13c82ef00ea0ff2019c00f00220074019805100ab00b4029c03505ca059c240814102520ae2028c033003a0b941a18353054e0d741ad83f707ea0edc1ee87390b3607c41108462806700741ad800f00220d0c0d2833f06a60fdc1fa83dd0e7200cc1a1835307ea1ce4175847708d2090c08581d5008b00fc10b403386b610f2016c22f04960564104401d803a0d0c2cd843b0b4100761a1801d06a6169c0ef85a0803b003c008845903a610c403f84788023004400e802d04020202018c449003100b6016813b0272126c10f825a805b10ac10f8410803b004400e839900320b3c1668383005a183c2fa833f0442174a016c223043e173c19f841e803b0044007801d0276133c1a1835307fa0f6409d8223043e130c243802509ba0cfc0d280550749009609d848706860d6c20b815d004a06640cd81c70b720e92012c17102f202a426f401d803a087c2cf401d86860d4c1fe83d9004a00740a9833f034a047200ec50908960d0c1a983fd07b2105c019815d0332066c0ee806d00d6047407480cd033900461a1801d06aa10041d58011080a0e643be82d108de0e4424a4011803a0d541fb83b700220b941cc802d0aa207c42fa402d83e21322008c01d06aa10041d5834300220e643be837b07220d8a008c00f003a0d541fa83a307ee04ec1a1803706ba07e41ca8429090a0f541458249015a08140b1815f03c20cac0f38011016604a4269401d868600742248425081a1df200ec01d06860d441fb83b70b3e08e42cd401d86861094016800f0b420d0c1a883f507460fdc1ee842503f20a2c1248031003a141c05683d50876057c10281e10656079c1f88563002100ce0b88179015216ca016c33706a20df41fb400f808a00cc00782d108e2085429e400f805a0114019800f00a2035c02981270031035e09d813904b6085424c400f80660114016800f040204e4040c399003101460198045068600b41a983f7064e01440a4830505760f1429d405183de0202019c045068600b41a983f70066014406b821501c607bc166860281c7011406b8221042a00cc1a1835307fa0f6402882e509da06c424482cd00be0e74154805281af00b4022803306860d4c1fe83d900a20b94327805302760e94097848700be01561ce84de80a30cfc1538051042a08842e84033808a00b4019816900a604ec02a8081842a132a02ac34306a60fd439c847b074900ce022802d02ca116402a8359006501561a1835307ee083410a84cb03de0b3c3004045805a0734022816b00aa08f41a1835308020eac0408341053e122a040c341094101560e6816b008a0d0c016835308020eac1fb839f02ee07dc02a829f0a3501561ac835d00aa044c04080e501ae038a0fbc3410a9d05de1a084e282d701140fb816b024f0dbc119878a808b0734016804508a205da022c1f7039a05ac016804506860d4c1fa83bd07fa0f641fb83b7029205dc168825d0a7a1d54093815d0872150a0bbc343080a1db20a4c47104b61db206bc0c9026204fc0a480d702ed07de0fb8359039a0d0c016835307ee0c141c6824883ef07341a18327035d07360e6821b045a0d0c1a983f7076e07dc135c2e503e107de1a1864f03ed086e0e6816b067e086c153834306a60fdc17283b703e201420e6c16b039a08b410dc233014507360b58343005a0d4c1fb821b02d21db409d81cd0836132a0e6c02d068605a43b683bf0399086e106845906860d4c1fb83b7043607bc16786070752180210dc61f099508361a1841f03ef0f543b641f38a9a0d4a0f8c03703ee045c13541cd839a13740f4c13b003105ae016816502d60e641a1835307ea1ce4202876d05a211bc1b6853c82d700d41cc834306a60fdc1db814d02ba07dc0b583d503d105ae0b582a700a107a61a1876d03e2193a0d7c40d0ed9059601681af07320d0c1a983f50e7205940f4801882cb0d0c1a983f50e7204ec0b241af87320d0c01682cf0eda04ec0d7412d825a13220d7c143035d07a61bd836d0c010596273836d070904be26d821b0361014e116801880a30d0c1a983fd07b217e42e785f100a209e414e40518bf202cc287402d86860e04028835307ee014c227812f02ca102401641658b6e14ac2268508825f12f422b848280a704bc21f834306a60fdc1db82e50962014c13d829502ba166c11e81f680a70ff41ec805303e504be1a1835307fa0f641fb83b703d20594227812f060e1db430f841082cb0b9402f811d047a05940f9c5c108ba142a0f4c4b5096612f4241848f042a0acc2808491023e0444383411d8b6e16cc1ce850880a308341c08045054e0d0c21f835107fa0f641fb83b3023a014429682d1025d01461a1835107ea0ef41fe83d9075a08f40f4877d00a2049c18d41e985a20a140938526823b0d0c21f835107ee0edc22c81e900a616ac11e81f280a70ff41ec83f7076e) (ReplayFast.packedGroup 6 0x6ec1904089801a0184170836f0e8e0c8a031c0990439012602481bb00c500360068027006e0224128859301aa0cca006c24f004e0a9c1b7800d05c204241904089849e094401382e106de022407c81d701520ac419140f9849e094404482e106de01740758367020609a419040d7863e0a64190409981ae0dbc04c827281af035c134831281e309a41b7873d0805035e17382e106de0c84006c269001901e603c872c804f0b8413e836f06ce08fc1498295004e0262011c0230b15031e09d83ae818b04e4087814306d502ee2ca8474813b0d2c0a182ed06d5004e009801c80ef091413183f88023004403b86530312195203bc18b031a1b02008c6bb0ca2065435e400f8022003a00cc0190ac206540c48656804702bc28240138026008c03b80c101e207fc32140778cae07fc32040238046031c062814e802701dc0ff86970026191204cc08104e1016e02d83c6811f04c407d836481170624335407781e21b2a03ac2b5055501c630282130bb1019e17282810529018620182a104ad005617080f900e2005405d405380c2188a021c05700b20bea001c0050086168428884d108c2117c001856f057a0c1409d81fd028604ec3b48067071e099c2008099013a06d41d5840704aa0bfc08682d90715010e001804301221032021c113000601dc02182e906860d4c20083ab0122014c12a8126808701dc0898003000a1da40fe83f508020b2c16b87390756045c0a18187055a101c0a58243036a0b9c08a810d0116024403a84950886110404780d704120cc4050804302ea0b1208bc091022d01de183800303fa024403b411382260aec0fe4113800600140488112824f14ec11e849481570a2431c408d856a02aa041c13b010500be046802e823b0f7415f41138226144208cc02301e2195a013c30b036e060a002c037000609f4107818105ba009c31c804f002e03cc0c1815702aa05440e0834f04120ae40408004822f0b5c291411385ae13fa06bc35900ea023c06b853c81cb039428f411185c20adc0c7410182ae05b2078c0230cc2030433440e982760e4a072c6730b9a19cc088853681c70b8c08c810101d5037e26c82370c19035e16b8600817b0b7405e80270b2901ae0568548805301ac01440b5806a045a056c2d50c4502ae17a828308e502a61c48432810f0dd4310407785ae14a202ac05500ee14da012c27d01560092040c361044e11e203fc17d03860b1203cc0790312065434240798d1a06343934077827204ec25140758bee0b5c29d406d85d618da034c06901d501ae035863102c2186a035c1610bfd01860e585d880ab04f409c84be80a70c1c0a182e880a3014416a82d30a81014630c82d70a8d011e1708294808b0b240164033869a02d4157403182a21d4a016c1ed002d009e05380db00ed0096107804f07c9007600e86930cb60314366401d8db6056c36340198cb61b540c586d28023004433181890cc100460c681950dc5003e33286e503161baa000c0370001000e00785710006003c1744003801e009c00c801d005a009c001802500aa0042016c00f004e0064016801d803a07f2016c003004a004401a802d09020be2013c00f05d2003c018801d004d00c6007800300220cfc22c833d06a60fdc1db85670ad600cc2af4025801e0ba40078011004a0064018808f0ad100c62bb80310355009615382910ace0d4c1fb83b70c3e15a200cc2cd0ae5004600782e90021000e007823b001e00640078025000609941ab83b107ee159c1db826a8007009400780450432076c00e82e5067e06941bc830900060fb2022c35706b6003c1fb80450af2156c0f784aa808b0fdc1db8025001e007411c80318ab204ec2544027876207f2012c00f0476004200cc567043e15b2008c00f002207f40078018803b10d421640198aae04ec2534011859e15ba007c011001e0dc2008c00f00320d0c1a984010756004414f85128023003c00885448033003c008853303460fcc00c40118686003c0088371003a0d4c1fb82e508020eac1db802503d2009c09d803507d603340538117029a005c0798151006207c411a82210b7600b42f4403186860d4c1fa8739001e146432782a70c6602cc018854b041100c62ef85bb00c2189a013c13b006a0b941a9840107560fdc1db83eb019a0534079826d04d6021c050862a804b00d4172837109c208e427a8423022e00b411a84f0803b003c00884d5003a17ec1b8813b059605a430b80250c22116430481e506de0d0c1a9840107560fd439c83f7076e003c0fa840b03a607ea012c34303e50076008800f09aa04ec1b881fc80231694007c00f003a08b42288343035d003e008800f003a0d0c1b78025004e0d4c1fb83f508020f7439c83ab0062011402380f10286143c12a853a808f0b841a1835308020eac1fa873906de006416882ad080e0b9c177810b0a860ac418f404586b60a9c222403186860d4c20083ab07ee0e7c1e78327080a006412680f100f2101c29d80df0f22143a013c01d004e0c1c0184027803a1032012c23f049609ba00ec00f00220d0c00e835307ee0edc01282e5006a00b4013822d008a0064166864f0c16045c11a404586860d4c01683f50e7204ec156847b05de13e40d28052804f0d0c00e8353004a0b9420083ab00220fd439c836f054e009c20381fb0216075c02240278686)) (q (ReplayFast.packedGroup 6 0x2440008069029a046405a80cd01e6005c03c832f000a035c0338111022a04ec0084005816a00dc00082e500d2033403c8017065e001c0a680f306fe0a8c1f0809100ae049c009800500ca04b404480250535004e05a803700020b9403480cd00f2005c197814d01e60f84082809100ae167404a80250025001608c813b021a03f4038801e80070014093840d0006019c19d81110186039405980ad0841000e002800300360cec035801480370014072840d000604bc2cd809d01890056072812f024e10341f183770ee1000e00a84370152009c00182dd01a60112001c005023e03942068015086e02a401380c9006e049c22880a5014216c401881b9035a00cc1038271038e000c03380b3005e0442001c057012e104c19d8002802b00140938139085e01440108057081a0f8c00a837701b2026402a801b01810086197834d05060cd4054802701a600dc00b40158a2a030c088800b815e0382002c005002a0d3407f808d0506041c19a80a700150056002801504fa008416d8387041e01fc1048361017211e200ac12f023604e42178127081a0f8c1e982750069001602b8005001a01dc09c8015007200ea00ac057027209dc0938029081a06f2002c057024e103400282a7027210bc1938015075e098402680230b36050c01f4015820a00dc002832f069a05e403a8287002d001609780570142001416880bb002a0302002c05705de018c002403b825e0bbc13b803b027e04c4064853f07be0f3401a403b8ef610541e7803480730d340434035851a00d408040278c4a02e409b402581920bac08582cd01ce0c0c1f483dd07ce1ce406e824302560ca41db865d02ba017c06680cb00720bf4093805b024200b40fa817b016e04d408b85f500a6009a008c011003d008601d80210096009406f801701a60d92012c02101d200ec00080410049001605d800501a900960c1830d061601ba010c02105ee038c0c14021804202a401d820f0156009402780d100ba01f4063804681d309f415240478462011a071c19f008d01f603e804681bf068402340c784a6011a05ec23f008d02a60f580468043008405e40978f060c04192811d07d1024e0e8812a80b304f419d80a101f6043c024c421020500d605780a0805700d401c802b000204e2015c02b019e015c09f8339059e03ec07880e901d900fe2fa859b01d201b2015c2e3014600ac024805901260ad404b80cf036602a401f409785c6089423f409380560b8c006802901d600ac02482e306de038c00681390192033c02b80f507760c3a02cc2e306de038c07a8322809300ac1718225001a04e41b7805904520324067804903a600a402b80df01da031c07d404980ae04e4191832105ce042418782b5005100ae0248097012601641718225008e0034048876707fe00a40b78271063200aa024c0e30289007612380490621000e001801c8273000c30d400580060012007c003001d01de001807680cb000c0324031800600c2011c003004504be001861c80e3000c03840df8006037a056c0030159014e00180528053000c014406b800601aa072c00301c904b60018658824f000c160411b8006199a08cc003052d045e0018628822b000c31d41138006171a088c0030b99043600185fe8207000c2ba41018006152207ec0030c0903ee00185a881f3000c31140f180061852076c00309b1036e00184f681af000c27e40d580061572062c0030afd030e00185548183000c29b40bf8006162205dc0030a4902ce001858c8163000c25f40a18006145a04cc0030a050256001850c8117000c2824089800613ba040c003095901b600184e480cf000c31b40578006188202ac0030aaa0bac2a9401184260042024c13f04be08aa010c2dd00920082026c1610021011e001860c806b0b8c07580ed023600fa010c0a7058d007603686348033042c210401180061762000c2e10002001a007c59b0422170a003c5e3052609fc00b400580aa15d2000c005056e0ac400682e5006a0a3c0038001062a0c5c10b803f07360f84026815506fe0d3c00e82430032004400780568003164c15b8035051e0ac40068259048200041f0834f01020822003c68901b602fc003802103b100d6023827f00ce00d400b40878202065a030c06106e501e622d83c3057101de043800d052d019627e82eb09f5018e22a83d707b20f7420c846c80c3000c233403189b216a40508614803b0824018820a8033131c2b28599083a17b2007c019001e0304061801d0116046202bc50d091a028428e400b8506002c16182ae80ab0d24062404981b602ea017c33b0841009e17580768047008c292400d85c20894002800d0562187401385170c4216a42ba801585de11542f582ac801b00341708166801b0ffc0248055004e0ac402182e106de035c02480550562009c021809500ae003415b817f0132069c18c80050c3a145c30280150bb205cc35f87270dd21ac435481a900ca02c4059802e80ab003402482b1056e05fc04c81c50376001430e86050bb205cc03c4049801a00dc170836f0092015401382e106de016403080f10a0203f2030c055004e0b841b7831f0a02010a02ac02700c611ac006809904860b841b780610222037c02a8089056205fc30e83450c0a035404b8043064209a414d85a901f218fc0e740f9828e18f40df40d5838a) (ReplayFast.packedGroup 4 0x21a000409380050676000c058812d000e10342108080800700040028003024e001c02c80c08007000400380e5024e001409d833b0091000600080fb000a10340938003085e028409c800b0201000e001810c800b0434000811b00d6000e00680f1020603ec0188009000603f2000c127000204e419c800705c600ac0488057059e0014008813300f6003c06d811302760d7c1cb8085007a03bc00c80be801f00ac099807b0022015c0768015027209dc1678339024e004c041859d001e0d1c12281e3030a007c1dc83b50792064c1de832d0136027c17882f3040604940398060802b03b4015813300f604e402b82cf01ee0ce40548083012a04e41678129025e018c06a4011817a028a002c0110122015c0038001020a00140158131019204e41678339024e0fbc1d083c105de007409780fd024600a41d7401380da166c04185f48023001c015813300f6024405c804305ce024402b8007005603dc0008139024e04c406480cd074200b41b48010800f001c06782df01d6001c067808e8023167409d8088800f001407c80010272015c13b81690672049c1f183ef07b61ce409580c9024e04c4049813f0692020406a831d01150016076813b01f5000609382e5006e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12499 : (runProg 5 (evenMask 217) (s12499,get4 s12499 0) p12499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h38 h52 h63 h64 h76 h82 h84 h90 h93 h94 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u75 := (R u92 (R u76 (R u74 Z575 74) 76) 92)
  have u80 := (R u92 (R u76 (R u74 Z584 74) 76) 92)
  have u68 := (R u92 (R u76 (R u74 Z586 74) 76) 92)
  have u108 := (R u92 (R u76 (R u74 Z588 74) 76) 92)
  have good : Claims4 f s12499 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z2207,Z3864,(R (R Z5719 u38 38) u102 102)⟩,⟨Z667,(R u121 Z2542 121),(R Z4722 u124 124),(R Z6866 u68 68)⟩,⟨(R u71 Z1169 71),(R (R Z2899 u52 52) u64 64),(R (R Z5063 u84 84) u106 106),Z7717⟩,⟨Z1818,Z3359,(R Z5474 u91 91),Z1818⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2256,Z3947,(R (R (R Z5748 u38 38) u102 102) u124 124)⟩,⟨Z774,Z2643,(R Z4934 u78 78),(R Z7247 u75 75)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2928,(R (R Z5209 u91 91) u96 96),Z7822⟩,⟨Z1914,Z3534,(R (R (R Z5602 u38 38) u96 96) u102 102),Z1914⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R Z4209 u38 38) u102 102),(R (R (R Z6750 u68 68) u75 75) u82 82)⟩,⟨Z971,(R Z2744 u61 61),(R (R (R Z4991 u38 38) u78 78) u102 102),(R (R Z7479 u80 80) u108 108)⟩,⟨Z1558,(R u57 Z3021 57),(R (R Z5262 u38 38) u102 102),Z1558⟩,⟨(R u71 Z2021 71),Z3733,(R Z5622 u96 96),(R u71 Z2021 71)⟩⟩,⟨⟨(R u7 Z340 7),Z2472,(R (R Z4531 u38 38) u102 102),(R Z6811 u68 68)⟩,⟨Z1098,(R u126 Z2809 126),(R (R Z5017 u78 78) u106 106),(R Z7608 u108 108)⟩,⟨Z1726,(R u126 Z3201 126),(R (R Z5444 u91 91) u106 106),Z1726⟩,⟨Z2083,Z3806,(R (R Z5670 u106 106) u124 124),Z2083⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R (R Z2237 u75 75) u108 108),Z3875,(R (R Z5728 u38 38) u102 102)⟩,⟨(R u7 Z710 7),(R u121 Z2551 121),(R (R Z4912 u78 78) u84 84),(R Z6875 u68 68)⟩,⟨(R u71 Z1175 71),Z2909,(R (R (R Z5117 u84 84) u96 96) u106 106),(R Z7729 u108 108)⟩,⟨Z1823,Z3388,(R (R Z5492 u91 91) u124 124),Z1823⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2310,(R (R (R Z4079 u38 38) u78 78) u102 102),(R (R Z5759 u106 106) u124 124)⟩,⟨(R u65 Z853 65),Z2662,(R (R (R Z4956 u78 78) u91 91) u106 106),(R Z7277 u75 75)⟩,⟨Z1358,(R u57 Z2945 57),(R (R (R Z5236 u38 38) u96 96) u102 102),(R Z7827 u108 108)⟩,⟨(R u7 Z1981 7),Z3616,(R (R (R (R Z5606 u38 38) u96 96) u102 102) u124 124),(R u7 Z1981 7)⟩⟩,⟨⟨(R u71 Z320 71),Z2423,(R (R (R Z4426 u38 38) u96 96) u102 102),(R (R (R Z6760 u68 68) u75 75) u108 108)⟩,⟨Z1023,(R Z2770 u125 125),(R (R (R (R Z5002 u38 38) u78 78) u102 102) u106 106),(R (R Z7499 u52 52) u82 82)⟩,⟨(R (R Z1628 u28 28) u64 64),(R u63 (R u57 Z3031 57) 63),(R (R (R Z5266 u38 38) u102 102) u124 124),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2035,Z3760,(R Z5643 u96 96),Z2035⟩⟩,⟨⟨(R u71 Z363 71),Z2482,(R Z4554 u106 106),(R Z6832 u68 68)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2826,(R Z5024 u78 78),Z7617⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5455 u38 38) u91 91) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u57 Z2095 57),Z3827,Z5683,(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z2243,Z3880,(R (R Z5734 u38 38) u102 102)⟩,⟨(R u7 Z723 7),(R Z2607 u122 122),(R (R Z4924 u78 78) u96 96),(R (R (R Z6879 u52 52) u68 68) u108 108)⟩,⟨Z1195,Z2917,(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z7799 u108 108)⟩,⟨Z1831,Z3427,(R (R Z5588 u96 96) u106 106),Z1831⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z2347 u125 125),(R (R Z4114 u78 78) u124 124),(R (R Z5777 u106 106) u124 124)⟩,⟨Z924,Z2693,(R (R (R (R Z4980 u38 38) u78 78) u96 96) u102 102),Z7382⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u121 Z2956 121),(R Z5242 u96 96),(R Z7843 u108 108)⟩,⟨(R u7 Z1995 7),Z3645,(R (R Z5611 u96 96) u106 106),(R u7 Z1995 7)⟩⟩,⟨⟨(R u71 Z327 71),Z2434,Z4486,(R (R Z6786 u68 68) u80 80)⟩,⟨(R u93 Z1064 93),(R u62 Z2781 62),(R (R (R Z5006 u38 38) u78 78) u102 102),(R Z7547 u82 82)⟩,⟨(R u65 Z1689 65),(R (R Z3092 u52 52) u64 64),Z5278,(R u65 Z1689 65)⟩,⟨Z2064,Z3778,(R (R Z5654 u38 38) u102 102),Z2064⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z2505 u80 80) u108 108),Z4594,(R (R Z6852 u68 68) u108 108)⟩,⟨(R u7 Z1135 7),(R u63 Z2839 63),(R Z5032 u78 78),Z7698⟩,⟨Z1765,Z3323,(R (R (R Z5460 u38 38) u91 91) u102 102),Z1765⟩,⟨Z2157,Z3835,(R (R (R Z5708 u38 38) u102 102) u106 106),Z2157⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2248,Z3884,(R (R Z5740 u38 38) u102 102)⟩,⟨Z761,Z2632,(R Z4928 u78 78),(R Z7216 u75 75)⟩,⟨Z1212,Z2923,(R (R Z5153 u84 84) u106 106),(R Z7808 u108 108)⟩,⟨(R (R Z1866 u68 68) u108 108),Z3471,(R (R Z5596 u96 96) u124 124),(R (R Z1866 u68 68) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u62 Z2360 62),(R Z4162 u84 84),(R Z5800 u124 124)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z2717 u84 84) u124 124),(R (R Z4986 u78 78) u96 96),(R (R Z7419 u80 80) u108 108)⟩,⟨(R u62 Z1515 62),(R u62 (R u57 Z2970 57) 62),(R (R Z5247 u38 38) u102 102),(R u62 Z1515 62)⟩,⟨(R u71 Z2010 71),Z3710,(R (R (R Z5615 u96 96) u106 106) u124 124),(R u71 Z2010 71)⟩⟩,⟨⟨(R u71 Z331 71),Z2454,(R (R (R Z4514 u38 38) u102 102) u106 106),(R (R Z6801 u68 68) u82 82)⟩,⟨Z1078,(R Z2795 u38 38),(R (R (R (R Z5010 u38 38) u78 78) u102 102) u124 124),Z7583⟩,⟨(R u65 Z1698 65),(R u62 Z3191 62),(R (R (R Z5433 u91 91) u96 96) u106 106),(R u65 Z1698 65)⟩,⟨(R Z2078 u102 102),Z3789,(R (R (R Z5661 u38 38) u102 102) u124 124),(R Z2078 u102 102)⟩⟩,⟨⟨(R Z518 u12 12),(R u57 Z2518 57),Z4654,(R Z6860 u68 68)⟩,⟨(R u71 Z1161 71),(R Z2875 u127 127),(R Z5048 u78 78),Z7713⟩,⟨Z1799,Z3337,(R (R Z5466 u91 91) u106 106),Z1799⟩,⟨Z2189,Z3860,(R (R (R Z5712 u38 38) u102 102) u106 106),Z2189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2212,Z3866,(R (R Z5722 u38 38) u102 102)⟩,⟨(R Z675 u10 10),(R u121 Z2544 121),(R (R (R Z4908 u78 78) u84 84) u96 96),(R (R Z6867 u52 52) u68 68)⟩,⟨(R u71 Z1171 71),(R (R Z2900 u52 52) u64 64),(R (R Z5071 u84 84) u124 124),(R Z7723 u108 108)⟩,⟨Z1819,Z3382,(R Z5476 u91 91),Z1819⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2259,(R (R Z4050 u78 78) u84 84),(R (R (R Z5750 u38 38) u102 102) u124 124)⟩,⟨(R Z779 u12 12),Z2644,(R (R Z4935 u78 78) u124 124),(R Z7273 u75 75)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2930,(R (R (R Z5211 u38 38) u91 91) u102 102),(R Z7823 u108 108)⟩,⟨(R Z1919 u102 102),Z3572,(R (R (R Z5603 u38 38) u96 96) u102 102),(R Z1919 u102 102)⟩⟩,⟨⟨(R u7 Z317 7),Z2401,(R (R Z4211 u38 38) u102 102),(R (R Z6751 u68 68) u75 75)⟩,⟨Z973,Z2761,(R (R Z4992 u78 78) u106 106),(R Z7490 u82 82)⟩,⟨(R u63 Z1560 63),(R u57 Z3022 57),(R (R Z5263 u38 38) u102 102),(R u63 Z1560 63)⟩,⟨(R u71 Z2022 71),Z3735,(R (R Z5623 u96 96) u124 124),(R u71 Z2022 71)⟩⟩,⟨⟨(R u7 Z341 7),(R Z2475 u64 64),(R (R Z4534 u38 38) u102 102),(R Z6813 u68 68)⟩,⟨Z1100,(R u126 Z2813 126),(R (R Z5018 u78 78) u106 106),Z7613⟩,⟨Z1732,(R u126 Z3202 126),(R Z5447 u91 91),Z1732⟩,⟨(R u57 Z2086 57),Z3817,Z5673,(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R (R Z2238 u75 75) u108 108),Z3876,(R (R Z5729 u38 38) u102 102)⟩,⟨(R u7 Z714 7),(R Z2581 u52 52),(R (R Z4918 u78 78) u84 84),(R (R Z6876 u52 52) u68 68)⟩,⟨Z1182,Z2910,(R (R Z5118 u84 84) u96 96),(R Z7778 u108 108)⟩,⟨Z1825,Z3390,(R (R Z5497 u91 91) u124 124),Z1825⟩⟩,⟨⟨(R Z162 u12 12),(R Z2318 u61 61),(R Z4086 u78 78),(R Z5770 u106 106)⟩,⟨(R (R Z859 u82 82) u89 89),Z2663,(R (R Z4959 u78 78) u91 91),(R (R Z7283 u75 75) u108 108)⟩,⟨(R Z1363 u28 28),(R u57 Z2947 57),(R (R Z5237 u96 96) u106 106),(R (R Z7828 u52 52) u108 108)⟩,⟨(R u7 Z1984 7),Z3619,(R (R Z5608 u96 96) u106 106),(R u7 Z1984 7)⟩⟩,⟨⟨(R u71 Z321 71),Z2428,(R (R Z4432 u96 96) u106 106),(R (R (R Z6779 u68 68) u80 80) u82 82)⟩,⟨(R u93 Z1051 93),Z2772,(R (R (R Z5003 u38 38) u78 78) u102 102),(R Z7515 u82 82)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u57 Z3033 57),(R Z5268 u106 106),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2047,Z3762,(R Z5644 u96 96),Z2047⟩⟩,⟨⟨(R u71 Z364 71),Z2488,(R Z4558 u106 106),(R Z6834 u68 68)⟩,⟨(R (R Z1124 u82 82) u94 94),(R u63 Z2827 63),(R Z5025 u78 78),(R Z7623 u108 108)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5456 u38 38) u91 91) u102 102),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u121 Z2121 121),Z3829,Z5689,(R u121 Z2121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2244,Z3881,(R (R Z5735 u38 38) u102 102)⟩,⟨(R u71 Z745 71),(R (R Z2608 u82 82) u122 122),(R Z4925 u78 78),(R (R Z6880 u68 68) u108 108)⟩,⟨Z1197,Z2920,(R (R (R Z5144 u38 38) u84 84) u102 102),Z7800⟩,⟨Z1833,Z3428,(R Z5589 u96 96),Z1833⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2348,(R Z4142 u84 84),(R Z5779 u106 106)⟩,⟨Z926,Z2695,(R (R (R Z4981 u78 78) u96 96) u106 106),(R (R Z7398 u80 80) u82 82)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u121 Z2961 121),(R Z5243 u96 96),(R (R Z7844 u52 52) u108 108)⟩,⟨(R u7 Z1996 7),Z3647,(R (R Z5612 u96 96) u106 106),(R u7 Z1996 7)⟩⟩,⟨⟨(R u71 Z328 71),Z2440,Z4490,(R (R Z6788 u68 68) u80 80)⟩,⟨(R u93 Z1067 93),(R u62 Z2783 62),(R (R (R Z5007 u38 38) u78 78) u102 102),(R (R Z7548 u82 82) u108 108)⟩,⟨(R u65 Z1692 65),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5308 u124 124),(R u65 Z1692 65)⟩,⟨Z2073,Z3780,(R (R Z5656 u38 38) u102 102),Z2073⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z2506 u80 80) u108 108),Z4610,(R Z6856 u68 68)⟩,⟨(R u7 Z1141 7),(R u63 Z2840 63),(R Z5036 u78 78),(R Z7701 u108 108)⟩,⟨Z1773,Z3324,(R (R (R Z5461 u38 38) u91 91) u102 102),Z1773⟩,⟨(R Z2159 u10 10),Z3854,(R (R (R Z5709 u38 38) u102 102) u106 106),(R Z2159 u10 10)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2250,Z3885,(R (R (R Z5741 u38 38) u102 102) u124 124)⟩,⟨Z762,(R Z2635 u52 52),(R Z4930 u78 78),(R Z7239 u75 75)⟩,⟨Z1224,Z2924,(R (R Z5154 u84 84) u106 106),(R Z7812 u108 108)⟩,⟨(R (R Z1868 u68 68) u108 108),Z3498,(R (R (R (R Z5598 u38 38) u96 96) u102 102) u106 106),(R (R Z1868 u68 68) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u62 Z2364 62),(R Z4178 u84 84),(R Z5814 u124 124)⟩,⟨(R Z966 u84 84),(R (R Z2718 u84 84) u124 124),(R (R Z4987 u78 78) u96 96),(R Z7469 u80 80)⟩,⟨(R u62 Z1516 62),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5258 u38 38) u102 102) u106 106),(R u62 Z1516 62)⟩,⟨(R u71 Z2012 71),Z3713,(R Z5617 u96 96),(R u71 Z2012 71)⟩⟩,⟨⟨(R u71 Z332 71),Z2459,(R (R Z4518 u38 38) u102 102),(R (R (R Z6802 u68 68) u82 82) u108 108)⟩,⟨Z1081,(R u126 Z2800 126),(R (R Z5012 u78 78) u106 106),(R Z7584 u108 108)⟩,⟨(R u65 Z1703 65),(R u62 Z3192 62),(R (R Z5436 u91 91) u96 96),(R u65 Z1703 65)⟩,⟨(R Z2079 u102 102),Z3801,(R Z5663 u106 106),(R Z2079 u102 102)⟩⟩,⟨⟨Z599,(R u121 Z2535 121),(R Z4666 u124 124),(R (R Z6861 u52 52) u68 68)⟩,⟨(R u71 Z1163 71),(R Z2877 u127 127),(R (R Z5052 u78 78) u124 124),(R Z7714 u108 108)⟩,⟨Z1813,Z3351,(R (R Z5468 u91 91) u106 106),Z1813⟩,⟨Z2194,Z3861,(R (R (R Z5713 u38 38) u102 102) u106 106),Z2194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z2213,Z3873,(R (R (R Z5723 u38 38) u102 102) u124 124)⟩,⟨(R Z677 u10 10),(R u121 Z2547 121),(R (R (R (R Z4910 u38 38) u78 78) u84 84) u102 102),(R Z6868 u68 68)⟩,⟨(R u71 Z1172 71),(R (R Z2903 u52 52) u64 64),(R (R (R Z5100 u84 84) u91 91) u124 124),(R Z7727 u108 108)⟩,⟨Z1820,Z3385,(R Z5489 u91 91),Z1820⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2267 u12 12),(R Z4074 u78 78),(R Z5754 u106 106)⟩,⟨(R u1 Z814 1),Z2646,(R (R (R Z4953 u78 78) u91 91) u96 96),(R (R Z7274 u75 75) u108 108)⟩,⟨Z1353,(R u57 Z2935 57),(R (R Z5220 u91 91) u124 124),(R Z7825 u52 52)⟩,⟨(R Z1920 u102 102),Z3613,(R (R (R Z5604 u38 38) u96 96) u102 102),(R Z1920 u102 102)⟩⟩,⟨⟨(R u71 Z318 71),(R u63 Z2407 63),(R Z4322 u91 91),(R (R Z6753 u68 68) u75 75)⟩,⟨Z976,(R Z2766 u125 125),(R Z4993 u78 78),(R Z7494 u82 82)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R u63 (R u57 Z3029 57) 63),(R (R Z5264 u38 38) u102 102),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u71 Z2023 71),Z3754,(R Z5632 u96 96),(R u71 Z2023 71)⟩⟩,⟨⟨(R u7 Z343 7),(R Z2477 u64 64),(R (R (R Z4546 u38 38) u102 102) u124 124),(R (R Z6814 u68 68) u108 108)⟩,⟨Z1102,(R u126 Z2816 126),(R (R (R Z5019 u78 78) u106 106) u124 124),(R Z7614 u108 108)⟩,⟨Z1741,(R u126 Z3207 126),(R (R Z5452 u91 91) u124 124),Z1741⟩,⟨(R u57 Z2089 57),Z3823,Z5676,(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z2239 u75 75) u108 108),Z3877,(R (R (R Z5730 u38 38) u102 102) u124 124)⟩,⟨(R u7 Z716 7),(R Z2582 u52 52),(R (R (R Z4919 u78 78) u84 84) u124 124),(R Z6877 u68 68)⟩,⟨Z1187,Z2911,(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z7787 u108 108)⟩,⟨Z1827,Z3422,(R (R Z5506 u91 91) u124 124),Z1827⟩⟩,⟨⟨(R Z163 u12 12),Z2325,(R Z4102 u78 78),(R (R Z5772 u106 106) u124 124)⟩,⟨Z868,Z2664,(R (R (R Z4964 u78 78) u91 91) u124 124),(R Z7375 u52 52)⟩,⟨(R Z1365 u28 28),(R (R u57 Z2948 57) u61 61),(R Z5238 u96 96),(R Z7829 u108 108)⟩,⟨(R u7 Z1986 7),Z3620,(R (R Z5609 u96 96) u106 106),(R u7 Z1986 7)⟩⟩,⟨⟨(R u71 Z322 71),Z2431,(R Z4434 u96 96),(R (R Z6780 u68 68) u80 80)⟩,⟨(R u93 Z1054 93),(R u62 Z2774 62),(R (R (R Z5004 u38 38) u78 78) u102 102),(R (R Z7518 u82 82) u108 108)⟩,⟨(R (R Z1632 u28 28) u64 64),(R u121 Z3058 121),(R Z5270 u106 106),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2048,Z3763,(R (R Z5650 u96 96) u124 124),Z2048⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2502 u80 80) u108 108),(R Z4562 u106 106),(R (R Z6835 u68 68) u108 108)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u63 Z2830 63),(R Z5026 u78 78),(R Z7627 u108 108)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5457 u38 38) u91 91) u102 102),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R u121 Z2123 121),Z3830,(R Z5691 u124 124),(R u121 Z2123 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2245,Z3882,(R (R (R Z5736 u38 38) u102 102) u124 124)⟩,⟨(R u71 Z746 71),(R (R Z2611 u82 82) u122 122),(R (R (R Z4926 u38 38) u78 78) u102 102),(R (R Z7202 u75 75) u82 82)⟩,⟨Z1199,Z2921,(R (R (R Z5145 u38 38) u84 84) u102 102),(R Z7801 u52 52)⟩,⟨Z1836,Z3452,(R Z5591 u96 96),Z1836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u62 Z2354 62),(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R Z5784 u106 106) u124 124)⟩,⟨Z938,Z2698,(R (R Z4982 u78 78) u96 96),(R (R Z7400 u80 80) u82 82)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z5244 u96 96),(R Z7845 u108 108)⟩,⟨(R u7 Z1997 7),Z3707,(R (R Z5613 u96 96) u106 106),(R u7 Z1997 7)⟩⟩,⟨⟨(R u71 Z329 71),(R Z2452 u127 127),Z4502,(R (R (R Z6789 u68 68) u80 80) u108 108)⟩,⟨Z1072,(R u62 Z2787 62),(R (R (R Z5008 u38 38) u78 78) u102 102),(R (R Z7557 u82 82) u108 108)⟩,⟨(R u65 Z1694 65),(R (R Z3094 u28 28) u64 64),(R Z5310 u124 124),(R u65 Z1694 65)⟩,⟨Z2074,Z3784,(R (R Z5657 u38 38) u102 102),Z2074⟩⟩,⟨⟨(R Z514 u12 12),(R u57 Z2509 57),(R Z4614 u124 124),(R Z6858 u68 68)⟩,⟨(R u7 Z1146 7),Z2852,(R Z5038 u78 78),(R Z7708 u108 108)⟩,⟨Z1787,Z3326,(R (R (R (R Z5462 u38 38) u91 91) u102 102) u124 124),Z1787⟩,⟨(R Z2161 u10 10),Z3858,(R (R (R Z5710 u38 38) u102 102) u106 106),(R Z2161 u10 10)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2253,Z3886,(R (R (R Z5745 u38 38) u102 102) u124 124)⟩,⟨Z772,(R Z2637 u52 52),(R Z4932 u78 78),(R Z7241 u75 75)⟩,⟨(R (R Z1229 u84 84) u96 96),Z2925,(R (R Z5176 u84 84) u124 124),(R (R Z7813 u52 52) u108 108)⟩,⟨(R (R Z1869 u68 68) u108 108),Z3505,(R (R (R Z5599 u38 38) u96 96) u102 102),(R (R Z1869 u68 68) u108 108)⟩⟩,⟨⟨Z247,(R u62 Z2367 62),(R (R Z4182 u84 84) u124 124),(R Z6345 u80 80)⟩,⟨(R (R Z967 u84 84) u91 91),Z2719,(R (R Z4988 u78 78) u96 96),(R (R Z7470 u80 80) u108 108)⟩,⟨(R u62 Z1520 62),(R u63 (R u57 Z3019 57) 63),(R (R Z5259 u38 38) u102 102),(R u62 Z1520 62)⟩,⟨(R u71 Z2016 71),Z3716,(R Z5618 u96 96),(R u71 Z2016 71)⟩⟩,⟨⟨(R u71 Z333 71),Z2461,(R (R Z4526 u38 38) u102 102),(R (R (R Z6804 u52 52) u68 68) u82 82)⟩,⟨Z1087,(R u126 Z2803 126),(R (R Z5015 u78 78) u106 106),Z7585⟩,⟨Z1712,(R u62 Z3193 62),(R (R (R Z5441 u91 91) u96 96) u124 124),Z1712⟩,⟨(R Z2080 u102 102),Z3803,(R Z5665 u106 106),(R Z2080 u102 102)⟩⟩,⟨⟨(R u93 Z641 93),(R u121 Z2538 121),(R Z4686 u124 124),(R Z6864 u68 68)⟩,⟨(R u71 Z1165 71),Z2878,(R (R Z5054 u78 78) u124 124),Z7715⟩,⟨Z1814,Z3353,(R (R Z5470 u91 91) u106 106),Z1814⟩,⟨Z2196,Z3862,(R (R (R Z5714 u38 38) u102 102) u106 106),Z2196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2226,Z3874,(R (R Z5726 u38 38) u102 102)⟩,⟨(R Z678 u10 10),(R u121 Z2548 121),(R (R (R Z4911 u78 78) u84 84) u106 106),(R (R Z6874 u68 68) u108 108)⟩,⟨(R u71 Z1174 71),(R (R Z2904 u52 52) u64 64),(R (R (R (R Z5116 u38 38) u84 84) u96 96) u102 102),(R (R Z7728 u52 52) u108 108)⟩,⟨Z1822,Z3386,(R Z5491 u91 91),Z1822⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2295,(R (R (R Z4078 u38 38) u78 78) u102 102),(R Z5757 u106 106)⟩,⟨(R u65 Z849 65),Z2660,(R (R (R (R Z4955 u38 38) u78 78) u91 91) u102 102),(R Z7275 u75 75)⟩,⟨Z1355,(R u57 Z2939 57),(R Z5235 u96 96),Z7826⟩,⟨(R Z1921 u102 102),Z3615,(R (R (R Z5605 u38 38) u96 96) u102 102),(R Z1921 u102 102)⟩⟩,⟨⟨(R u71 Z319 71),(R u63 Z2413 63),(R (R (R Z4326 u38 38) u91 91) u102 102),(R (R Z6757 u68 68) u75 75)⟩,⟨Z982,(R Z2767 u125 125),(R (R Z5000 u78 78) u124 124),(R (R Z7497 u82 82) u108 108)⟩,⟨Z1614,(R u63 (R u57 Z3030 57) 63),(R (R Z5265 u38 38) u102 102),Z1614⟩,⟨Z2030,Z3756,(R (R Z5636 u96 96) u124 124),Z2030⟩⟩,⟨⟨(R u7 Z344 7),(R Z2479 u64 64),(R (R (R Z4547 u38 38) u102 102) u124 124),(R (R Z6816 u52 52) u68 68)⟩,⟨Z1106,Z2825,(R Z5023 u78 78),Z7615⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R (R Z5454 u38 38) u91 91) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨(R u57 Z2093 57),Z3826,(R Z5678 u124 124),(R u57 Z2093 57)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z2240 u75 75) u108 108),Z3879,(R (R Z5732 u38 38) u102 102)⟩,⟨(R u7 Z722 7),Z2589,(R (R Z4922 u78 78) u91 91),(R (R Z6878 u68 68) u108 108)⟩,⟨Z1193,Z2916,(R (R (R (R Z5138 u38 38) u84 84) u102 102) u106 106),Z7798⟩,⟨Z1829,Z3425,(R (R (R Z5587 u38 38) u96 96) u102 102),Z1829⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z2342 u125 125),(R Z4110 u78 78),(R Z5776 u106 106)⟩,⟨Z877,Z2665,(R (R Z4979 u78 78) u96 96),(R Z7379 u108 108)⟩,⟨(R u93 Z1487 93),(R u121 Z2955 121),(R Z5240 u96 96),(R Z7830 u52 52)⟩,⟨(R u7 Z1987 7),Z3642,(R (R Z5610 u96 96) u106 106),(R u7 Z1987 7)⟩⟩,⟨⟨(R u71 Z325 71),Z2432,Z4478,(R (R Z6782 u68 68) u80 80)⟩,⟨(R u93 Z1058 93),(R u62 Z2777 62),(R (R (R Z5005 u38 38) u78 78) u102 102),(R (R Z7520 u52 52) u82 82)⟩,⟨(R u1 Z1663 1),(R (R (R Z3069 u91 91) u124 124) u127 127),(R Z5274 u106 106),(R u1 Z1663 1)⟩,⟨Z2061,Z3776,(R (R (R Z5653 u38 38) u102 102) u106 106),Z2061⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z4582 u106 106) u124 124),(R (R Z6837 u52 52) u68 68)⟩,⟨(R (R Z1128 u82 82) u94 94),(R u63 Z2836 63),(R (R Z5027 u78 78) u124 124),(R Z7669 u108 108)⟩,⟨(R (R (R Z1764 u66 66) u102 102) u106 106),(R u126 Z3304 126),(R (R (R Z5458 u38 38) u91 91) u102 102),(R (R (R Z1764 u66 66) u102 102) u106 106)⟩,⟨(R u121 Z2126 121),Z3833,(R Z5696 u124 124),(R u121 Z2126 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z2247,Z3883,(R (R Z5739 u38 38) u102 102)⟩,⟨(R u71 Z751 71),(R (R Z2612 u82 82) u122 122),(R (R Z4927 u78 78) u106 106),(R (R Z7204 u75 75) u82 82)⟩,⟨Z1200,Z2922,(R (R (R (R Z5146 u38 38) u84 84) u102 102) u124 124),(R Z7806 u52 52)⟩,⟨(R Z1865 u108 108),Z3458,(R Z5593 u96 96),(R Z1865 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u62 Z2358 62),(R Z4154 u84 84),(R (R Z5786 u106 106) u124 124)⟩,⟨Z940,Z2704,(R (R Z4984 u78 78) u96 96),(R Z7412 u80 80)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u62 (R u57 Z2966 57) 62),(R (R Z5245 u96 96) u124 124),(R (R Z7849 u52 52) u108 108)⟩,⟨(R u71 Z2007 71),Z3708,(R (R Z5614 u96 96) u106 106),(R u71 Z2007 71)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2453 u127 127),(R Z4506 u124 124),(R (R Z6799 u68 68) u82 82)⟩,⟨Z1077,(R u62 Z2790 62),(R (R (R Z5009 u38 38) u78 78) u102 102),Z7581⟩,⟨(R u65 Z1695 65),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R (R Z5432 u38 38) u91 91) u96 96) u102 102),(R u65 Z1695 65)⟩,⟨Z2076,Z3786,(R (R Z5659 u38 38) u102 102),Z2076⟩⟩,⟨⟨(R Z515 u12 12),(R u57 Z2512 57),Z4650,(R (R Z6859 u68 68) u108 108)⟩,⟨(R u71 Z1158 71),Z2854,(R (R Z5040 u78 78) u124 124),(R Z7710 u52 52)⟩,⟨Z1788,Z3335,(R (R Z5464 u91 91) u106 106),Z1788⟩,⟨(R Z2162 u10 10),Z3859,(R (R (R Z5711 u38 38) u102 102) u106 106),(R Z2162 u10 10)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2254,Z3939,(R (R Z5747 u38 38) u102 102)⟩,⟨Z773,Z2640,(R Z4933 u78 78),(R (R Z7244 u75 75) u108 108)⟩,⟨(R (R Z1230 u84 84) u96 96),Z2926,(R (R Z5190 u84 84) u124 124),(R Z7815 u52 52)⟩,⟨Z1911,Z3528,(R (R (R Z5601 u38 38) u96 96) u102 102),Z1911⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R u126 Z2377 126),Z4206,Z6597⟩,⟨(R (R Z968 u84 84) u91 91),(R Z2741 u61 61),(R (R (R Z4989 u78 78) u96 96) u124 124),(R Z7473 u80 80)⟩,⟨Z1553,(R u57 Z3020 57),(R (R Z5261 u38 38) u102 102),Z1553⟩,⟨(R u71 Z2018 71),Z3732,(R Z5620 u96 96),(R u71 Z2018 71)⟩⟩,⟨⟨(R u7 Z339 7),Z2463,(R (R Z4529 u38 38) u102 102),(R Z6807 u68 68)⟩,⟨Z1088,(R u126 Z2807 126),(R (R Z5016 u78 78) u106 106),(R Z7586 u52 52)⟩,⟨Z1720,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z5443 u38 38) u91 91) u102 102),Z1720⟩,⟨Z2081,Z3805,(R Z5668 u106 106),Z2081⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R u121 Z2541 121),(R Z4702 u124 124),(R (R Z6865 u68 68) u108 108)⟩,⟨(R u71 Z1167 71),Z2882,(R (R (R Z5062 u38 38) u84 84) u102 102),(R Z7716 u52 52)⟩,⟨Z1816,Z3357,(R (R (R Z5471 u91 91) u106 106) u124 124),Z1816⟩,⟨Z2198,Z3863,(R (R (R (R Z5715 u38 38) u102 102) u106 106) u124 124),Z2198⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12499 ok12499)
