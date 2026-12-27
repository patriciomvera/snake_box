import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470121500) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 105565196386356) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 8265096208204882935862) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194605) (lf 7674521151578461880332) (lf 7584194605) (lf 7584194605))) (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 128657088397396) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906966672) (lf 8634058116775067467840) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 117657073008712) (lf 14027202705) (lf 14027202705)) (node (lf 12148048020) (lf 1080958476085690412) (lf 12148048020) (lf 12148048020)) (node (lf 123709622509781) (lf 9150621005030519259220) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326247) (lf 6051252716781923729434) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8486421107193269551156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 5903633718300100444168) (lf 15772475619) (lf 15772475619)) (node (lf 3359063) (lf 7969885243834116915238) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1138823) (lf 11543830572) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 117659958689846) (lf 12148056197) (lf 12148056197)) (node (lf 121510062301387) (lf 8855491097756464660534) (lf 121510062301387) (lf 121510062301387)) (node (lf 110620845065368920025317422) (lf 7674566187574735667212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 1008905281906409524) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 963886874261880904) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 7969786154746709934100) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 171531867521076) (lf 9150593961442522431532) (lf 171531867521076) (lf 171531867521076)) (node (lf 121510733373595) (lf 9150639026026098540640) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424567) (lf 7674737332057157451802) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 9150548929844295155764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127558517031076) (lf 7231862342004387381256) (lf 127558517031076) (lf 127558517031076)) (node (lf 3514795) (lf 7969903260431649685546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 13691314252) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 131953878499386) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 8634058113476532584506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057856721) (lf 7969759128750899150860) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 8264952087519248678956) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573217476) (lf 1080987063388209224) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293453) (lf 7231844335302459260950) (lf 3293453) (lf 3293453))) (node (node (lf 14295670933) (lf 1117010364661170262) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 7084387492795500675124) (lf 4362575917) (lf 4362575917)) (node (lf 8265136760400524181660) (lf 936833393143447578) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227973) (lf 7305793446681575456800) (lf 3227973) (lf 3227973))) (node (node (lf 990879889489035404) (lf 8043645193033766928412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852103) (lf 8043618185729653817398) (lf 48933703852103) (lf 48933703852103)) (node (lf 127558852821158) (lf 7305793433487435923464) (lf 127558852821158) (lf 127558852821158)) (node (lf 3375473) (lf 972874283917967408) (lf 3375473) (lf 3375473)))) (node (node (node (lf 188423) (lf 16107266160) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 15033172040) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 8265060184905422045248) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007699) (lf 7674755338759085572108) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 105562176553024) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 8633913990591875072044) (lf 12148170915) (lf 12148170915)) (node (lf 14430134471) (lf 9150593979034708475980) (lf 14430134471) (lf 14430134471)) (node (lf 3440925) (lf 7305793441184017317910) (lf 3440925) (lf 3440925))) (node (node (lf 10805764245) (lf 100066027552796) (lf 10805764245) (lf 10805764245)) (node (lf 12953460897) (lf 8633941016587685855284) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401054597152) (lf 972891876976427088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440973) (lf 7969759141945038684196) (lf 3440973) (lf 3440973))) (node (node (lf 123705863938193) (lf 9150666010240467468316) (lf 123705863938193) (lf 123705863938193)) (node (lf 99135754527527676485877828) (lf 963870381587365942) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 8560262136579375169606) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 819740903416971292) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 117659824472116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 8486466144289054965814) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 6272586616372495335436) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269899) (lf 1080958477897957420) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 123159664394326) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 8855446067257749012544) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 6125039689778361270292) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 126452897726536) (lf 1812111379) (lf 1812111379)) (node (lf 12282388647) (lf 8265060173910305767468) (lf 12282388647) (lf 12282388647)) (node (lf 16711885015) (lf 9150566962934502342742) (lf 16711885015) (lf 16711885015)) (node (lf 3309867) (lf 7305631313796454940698) (lf 3309867) (lf 3309867))) (node (node (lf 120407060603027) (lf 8855211860285916020764) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 7896161325630509187124) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 7674521149379438624776) (lf 15772442787) (lf 15772442787)) (node (lf 3359067) (lf 7231916403891613597738) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 12080734260) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 128655075131446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301381) (lf 7822284280641524072506) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 6272631652368769122316) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 1116991671687872523) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623764) (lf 1080980466318344264) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3482023) (lf 882786898207604756) (lf 3482023) (lf 3482023))) (node (node (lf 10182836931262867980292) (lf 981901273039798283) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104750433446281242) (lf 6863008549512073887796) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 120410684874907) (lf 666609718516678668) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277113) (lf 7969930273233320935450) (lf 3277113) (lf 3277113))) (node (node (lf 88521223397525) (lf 8043600157037493141532) (lf 88521223397525) (lf 88521223397525)) (node (lf 127007486173379) (lf 8855419039062914973748) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273482279) (lf 738665113061720072) (lf 57731273482279) (lf 57731273482279)) (node (lf 3228009) (lf 8560262121186212380714) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 116561118134336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 9150639005135377612858) (lf 7449747535) (lf 7449747535)) (node (lf 132506990739664) (lf 7305703363693911605260) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1433745) (lf 864793392096739386) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 6863008545114027376684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573102740) (lf 1080992560946430024) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260687) (lf 720658411133599766) (lf 3260687) (lf 3260687))) (node (node (lf 7822230220957683957892) (lf 1117012562409111563) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 7896044232040197341236) (lf 4094009373) (lf 4094009373)) (node (lf 1843415) (lf 87968782860320) (lf 1843415) (lf 1843415)) (node (lf 3260743) (lf 882793495277371424) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 9150422830154240180278) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 8560172030501967134728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506545) (lf 891820485741428804) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1237127) (lf 819749699509993516) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 16643981384) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901283135817486237712) (lf 9150503900445091135552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 936825695689637900) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 963875882433953856) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 7527136367765052981292) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 9150666036628746534988) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211553) (lf 882787997719232534) (lf 3211553) (lf 3211553))) (node (node (lf 14563942551) (lf 112160655638556) (lf 14563942551) (lf 14563942551)) (node (lf 5033730115) (lf 954862082686779444) (lf 5033730115) (lf 5033730115)) (node (lf 15101272273) (lf 5534653800828964536328) (lf 15101272273) (lf 15101272273)) (node (lf 3178833) (lf 8560081973902582349860) (lf 3178833) (lf 3178833))) (node (node (lf 15101075617) (lf 105564659515436) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 1080963973643829302) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 7305577262904345001996) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375485) (lf 936859780550099018) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 548883) (lf 548883)) (node (lf 1315079680977813508) (lf 128654940913716) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 44535388921869) (lf 8265123229802647207990) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7674539165976971395084) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 98965375221812) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 136353804124246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 9150639008433912496192) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 7674566191972782178324) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 963882479772155980) (lf 12013707411) (lf 12013707411)) (node (lf 100617260679318) (lf 8634031084182186917932) (lf 100617260679318) (lf 100617260679318)) (node (lf 1117015867454570708) (lf 8855491115348650704982) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506477) (lf 6494019610548032061466) (lf 3506477) (lf 3506477))) (node (node (lf 981870491076804746) (lf 7084360458003596869660) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289221) (lf 8634031088580233429044) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906660517) (lf 7674539163777948139528) (lf 15906660517) (lf 15906660517)) (node (lf 3490139) (lf 8560081977201117233194) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 12483354682) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 12482838586) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323533) (lf 954865381221662778) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 8560027917512914272268) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980976582794) (lf 100064886849590) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 6715425585324827770924) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 1053959967663112264) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 7674755343157132083220) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626131) (lf 1080980468130512980) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824091) (lf 7822239241346715402292) (lf 12550824091) (lf 12550824091)) (node (lf 14832853197) (lf 792710508083281932) (lf 14832853197) (lf 14832853197)) (node (lf 3440955) (lf 7674593220167616217120) (lf 3440955) (lf 3440955))) (node (node (lf 121506572230797) (lf 837755297430192156) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 9150593965840568942644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808365639) (lf 7453232278088559411208) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391851) (lf 7969876242132420296752) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 126456722931776) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 981890277923422272) (lf 14027448523) (lf 14027448523)) (node (lf 1085497268139327664) (lf 792710507613519884) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1433735) (lf 918836583665713163) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 7822239236948668891180) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12618104419557713788950) (lf 8855392030659290234956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162391) (lf 6494019608349008805910) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044238822162438) (lf 1053965467436007520) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581239) (lf 9150422829054728552500) (lf 1581239) (lf 1581239)) (node (lf 1794255) (lf 909823889604427824) (lf 1794255) (lf 1794255)) (node (lf 3457353) (lf 891800694532128800) (lf 3457353) (lf 3457353))) (node (node (lf 10625612834976808796176) (lf 1116978477548503068) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 7896071254737473241142) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551800392) (lf 7674755336560062316552) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3473779) (lf 8560262135479863541828) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1188959098322862084) (lf 864785695783780396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 126457528238156) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 9150539929242110165056) (lf 132506252353743) (lf 132506252353743)) (node (lf 15168323762) (lf 7305586274501646270484) (lf 15168323762) (lf 15168323762))) (node (node (lf 10805715085) (lf 1053947873035026443) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 8855401042256591503444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195173) (lf 891795196973989910) (lf 3195173) (lf 3195173))) (node (node (lf 14563844233) (lf 123155772080156) (lf 14563844233) (lf 14563844233)) (node (lf 13624713411) (lf 1035926877187407924) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 7231754255613330292744) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293521) (lf 7969930278730879074340) (lf 3293521) (lf 3293521))) (node (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 8043699250522946633782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129758144315562) (lf 8559955859918876213260) (lf 129758144315562) (lf 129758144315562)) (node (lf 3473789) (lf 1044949470142070864) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 1053928084040663068) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 105565330604086) (lf 12148056227) (lf 12148056227)) (node (lf 12249124497688531386380) (lf 9150566945342316298294) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856929895) (lf 6272613637970259607564) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95117487743109) (lf 963869282075574283) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1035940071326974024) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 765693307895758868) (lf 892989) (lf 892989))) (node (node (lf 14161207443) (lf 1053954470104891403) (lf 14161207443) (lf 14161207443)) (node (lf 8120705077) (lf 8634058105779951190060) (lf 8120705077) (lf 8120705077)) (node (lf 1558312547386998810) (lf 9150593986731289870426) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309873) (lf 7969759136447480545306) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 7896017197248293535772) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 15637979301) (lf 7305631303900850290696) (lf 15637979301) (lf 15637979301)) (node (lf 3408225) (lf 7969885246033140170794) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 119859250413626) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 9150503897146556252218) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992464) (lf 6494019602851450667020) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 647185) (lf 963870385144250422) (lf 647185) (lf 647185)) (node (lf 11216124835161333678096) (lf 7527082324569524437036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510599237829) (lf 1080983764853276744) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765))) (node (node (lf 12147990677) (lf 981902375839809622) (lf 12147990677) (lf 12147990677)) (node (lf 4094124085) (lf 8486322028001467220020) (lf 4094124085) (lf 4094124085)) (node (lf 15101304989) (lf 936830094608564244) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 7305703374689027883040) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 864776895194464284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120453701) (lf 9150666023434607001652) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 7674611221371986198536) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244399) (lf 7969930285327948841008) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 15436177510) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022243) (lf 13690830920) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695947) (lf 1080969471201968192) (lf 1695947) (lf 1695947)) (node (lf 1007735) (lf 882782500161093644) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1053944574500093963) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 8633895976193365557292) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 8855419052257054507084) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 7305703369191469744150) (lf 3326231) (lf 3326231))) (node (node (lf 14429642899) (lf 1117021359777448042) (lf 14429642899) (lf 14429642899)) (node (lf 105565600006318) (lf 7896071253637961613364) (lf 105565600006318) (lf 105565600006318)) (node (lf 53332287299617) (lf 1044931878828441648) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293515) (lf 972865487824945184) (lf 3293515) (lf 3293515))) (node (node (lf 10805813393) (lf 8855446047466539712540) (lf 10805813393) (lf 10805813393)) (node (lf 57730333810761) (lf 8633941017687197483062) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016103) (lf 5534689831825006821388) (lf 16712016103) (lf 16712016103)) (node (lf 3375481) (lf 909835983762571334) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188989885118226438) (lf 954857688331354156) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 90673421238059478307602444) (lf 117661971955796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353681) (lf 8855401031261475225664) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 6125012668180596998164) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 112159514787912) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 9150449846254446313516) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 9150566961834990714964) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 8560226081394077073430) (lf 3211559) (lf 3211559))) (node (node (lf 118757994446996) (lf 136349911810076) (lf 118757994446996) (lf 118757994446996)) (node (lf 14161600707) (lf 7822338320538517733428) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 5682263782215928414216) (lf 1892579) (lf 1892579)) (node (lf 3424597) (lf 7674728331454972461094) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 131952938975276) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 8855355989767643299894) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194667) (lf 6493929530858903093260) (lf 7584194667) (lf 7584194667)) (lf 98965375057927))))) (node (node (node (node (node (lf 155653) (lf 774704900767711243) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 12080185396) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 9150539923744552026166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 675616917301673996) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 1008900883859898412) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 131955623329876) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986667575) (lf 7674539170375017906196) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252833928) (lf 119852807815179) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 1116987273641525292) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 8855491114249139077204) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162411) (lf 6125039693076896153626) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 774704902646890524) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 8633995059783214399540) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 6272568599774962565128) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 909818391576526886) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 119858981978166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323595) (lf 9150639002936354357302) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666798638) (lf 7969714092754625363980) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 95118293049477) (lf 1053941278180196404) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 981901273039798344) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 792714905660030996) (lf 3187075) (lf 3187075))) (node (node (lf 46731190509587) (lf 963886877550231636) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 8855491092258906521644) (lf 1531963) (lf 1531963)) (node (lf 14698569931) (lf 9150666047623862812768) (lf 14698569931) (lf 14698569931)) (node (lf 3178809) (lf 7969885237237047148570) (lf 3178809) (lf 3178809))) (node (node (lf 10478020867438799962132) (lf 7084369465202851627036) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821735768226848774) (lf 8265123228703135580212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757540286628) (lf 7305649318299359805448) (lf 129757540286628) (lf 129757540286628)) (node (lf 3539297) (lf 7969930282029413957674) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 4630618117) (lf 4630618117)) (node (lf 32438613270563) (lf 136351925076026) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 132507057856689) (lf 8560054939110678544396) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 81605370723245044590002182) (lf 1053942377691824182) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 8633886968994110799916) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573217428) (lf 1117015860944044104) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3326221) (lf 7305631311597431685142) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 1008926172627337306) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 837768491569725492) (lf 4362575901) (lf 4362575901)) (node (lf 15101288663) (lf 792721503199559712) (lf 15101288663) (lf 15101288663)) (node (lf 3162439) (lf 7674728328156437577760) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 8265006121918684200988) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 8264979114614571089974) (lf 57729796874311) (lf 57729796874311)) (node (lf 1044962122311188646) (lf 7453367386077380771848) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408241) (lf 7674737355146901635140) (lf 3408241) (lf 3408241)))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 15435874376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 8486421113790339317824) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 7969903243938975268876) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 918839882200645643) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 8855274919476792344620) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 9150621000632472748108) (lf 14430134423) (lf 14430134423)) (node (lf 3490077) (lf 7453367393773962166294) (lf 3490077) (lf 3490077))) (node (node (lf 10134659209) (lf 102265050841116) (lf 10134659209) (lf 10134659209)) (node (lf 12953452704) (lf 8855301945472603127860) (lf 12953452704) (lf 12953452704)) (node (lf 15101305049) (lf 1044949471014486096) (lf 15101305049) (lf 15101305049)) (node (lf 3457357) (lf 8560054952304818077732) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454621) (lf 98967589650476) (lf 123708011454621) (lf 123708011454621)) (node (lf 99135754527527676485861384) (lf 981884780365283382) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288176133265261609034) (lf 6272559594774731063308) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506553) (lf 972886378545872966) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 864776899690758172) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 8634040096878999814198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 7231817308207136849932) (lf 15906726061) (lf 15906726061))) (node (node (lf 1400971) (lf 1116987274916986924) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 126458199326806) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 9150593972437638709312) (lf 6107603027) (lf 6107603027)) (node (lf 2040040) (lf 6272613642368306118676) (lf 2040040) (lf 2040040))) (node (node (lf 1812127763) (lf 128649974579211) (lf 1812127763) (lf 1812127763)) (node (lf 12282388631) (lf 8633995055385167888428) (lf 12282388631) (lf 12282388631)) (node (lf 15101272277) (lf 8634085150467459645526) (lf 15101272277) (lf 15101272277)) (node (lf 3375405) (lf 7674566195271317061658) (lf 3375405) (lf 3375405))) (node (node (lf 120409073885339) (lf 9150359765465805717532) (lf 120409073885339) (lf 120409073885339)) (node (lf 13758931139) (lf 8043735278220454035508) (lf 13758931139) (lf 13758931139)) (node (lf 15638225093) (lf 7969669054559328321544) (lf 15638225093) (lf 15638225093)) (node (lf 3391835) (lf 7305703380186586021930) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 12214919222) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 131953610063926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323589) (lf 8265006138411358617658) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946257) (lf 7231862344203410636812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6346382602072256233604) (lf 1116991672963498036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433771) (lf 131957099724906) (lf 1433771) (lf 1433771)) (node (lf 12544308434414017740820) (lf 1117009263874179144) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795))) (node (node (lf 10537312403) (lf 1008922874092453972) (lf 10537312403) (lf 10537312403)) (node (lf 11585104750433446215706) (lf 7084369478396991160372) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 990912328639266970) (lf 666609718919331852) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309881) (lf 8560226083593100328986) (lf 3309881) (lf 3309881))) (node (node (lf 88521223397517) (lf 8264961085922410414108) (lf 88521223397517) (lf 88521223397517)) (node (lf 127008023044291) (lf 9150566944242804670516) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616135) (lf 6272640657369000624136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309929) (lf 972870985383084074) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000343173) (lf 14362435670) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 117660629778496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 918839882200711232) (lf 5302214727) (lf 5302214727)) (node (lf 132506990739632) (lf 7674638245168773726220) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1695889) (lf 864793392365174842) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880044) (lf 7084369473998944649260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 1117021358502264904) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 7231862349700968775702) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 1117012563684425818) (lf 1237015) (lf 1237015)) (node (lf 12953542839) (lf 8486340042399976734772) (lf 12953542839) (lf 12953542839)) (node (lf 1843407) (lf 936838890701586468) (lf 1843407) (lf 1843407)) (node (lf 3293511) (lf 7674737335355692335136) (lf 3293511) (lf 3293511))) (node (node (lf 53328528793629) (lf 954848888547246108) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259986953) (lf 864791188845625398) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 7674737322161552801800) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359091) (lf 7969930296323065118788) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 837764092583575563) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 116561923440716) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 7896161332227578953792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 8560262104693537964044) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 981890281211904064) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 7822284272944942678060) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 8043744303011894837332) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7453376400973216923670) (lf 3244321) (lf 3244321))) (node (node (lf 14563860617) (lf 116558702215196) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 963869282075738164) (lf 5033746499) (lf 5033746499)) (node (lf 15101272225) (lf 5682227753418909384712) (lf 15101272225) (lf 15101272225)) (node (lf 3211601) (lf 7674728330355460833316) (lf 3211601) (lf 3211601))) (node (node (lf 123708011454609) (lf 11543314476) (lf 123708011454609) (lf 123708011454609)) (node (lf 99739700883462732043010058) (lf 1116992771199664182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 7453151215494289850380) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391869) (lf 972888577569128522) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 981870486713761803) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 131953475846196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 8486484158687564480566) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 7969687071156861091852) (lf 1941709) (lf 1941709))) (node (node (lf 80999653353768227677749252) (lf 918833289358835764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 123159932829786) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 9150666030031676768320) (lf 14430150867) (lf 14430150867)) (node (lf 1007707) (lf 720657311621971988) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 981896874993221643) (lf 14161191059) (lf 14161191059)) (node (lf 4362526773) (lf 9150539918246993887276) (lf 4362526773) (lf 4362526773)) (node (lf 1794139) (lf 9150639020528540401750) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 7305676349792728727578) (lf 3178801) (lf 3178801))) (node (node (lf 981886983818403978) (lf 810733699665920028) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 13758931077) (lf 8855392017465150701620) (lf 13758931077) (lf 13758931077)) (node (lf 15235326117) (lf 7969687068957837836296) (lf 15235326117) (lf 15235326117)) (node (lf 3539291) (lf 7674728333653995716650) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 12483387450) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 112162668904506) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 1053944574500208698) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 738667312084975628) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980775231620) (lf 918834388870463542) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 6862999537914772619308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330785989) (lf 1080981565829988424) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 7969930269934786052116) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670547) (lf 1117009263874179083) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550758555) (lf 7896026217641687826484) (lf 12550758555) (lf 12550758555)) (node (lf 14832853149) (lf 936825696159399948) (lf 14832853149) (lf 14832853149)) (node (lf 3473723) (lf 6494019613846566944800) (lf 3473723) (lf 3473723))) (node (node (lf 88521223348365) (lf 7822257242551085383708) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 9150620987438333214772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029808136231) (lf 7674593206973476683784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 7674737344151785357360) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 15033524320) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 128655746220096) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 1008911876090298432) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 7305793435686459179020) (lf 974965) (lf 974965))) (node (node (lf 1695879) (lf 954865381221548043) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 7896026213243641315372) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511405016791359471638) (lf 9150539935839179931724) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 7305676347593705472022) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044239291965446) (lf 1080987065200279648) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581231) (lf 864790089333997620) (lf 1581231) (lf 1581231)) (node (lf 1761487) (lf 936845487368699952) (lf 1761487) (lf 1761487)) (node (lf 3162443) (lf 7969930276531855818784) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884652048) (lf 9150503880653881835548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 8043645207327418089526) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598311496) (lf 7969930263337716285448) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3506547) (lf 972885279034245188) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9740205138888510980100) (lf 94567328710700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651620) (lf 128656551526476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353741) (lf 8265105220901695832128) (lf 132506252353741) (lf 132506252353741)) (node (lf 991349) (lf 7674521155976508391444) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 1053947875249963072) (lf 11879456909) (lf 11879456909)) (node (lf 3557187605) (lf 8486367059599694495788) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348809) (lf 9150548947436481200212) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260709) (lf 7674755344256643710998) (lf 3260709) (lf 3260709))) (node (node (lf 14563942537) (lf 126454307012636) (lf 14563942537) (lf 14563942537)) (node (lf 14161584323) (lf 1053941275965325364) (lf 14161584323) (lf 14161584323)) (node (lf 1013430876934635680) (lf 7305541231908302716936) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3342673) (lf 8560262117887677497380) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 8265060179407863906358) (lf 113813212455107) (lf 113813212455107)) (node (lf 1062978719843958954) (lf 666609718046916620) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3506557) (lf 1044953868188581976) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 1080949681804935196) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 12214403126) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124496039062568972) (lf 8634085132875273601078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856929871) (lf 6493974566855176880140) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112709673787525) (lf 981883683873701940) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 1053954470104891464) (lf 14698602707) (lf 14698602707)) (node (lf 1711434936395595836) (lf 7231916391796985692180) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 12013756563) (lf 1053954472319729740) (lf 12013756563) (lf 12013756563)) (node (lf 171528109342772) (lf 9150566939844758159404) (lf 171528109342772) (lf 171528109342772)) (node (lf 12765696388194831515674) (lf 8855491117547673960538) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424565) (lf 7305703371390492999706) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 8486313007608072929308) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 8486466143189543338036) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906414757) (lf 7674566185375712411656) (lf 15906414757) (lf 15906414757)) (node (lf 3440993) (lf 8560181056392919564330) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 12886040640) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 123157785346106) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 8634031091878768312378) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 7231889365801174908940) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 253963) (lf 981884783385329718) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 7822230229749414133804) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237781) (lf 1117012562409111624) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 7674539171474529533974) (lf 3195149) (lf 3195149))) (node (node (lf 14295474325) (lf 1008923973604081750) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 8633895980591412068404) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 936831193717538838) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 7674638256163890004000) (lf 3522881) (lf 3522881))) (node (node (lf 990879889489084564) (lf 7527136358968959959068) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964805) (lf 7084387493895012302902) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608413863) (lf 7231916385199915925512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3285391) (lf 8560226095687728234544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 15704612970) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 14227767368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695943) (lf 1116998268757803072) (lf 1695943) (lf 1695943)) (node (lf 974947) (lf 7674737324360576057356) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1053944576715079738) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8855256905078282829868) (lf 3959873587) (lf 3959873587)) (node (lf 14564384967) (lf 9150566957436944203852) (lf 14564384967) (lf 14564384967)) (node (lf 3162395) (lf 7674638250666331865110) (lf 3162395) (lf 3162395))) (node (node (lf 14429905047) (lf 1117024658312331376) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 8043645206227906461748) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 972886379418288198) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342667) (lf 7231871364596804927524) (lf 3342667) (lf 3342667))) (node (node (lf 12953329821) (lf 9150593952646429409308) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852041) (lf 8855301946572114755638) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712081641) (lf 5682263784414951669772) (lf 16712081641) (lf 16712081641)) (node (lf 3408249) (lf 7969930297422576746566) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79174032212100) (lf 963864887586111532) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 119860995244116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670284) (lf 9150548936441364922432) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147479) (lf 6272586620770541846548) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 116557292929096) (lf 14026940553) (lf 14026940553)) (node (lf 12148162724) (lf 918828887084433452) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769429) (lf 8634085149367948017748) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 936831193247776790) (lf 3227943) (lf 3227943))) (node (node (lf 118757323341960) (lf 6641602571436743295004) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235342531) (lf 7896125296833490157620) (lf 15235342531) (lf 15235342531)) (node (lf 1925347) (lf 5903624711100845686792) (lf 1925347) (lf 1925347)) (node (lf 3473749) (lf 7969876236634862157862) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 9150503894947532996662) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742797) (lf 7231799293808627335180) (lf 7315742797) (lf 7315742797)) (lf 100064886702087))))) (node (node (node (node (node (lf 286725) (lf 774704907143184412) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 112162266251316) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 8043744286519220420662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 6051225687487578062860) (lf 16175177963) (lf 16175177963))) (node (node (lf 614411) (lf 1053936877918584843) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 136353669906516) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653840) (lf 8486511185782886891584) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2039929) (lf 7969687075554907602964) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 119856096297032) (lf 1204243) (lf 1204243)) (node (lf 3691307031) (lf 7822338316140471222316) (lf 3691307031) (lf 3691307031)) (node (lf 14564384981) (lf 9150639019429028773972) (lf 14564384981) (lf 14564384981)) (node (lf 3195179) (lf 6272613645666841002010) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 8855355988668131672116) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 7231799291609604079624) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 8560226090190170095654) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 12080701492) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 123157516910646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 9150666024534118629430) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521126143398363182) (lf 720652913575460876) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479093893) (lf 1080962875944468532) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 1008922871206674504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443))) (node (node (lf 46731190509573) (lf 963886874261880843) (lf 46731190509573) (lf 46731190509573)) (node (lf 33539064422427) (lf 9150638997438796218412) (lf 33539064422427) (lf 33539064422427)) (node (lf 14698569883) (lf 8855491124144743727206) (lf 14698569883) (lf 14698569883)) (node (lf 3211577) (lf 891797395997245466) (lf 3211577) (lf 3211577))) (node (node (lf 10478020867438799962124) (lf 819740898920677404) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217821735768159698950) (lf 8486484157588052852788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757942939812) (lf 7453223270889304653832) (lf 129757942939812) (lf 129757942939812)) (node (lf 3359079) (lf 8560226092389193351210) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630683653) (lf 14227767307) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 12885491776) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 9150593969139103825978) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 765688909849247756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187979) (lf 1080963975456096310) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 8855247897879028072492) (lf 132503030833297) (lf 132503030833297)) (node (lf 972894631594852500) (lf 1080990361923141704) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162383) (lf 7674566193072293806102) (lf 3162383) (lf 3162383))) (node (node (lf 117110136348821) (lf 1053962166686400523) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 7527109350565335220276) (lf 4094074925) (lf 4094074925)) (node (lf 1843419) (lf 936836691275677728) (lf 1843419) (lf 1843419)) (node (lf 3211591) (lf 7969876233336327274528) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 8486367050803601473564) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 8633913996089433210934) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008761233574) (lf 7674728314962298044424) (lf 127008761233574) (lf 127008761233574)) (node (lf 3457393) (lf 7969885260326791331908) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 15704342600) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 8633995066380284166208) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 7969930265536739541004) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 918839886428602432) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 9150422824656682041388) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 8855491109851092566092) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845))) (node (node (lf 14563860629) (lf 105563585773596) (lf 14563860629) (lf 14563860629)) (node (lf 1597507) (lf 9150449850652492824628) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 1044953869060997208) (lf 15101305041) (lf 15101305041)) (node (lf 3490125) (lf 7674638258362913259556) (lf 3490125) (lf 3490125))) (node (node (lf 12953329809) (lf 100067101294636) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 1008906378532159542) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 6493920523659648335884) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3187075) (lf 1044943972583931974) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 85771235688476) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 123157382692916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 1974509) (lf 7305604284502109274124) (lf 1974509) (lf 1974509))) (node (node (lf 1663115) (lf 819754097556504628) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 128657222615126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 8634112159970596012096) (lf 6107619411) (lf 6107619411)) (node (lf 2040024) (lf 7231844334202947633172) (lf 2040024) (lf 2040024))) (node (node (lf 10134659219) (lf 128652189450312) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8855355984270085161004) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 8855446079352376918102) (lf 16711885013) (lf 16711885013)) (node (lf 3391789) (lf 7969714100451206758426) (lf 3391789) (lf 3391789))) (node (node (lf 120409073868947) (lf 6715425576528734748700) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295802051) (lf 8265096207105371308084) (lf 14295802051) (lf 14295802051)) (node (lf 15638225061) (lf 5903651732698609958920) (lf 15638225061) (lf 15638225061)) (node (lf 3440987) (lf 7674638261661448142890) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 12214255627) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 8633941019886220738618) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946225) (lf 7674584201973245181964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7526974222789667537028) (lf 864791193073483830) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433767) (lf 136355146301546) (lf 1433767) (lf 1433767)) (node (lf 12544308436063486509076) (lf 981902372551442504) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178761) (lf 7969885233938512265236) (lf 3178761) (lf 3178761))) (node (node (lf 12147925139) (lf 1053958868151468043) (lf 12147925139) (lf 12147925139)) (node (lf 94905178115550791936065562) (lf 819754093060210740) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305051) (lf 693631316683603980) (lf 15101305051) (lf 15101305051)) (node (lf 3359035) (lf 8560262112390119358490) (lf 3359035) (lf 3359035))) (node (node (lf 86322065875085) (lf 8855256896282189807644) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 8634085131775761973300) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 7231871349203642138632) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342697) (lf 7305793455477668479024) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074084997) (lf 14630838362) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 119859653066816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 954868679756546112) (lf 7449731147) (lf 7449731147)) (node (lf 132506990543024) (lf 7969786150348663422988) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433739) (lf 102259413696523) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 819749695013699628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1117024657037197384) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 7674584207470803320854) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856606773254) (lf 1035951068926492768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953542831) (lf 8633913994989921583156) (lf 12953542831) (lf 12953542831)) (node (lf 14698602703) (lf 936839989810561062) (lf 14698602703) (lf 14698602703)) (node (lf 3342663) (lf 7969885240535582031904) (lf 3342663) (lf 3342663))) (node (node (lf 53328528777233) (lf 963856087936204828) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852101) (lf 7527136373262611120182) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 7969885227341442498568) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391859) (lf 8560226106682844512324) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 864785695515344940) (lf 1630343) (lf 1630343)) (node (lf 59926672416811) (lf 119860458373196) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085573325) (lf 8265096213702441074752) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 972854492708667404) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 1035933476472012864) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 7896071249239915102252) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 8265105231896812109908) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 7674737329858134196246) (lf 3277089) (lf 3277089))) (node (node (lf 10805747849) (lf 117658213859356) (lf 10805747849) (lf 10805747849)) (node (lf 6644359235) (lf 981883680853655604) (lf 6644359235) (lf 6644359235)) (node (lf 15101206689) (lf 5903588682303826657288) (lf 15101206689) (lf 15101206689)) (node (lf 3244369) (lf 7674737337554715590692) (lf 3244369) (lf 3244369))) (node (node (lf 1008911880453062800) (lf 112161729380396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291179273090748661770) (lf 7822338321638029361206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129758144512202) (lf 7674512144379207122956) (lf 129758144512202) (lf 129758144512202)) (node (lf 3416479) (lf 8560262142076933308496) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087766876188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 8634058111277509328950) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 6051252709085342334988) (lf 1941677) (lf 1941677))) (node (node (lf 81000833945388945089052676) (lf 954862082686615563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 963882476215304264) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 6494019607249497178132) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 981896878281670732) (lf 10403111059) (lf 10403111059)) (node (lf 8120623157) (lf 9150548925446248644652) (lf 8120623157) (lf 8120623157)) (node (lf 1558312547387064394) (lf 8634085152666482901082) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))) (node (node (lf 8043618171440365453450) (lf 7527082315773431414812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295801989) (lf 9150539922645040398388) (lf 14295801989) (lf 14295801989)) (node (lf 15906709701) (lf 6125039683181291503624) (lf 15906709701) (lf 15906709701)) (node (lf 3318163) (lf 7969876238833885413418) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 12885426183) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 116560715481146) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886822541) (lf 1116994970222919738) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722499121) (lf 7231871351402665394188) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 253969) (lf 954863185889493046) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 7084360466799689891884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330785941) (lf 1117010363385823304) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293449) (lf 8560226080294565445652) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 1117009265149542484) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816283967642) (lf 8043600170231632674868) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305045) (lf 972854493178429452) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 765699904965525536) (lf 3506491) (lf 3506491))) (node (node (lf 121506840682637) (lf 8633913981795782049820) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575865442438) (lf 8855491096656953032756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108203214782563847118798918) (lf 7969741112153366380552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457387) (lf 7969885249331675054128) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 131954281152576) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712335) (lf 1035933474257174592) (lf 1712335) (lf 1712335)) (node (lf 958563) (lf 7674728317161321299980) (lf 958563) (lf 958563))) (node (node (lf 1695919) (lf 963872580610506763) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8043600165833586163756) (lf 1466419) (lf 1466419)) (node (lf 14564384979) (lf 8855401037858544992332) (lf 14564384979) (lf 14564384979)) (node (lf 3277079) (lf 765694407407386646) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 1117015862219309152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532087) (lf 7527136372163099492404) (lf 1532087) (lf 1532087)) (node (lf 123159933796558) (lf 936845487771353136) (lf 123159933796558) (lf 123159933796558)) (node (lf 3195211) (lf 936836690805915680) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516225552) (lf 9150539909450900865052) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 8265006136212335362102) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044872) (lf 8560226073697495678984) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539315) (lf 7674755370644922777670) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205138888510980100) (lf 918828887084204043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651596) (lf 131955086458956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556881) (lf 8486466149786613104704) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 675621315348185108) (lf 958549) (lf 958549))) (node (node (lf 14026940557) (lf 1080969472745799744) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 8633941012189639344172) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 8634058127770183745620) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309861) (lf 909809595483504662) (lf 3309861) (lf 3309861))) (node (node (lf 87970997764232) (lf 128653330300956) (lf 87970997764232) (lf 87970997764232)) (node (lf 15235326147) (lf 1080962874132201524) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 7674638259462424887334) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 8486421108292781178934) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207784521898) (lf 5903633720499123699724) (lf 129207784521898) (lf 129207784521898)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 1116978477548142603) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 112162400469046) (lf 12148121765) (lf 12148121765)) (node (lf 12249124497688531337228) (lf 8855446061760190873654) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856929839) (lf 7231844329804901122060) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293082253) (lf 981883680853491723) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1080976068271767624) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 7305703368091958116372) (lf 1941725) (lf 1941725))) (node (node (lf 14161240211) (lf 1080976068271767563) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058732671028) (lf 8634085127377715462188) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14832853195) (lf 9150639022727563657306) (lf 14832853195) (lf 14832853195)) (node (lf 3506485) (lf 7674728324857902694426) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 8855247889082935050268) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 8634040095779488186420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757943185604) (lf 8560009900915381501960) (lf 129757943185604) (lf 129757943185604)) (node (lf 3473761) (lf 891806192090267690) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630585349) (lf 1105992) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 126456320278586) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 9150539925943575281722) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 7453250294686092181516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 132503030849709) (lf 7896017206044386557996) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 1035951066443415624) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 6125039690877872898070) (lf 3244301) (lf 3244301))) (node (node (lf 12147925125) (lf 1053959967663112203) (lf 12147925125) (lf 12147925125)) (node (lf 4094124061) (lf 8855256909476329340980) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 765696606900404250) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 7969786161343779700768) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 7822284264148849655836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259987013) (lf 7527109351664846848054) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 7305703361494888349704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309935) (lf 936845486898937904) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7231862348606289805445) (lf 16107233392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 14362001480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 7822338327135587500096) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7969885229540465754124) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 1116994970222805003) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 7084387488397454164012) (lf 12282405043) (lf 12282405043)) (node (lf 14564384919) (lf 8634085144969901506636) (lf 14564384919) (lf 14564384919)) (node (lf 3375389) (lf 7969786155846221561878) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145171) (lf 94568469331996) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362477601) (lf 8265006135112823734324) (lf 4362477601) (lf 4362477601)) (node (lf 193520556769312) (lf 936859781019861066) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375437) (lf 7674593222366639472676) (lf 3375437) (lf 3375437))) (node (node (lf 15100813469) (lf 9150620974244193681436) (lf 15100813469) (lf 15100813469)) (node (lf 57729796874249) (lf 918834384642572342) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355549880550) (lf 5903624713299868942348) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424633) (lf 8560226107782356140102) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 981879282806915083) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 123159530176596) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322190992) (lf 8265123235300205346880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 7231817312605183361044) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 116557561364552) (lf 11879587985) (lf 11879587985)) (node (lf 12148162708) (lf 963864884029227052) (lf 12148162708) (lf 12148162708)) (node (lf 66526426865737) (lf 8855446078252865290324) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 8560262110191096102934) (lf 3260711) (lf 3260711))) (node (node (lf 118757994446984) (lf 6715389547731715719196) (lf 118757994446984) (lf 118757994446984)) (node (lf 14161633475) (lf 8043699249423435006004) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 7674512142180183867400) (lf 1859779) (lf 1859779)) (node (lf 3490133) (lf 7453376409769309945894) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (node (lf 129206509461699) (lf 7896161326730020814902) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742765) (lf 7305586270103599759372) (lf 7315742765) (lf 7315742765)) (lf 10470088732))))) (node (node (node (node (node (lf 548869) (lf 810733704162213916) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 116560312827956) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 8265105215404137693238) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941739) (lf 6125012663782550487052) (lf 1941739) (lf 1941739))) (node (node (lf 1155211) (lf 1053936880133685292) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 119861129461846) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 8634085138372831739968) (lf 1728595) (lf 1728595)) (node (lf 8121032793) (lf 6051252713483388846100) (lf 8121032793) (lf 8121032793))) (node (node (lf 1543675923) (lf 123154631229512) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8043699245025388494892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272279) (lf 9150666041026793046100) (lf 15101272279) (lf 15101272279)) (node (lf 3244331) (lf 7231844337501482516506) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 8633850931400998748188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953832472922519257092) (lf 9150503893848021368884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15772442819) (lf 7305586267904576503816) (lf 15772442819) (lf 15772442819)) (node (lf 3490135) (lf 8560262118987189125158) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 12080021515) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 126456051843126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 864793387868880954) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 6125057699778824273932) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552835717) (lf 1116991671687872519) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450159) (lf 131956831289446) (lf 1450159) (lf 1450159)) (node (lf 12544308436063486623812) (lf 1053958868151468104) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 963886877818667092) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104750433446281258) (lf 9150666019036560490540) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14698504347) (lf 9150666053121420951658) (lf 14698504347) (lf 14698504347)) (node (lf 3227961) (lf 7969903251635556663322) (lf 3227961) (lf 3227961))) (node (node (lf 10478020865789331144716) (lf 7527091322972686172188) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 118211393151171) (lf 8634058110177997701172) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 936842188364054570) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630814725) (lf 14228217940) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 112163071557696) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 8855491099955487916090) (lf 5436465223) (lf 5436465223)) (node (lf 132506789224625) (lf 7231916387398939181068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187975) (lf 1116992772475125814) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 9150395803058917769260) (lf 132504104607889) (lf 132504104607889)) (node (lf 990909030104334484) (lf 1117019159478976584) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244303) (lf 7969714098252183502870) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 1053962168901124186) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 7822257255745224917044) (lf 4094074909) (lf 4094074909)) (node (lf 15101255887) (lf 936836691678330912) (lf 15101255887) (lf 15101255887)) (node (lf 3227975) (lf 8560172043696106668064) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 8855301932278463594524) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 8855274924974350483510) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 7969876220142187741192) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 8560181070686570725444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 810742500255236140) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 16107044936) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 8855355995265201438784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 8560226075896518934540) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 954868683447631936) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 864785691287486508) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 9150639015030982262860) (lf 14430036119) (lf 14430036119)) (node (lf 3178785) (lf 7969876227838769135638) (lf 3178785) (lf 3178785))) (node (node (lf 10805764233) (lf 10469572636) (lf 10805764233) (lf 10805764233)) (node (lf 4765294659) (lf 918833285130944564) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 5460866824533992112136) (lf 15101304993) (lf 15101304993)) (node (lf 3539277) (lf 7969786163542802956324) (lf 3539277) (lf 3539277))) (node (node (lf 15100813457) (lf 102266124582956) (lf 15100813457) (lf 15100813457)) (node (lf 50033081294923) (lf 1053942375476953142) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288176133265261412394) (lf 7231790286609372577804) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3219847) (lf 8560226109981379395658) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 918820095219302428) (lf 286739) (lf 286739)) (node (lf 1315075282931302404) (lf 126455917625396) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388921925) (lf 9150548930943806783542) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 7453178237092054122508) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 98960878764043) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 131955757547606) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586627) (lf 8855491103254022799424) (lf 6107586627) (lf 6107586627)) (node (lf 16712007896) (lf 7305631310497920057364) (lf 16712007896) (lf 16712007896))) (node (node (lf 10403094675) (lf 954875280517398604) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 9150503889449974857772) (lf 12282290327) (lf 12282290327)) (node (lf 16711950553) (lf 9150593984532266614870) (lf 16711950553) (lf 16711950553)) (node (lf 3457325) (lf 738675008666370074) (lf 3457325) (lf 3457325))) (node (node (lf 837755303000948874) (lf 6862999529118679597084) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14295867589) (lf 8486457135990288580660) (lf 14295867589) (lf 14295867589)) (node (lf 15906660549) (lf 6272586614173472079880) (lf 15906660549) (lf 15906660549)) (node (lf 3473755) (lf 7969786166841337839658) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 12214951990) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 105565599039546) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301325) (lf 9150449853951027707962) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 7969732107153134878732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046280383705464964) (lf 100064618414134) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 1008923970718318664) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 891794097462362132) (lf 3211529) (lf 3211529))) (node (node (lf 14295408787) (lf 1053958870366240852) (lf 14295408787) (lf 14295408787)) (node (lf 12550824107) (lf 7527091336166825705524) (lf 12550824107) (lf 12550824107)) (node (lf 14832853205) (lf 765688910319009804) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 7674584212968361459744) (lf 3391803) (lf 3391803))) (node (node (lf 121506572230805) (lf 7084387479601361141788) (lf 121506572230805) (lf 121506572230805)) (node (lf 963883583311200390) (lf 8855446060660679245876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273252903) (lf 7305658325498614562824) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 7674728336952530599984) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 123158187999296) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 963875879145504832) (lf 7449731143) (lf 7449731143)) (node (lf 132506722107568) (lf 8560081960708442816524) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1695883) (lf 102263910105146) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 7527091331768779194412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104419557713788998) (lf 8634031101774372962380) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3227925) (lf 738672809643114518) (lf 3227925) (lf 3227925))) (node (node (lf 10256777031044682629126) (lf 1053965465221333003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581243) (lf 8855274923874838855732) (lf 1581243) (lf 1581243)) (node (lf 1794263) (lf 891809491497566256) (lf 1794263) (lf 1794263)) (node (lf 3408201) (lf 8560181050895361425440) (lf 3408201) (lf 3408201))) (node (node (lf 53330676293661) (lf 1053928081825792028) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 7822284278442500816950) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 8560181037701221892104) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424627) (lf 936856482015215684) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 864785690750451723) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 8486457142587358347328) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 6493929535256949604372) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 1053947874981527616) (lf 9731940489) (lf 9731940489)) (node (lf 6863008549520194945170) (lf 8043645201829859950636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106603593) (lf 8634040113371674230868) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178789) (lf 7969885235038023893014) (lf 3178789) (lf 3178789))) (node (node (lf 14563942549) (lf 119857237147676) (lf 14563942549) (lf 14563942549)) (node (lf 13356277955) (lf 1008905279020531764) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 6124949611188743929864) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260753) (lf 7969885242734605287460) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 116559775957036) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 7896125297933001785398) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129758144512170) (lf 7969660049559096819724) (lf 129758144512170) (lf 129758144512170)) (node (lf 3441021) (lf 972891876104011856) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 1053928081825431563) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 102266795671606) (lf 11611185315) (lf 11611185315)) (node (lf 12249124497688531386436) (lf 8855419040162426601526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 6125039685380314759180) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 954862086377865268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 981896874993221704) (lf 14295916739) (lf 14295916739)) (node (lf 1007677) (lf 7305676346494193844244) (lf 1007677) (lf 1007677))) (node (node (lf 12013723795) (lf 1008918476045942860) (lf 12013723795) (lf 12013723795)) (node (lf 8120705079) (lf 8486484153190006341676) (lf 8120705079) (lf 8120705079)) (node (lf 1558312547387064346) (lf 8855446081551400173658) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3244337) (lf 7674611231267590848538) (lf 3244337) (lf 3244337))) (node (node (lf 981886983751221386) (lf 7822230220953321111580) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 954875284410613892) (lf 8043744285419708792884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906709669) (lf 7231844327605877866504) (lf 15906709669) (lf 15906709669)) (node (lf 3375457) (lf 7674737340853250474026) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 12886007872) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 117660227125306) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 7822338323837052616762) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 7674593209172499939340) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385041) (lf 963870384875814966) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 810742495758942252) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 1053962166686400584) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 936830093736149012) (lf 3326217) (lf 3326217))) (node (node (lf 10537312389) (lf 981902372551442443) (lf 10537312389) (lf 10537312389)) (node (lf 4362575931) (lf 8264961099116549947444) (lf 4362575931) (lf 4362575931)) (node (lf 15101305037) (lf 972854493581082636) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 7231916398394055458848) (lf 3522875) (lf 3522875))) (node (node (lf 121506572181645) (lf 9150422815860589019164) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 9150639001836842729524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643271) (lf 747672312316477448) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162479) (lf 891809490625151024) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 136352327729216) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1053947873035092032) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 7969876222341210996748) (lf 958547) (lf 958547))) (node (node (lf 927837190414745734) (lf 981886979388424203) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 8634058123372137234508) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293463) (lf 7231916392896497319958) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 1080992562758418538) (lf 12282159251) (lf 12282159251)) (node (lf 1499311) (lf 7822284277342989189172) (lf 1499311) (lf 1499311)) (node (lf 1843297) (lf 972874284790382640) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 8560262115688654241824) (lf 3244363) (lf 3244363))) (node (node (lf 10625756967207516209168) (lf 9150548916650155622428) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729259970569) (lf 8486367065097252634678) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 8560262102494514708488) (lf 16175145191) (lf 16175145191)) (node (lf 3252619) (lf 8560199086184591867974) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989884648439812) (lf 918828891312324652) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238057828838834188) (lf 136353133035596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178579089) (lf 8634040102376557953088) (lf 132505178579089) (lf 132505178579089)) (node (lf 958517) (lf 6051225691885624573972) (lf 958517) (lf 958517))) (node (node (lf 10805715081) (lf 112155286896647) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025196665124454420) (lf 8855301941074556616748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882121) (lf 8855419056655101018196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 7969930271034297679894) (lf 3162407) (lf 3162407))) (node (node (lf 972865490509791368) (lf 131951865233436) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13624729795) (lf 1116991671688036404) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 7674476113383164837896) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 7305793449980110340134) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 128654404042796) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 8633995060882726027318) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 116560447045686) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 9150593966940080570422) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995246) (lf 7305631306099873546252) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479126669) (lf 981883684142137396) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 128657893703776) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1117004865827602504) (lf 14430134419) (lf 14430134419)) (node (lf 1933532) (lf 7674638249566820237332) (lf 1933532) (lf 1933532))) (node (node (lf 7748434236364146507923) (lf 1080976070084001868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171531867521078) (lf 8855446056262632734764) (lf 171531867521078) (lf 171531867521078)) (node (lf 14832853147) (lf 8634112177562782056544) (lf 14832853147) (lf 14832853147)) (node (lf 3522869) (lf 7453376403172240179226) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 9150395794262824747036) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 8855401024664405458996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757943185572) (lf 6272631650169745866760) (lf 129757943185572) (lf 129757943185572)) (node (lf 3490145) (lf 7674755355251759988778) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 1138760) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 9150548933142830039098) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 7674611223571009454092) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 647199) (lf 1008906381418037302) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 8043591158634331406380) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330671253) (lf 1053965465221333064) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 6493974572352735019030) (lf 3260685) (lf 3260685))) (node (node (lf 14295408773) (lf 1117010364392734806) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 9150404814656219037748) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 765696607303057434) (lf 14832738461) (lf 14832738461)) (node (lf 3178821) (lf 792721502729797664) (lf 3178821) (lf 3178821))) (node (node (lf 990878240020267148) (lf 7896071240443822080028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 7896044233139708969014) (lf 40136939708425) (lf 40136939708425)) (node (lf 127558852821190) (lf 7674638242969750470664) (lf 127558852821190) (lf 127558852821190)) (node (lf 3342703) (lf 8560262124484747264048) (lf 3342703) (lf 3342703)))) (node (node (node (lf 73735) (lf 16107044875) (lf 73735) (lf 73735)) (node (lf 8633913991695816810634) (lf 14630469704) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750395977) (lf 7896125303430559924288) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 891789699415851020) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1116994971498381370) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 837764093523214380) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 8855446073854818779212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 792716005171658774) (lf 3391773) (lf 3391773))) (node (node (lf 963870385950048390) (lf 98966515908636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187618913386528) (lf 8486367063997741006900) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 193520556703776) (lf 972891876573773904) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391821) (lf 747687705479266340) (lf 3391821) (lf 3391821))) (node (node (lf 106113677893777) (lf 9150638988642703196188) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745161) (lf 954863182198407222) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 936857581526843462) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 981879286095626284) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 126458065109076) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 8486484164185122619456) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798679) (lf 7305604288900155785236) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 117656804573256) (lf 14027071633) (lf 14027071633)) (node (lf 99517749035156) (lf 1053936877918814252) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769417) (lf 9150593983432754987092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 972859990266806294) (lf 3309863) (lf 3309863))) (node (node (lf 118757994430600) (lf 6862963500321660567580) (lf 118757994430600) (lf 118757994430600)) (node (lf 15235375299) (lf 8265060178308352278580) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 5682272789415183171592) (lf 1859747) (lf 1859747)) (node (lf 3539285) (lf 7674737338654227218470) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 8043735279319965663286) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194637) (lf 7453160222693544607756) (lf 7584194637) (lf 7584194637)) (lf 10469212171))))))
set_option maxRecDepth 524288 in
private def p33584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c01951778c121a7a387c7c70e1d45d62bd85f2a2e7185c1465171809203bc82150518ada41421dbc06d076d443e07286fea1ef0c1437f475b8e721d6a36dc7e50db5437686e824521ed43ae1828a188d8b03a4042910f0ab243ac362516f820e05328b6c0890e85411602690448d93055c08f40c38d92030a887c445221d45ae012801d00f545a6080845301ad1d0e08086d388aa035a351c6a3012d1b1e02f80c300be1b1c3eb86d30e8605328b3c63308d145961f48a5e8e870c0c11a473f8e7e1d0a8b1d0ed0d5944e689c81d4a207440c0615161853a43728afc10122b545763a287558fce1d528adc08b0546035a203c08d080d456616280d6a20b030c882814e8e8f030c36286c70fca1f5c356874700e6001c1ce440b811a102a8abc06b054a035a8aac0cb05a11cfe3f2873f070d454e01b8096a29f111402f836b229d454602f914f878a0e7a8a6c76908d11b3636680c2a2971b1406151498e26451e1ae82b8a1c3438411347cd8fda1f3433451458c8e0b42889c05f007601c2874c6b10e2d1bfe02f91130f2a1bfc112800f000a43a2889c05f0d6a1b5c8895103a20608aa8a1c64705991c263ca8708a1df022c87747418fae1d023a6c7390e991a8e35180c2a28307e41115129a252074289fc1f7044544f635886bca277123428b50d180d64342124c08304911cbe3f6872ea273442437551378bb21a2a892c08701e60a14892513583d215ca899c2a5046944c634d87db0fda1faa355c6ab0ef9434615290d0a25f12142ae478b8fda1e2a3eec7df0fb91b2e36580c28eef1fb43bb512d82720bf2895c36321ab03c486a47e98fd21a6a381c7e50e051bee3eb86faa2531bac358c7d70d61443e07680c28e5b1fdc39647058e0a443c15a46bb8fce1aea893d0d905694096334869b204a1f2a3f7c7ef0d35449602980aaa237020c03181f52236092c37c91238fce1c12881d1030df51bde0f183628d4f018c88d46a38d8a1f9435c40758dee1bfc35186a70d5a1d2c03a50fb8d8e030a03ad0fb00e94486061839f0d8e447e3eb8746a23b1bfc3ca874aa23707d411351198216440288bcaab048a290288ac04d2071444e0388003029944460269042a1ff43fc061510f8fce1c52886c08d08a2035a885d1050185440688080c2a2131f5c369510781d20d7486d51058da6440e3eb86c6a2031b24831814ca1ff1b2c87ec2b70e331a9c38c50fb800e0e7a86ac08703664352368c7e50da1435e03880c321ae1ab287cc3830b4543de83482b2a1cb439437b50f5838e0532879c35d056543c63f286f6a1df07e413150ed8fca1d0a875c6a30dce074a0c9c08903251b5636a87bb0df943a60a6807121cf1b44872c7e50d59437e04590dea0af023482b50e38d4e1bfa3d8c7ed0f61438637f80c30d4e1b2a86fc2ab04bd065e0448196a1bb07d41124197822a065a86dc2b321b3030c38990d78fca1b1286ac0510155434e03582ad21a307dc11a50cf80d60ab40fb82368f8b18ec354c6a90f89433600f80310445432e0279038a19303e416650c78112065a862c4ff08ca173c83d50c38a761302860c5030d1942fe10082030ce1027e29f809e8d571aac3f150bd82b60c4285dc6790b9a1a2285cc183034542de2fb869ea16b07640e0508ba1161cb2859c139215d42c633f839b099d42be16e82fca1431a6c2af90a10fd542b60fe8032a157142434650a98272429e16f82fca14b156c851c77721431fb43cc509f83b204ec0dd509d8926141484dc53d0276130a84cc2df212f050417e50958a621a7a3e7c7cf0cd1424e23b864c8dc31b843bcc7df0ef1424608d8670a11f1e443d08734a11b1dd43c4c7f70f11422e3fb87d8a11303f4164508783c615ca842c4cf0eea1e063fb87808e371f7c38d5083858e0afc06b409f83be027c0de50818556096a83fc2a904b941f629d8613071e10da83dc6890ab612163ee87df0f3511ee23d80cb090941e633a84ef0912129a83bc01b005e0e5a83ac1fb03f20cd2839c33520e3022c0fc82ab04b941061bb9040a0df023422b8377081541b68368dd307863732836d0651baa0f1c6e5506b856a41a637b87e50e25419e22d84e70aa941961ec83c11b9d418e3dd86d4a0c30ec482fc5b70ce1417616f82faa0b7033c069803283fb07ec0fe8670a0b301b422b83aea0af1164205505582261292829c5370879414622a8554a09f14dc220504d818e07b2825c6170d3d41262b6904788aa120a822c06701f201ea821c06700f508560968215006541060468457080540de0468371206d40fe229903d80da0dbc1d8503b88a6120a81cc06701f601ea81bc41f08a2100a81ac453075d40ce24e849f0cde0bec818c221043200ca817c617205b14fc34f502b8d260fa42fd90298a2a409e34d8789204b1fdc3f4502383fe096a810c6930bf60fa42f3501f8d361c3c3e387f0a03b185c80dc5370d3d406634983e90a35405e08e819099fb405c67e84f11a19405e27a84fb19e1405624b84990065404680890138bfa2aaa808c9f9201f0874509500d8c02402e158863ea0131a5416d8337064d401e349848d0a293fd6279845f1fe940162ff8416a0073ffc18b9001944a13d45104fff949613d45274ffd862e28aa7fdcc7b191613cc62d4ff98562180413946898ce61a227fbc46108ca33827fac39b07c1) (ReplayFast.packedGroup 6 0x15fc01952538ef212a2928c21d20b9493e298917aa3e715fc8f9524d8f5e1fa2925c52d0d3d492629b9246a2b30af48ac41e183c2035a923c60d0d3d49161588274a487049c0d3524185860d8a91fc5db0d1548f612a85eea4771fa416c872d065944c68988688a4731d8c3c752378586193291ac2d9065948ce0fc825ca463021403f8463083148be305869ea45b122c28d522b80c61d2c88f90e321f6002c1135229810a11343d05227810e03c406b52258036088a04fc53f013e035c04381bc8f9714c429547a78f4e1f2a911c1d1235a024a910c0550159487e203840b06e2413a3a2c6bb0e89487607380db01ca392a90dc36b0796481a90cc45b09c247ec29281e10aa9485e07f86d2a42b00fc03080dd24221f94909c6d10d7148460d08092a41f00f407283d700e548362c085ec812f037c2098043012d482e29c81c0a41300f41df9207873e48168b18072a407480c7da83d51f59480e1df83c91f61480602480aca3ff04540c751fd8c2e10fa8fdc525202d47e604991ad03a547de07c91f5809e410a8f9c57d006547c60af84dd02fd06a608781a9031d47be0708043082a025a2eac3d90d0e17528bac60722e91c1613381f30e0947b616680d508fd47ae2c58670a2f316248bc51e98c2a0a428f3c53d0d3d0dee1bd83790ce14796215869ea3c710bc0da80aca3c3446c1cb51df88a60ec28eec4930981476e2458514a1cb07c488990e50449476616e82faa3af14fc8bd5145820245128eac1b50d3d474e30485f2a3a3182481651cf860a45828e6c0192085472e2bd859ca39318142f846f38e521bca8e3c06901ad4716322869ea387036c01b8070a383035423e51bf8a761a7a8dec6f1041d46ee3088290a3730a1c8ba51b7854e1d0a8dac60f205946ce39c8700a36304340af51af807201c28d6c6bb0dd146ae8c48326a33b116c8ce51a986de0eba8d3c30b0ce1467e14c85ad0c621882367c45b233d04a604981290d9e1af28d2c30521ea1b5636a822aa34718142f951a18c66188a8cfc4e7076946761b7918ea337116c1d75169a2d245828ccc30521e9465e2c68670a32b0b641935193882a02528c8c53b0985463e27383aea31b15640e9518b88a611f28c4c72d0fd1461e1b784db075d46161b78396a3070f6c03c506b853216b4318906b044d45363d0914c8cd31cdc334518186de0eda358c6b100e545fe29c869ea2fb0d9c1cf516f8e761a6a8b4c6fd0e520c6a382c2970e0a092a8a9c6090c1e2aaa8a8c3050db7458436a90f48d7f1b4487a41878216070c35e86b90d7e442436d86ed029a061c0e8830322970c8c1ad8358a23b03d421680aea2370dd41b98670a1cf01c487390f4a2071ac403850e18fd643763cf855aa0db438c35a8070a0cb03fc23e50618eca1faa802c48b070a129a7fdd11d073d1b1e03586c69ff3018c86e46a380fe1a8a3fbc06321c11fd603191028fe701b4830407580ca01d210ac13d04291fc62e3906c8fdb03f40f647e79ffe3fea3f2c1c522dd01ee036807a8fbf01b48b447d7888e45423eac07f22a51f3e14e911a8f8f0f6c832407180be01c203bc05f00ed01ce02f807280f3017c03c45e78d22179a2f4c6910bd1179634885e48bc71a442f145198d26146228ac6930a29061e0408186844b018c112409780fe025a125c08304950e8603283a0873f01941cf409380fe024a1f6c08507d90e76032839c874b01941d243a380ca0e8a114c063045108b6031822c844f018c113422b80c608aa0aac06102a9053e030814e82a301840a8415380c2054a0a6c06102990fae04283ea87df02141f7409580fe02523dfc46320090bde33b82f6895b19d425644ab8cea12aa254c67509510936041824c87e302141f843278d2a0c9a28dc6930a35145e3498516865b1a54196432b8d2a0caa194c6950651129e33a84a68f7b0d047fc47bb8fbe1f3a3c2c7df0f091c863ef87208f6f1fb43ea475f8fda1d7a386c7ed0e191b7e3f686de8f531f5c3d447278fae1c9a367c7d70d9d1e863f2914a8d431f9435047538fca1eda39ec7e50ea51cee39e873a8e6f1cf439b471f8e7a1c7a372c73d0dc91e7e3d0879e8f231e843c847878f421e1a3bec7a10ef91d963d087648dc71e8437147b58f8e1ed23d3c7c70f4d1d8e3e387628ea31f1c3a846a58fee1a923d7c7f70f5d1e963fb87a48e731ce43df47ad8e721eb23b9c7390ee51e563ca87bc8f571e543d5472b8f2a1caa37ac7950de91ca63dd87288ddb1eec37646f18fce1bc234dc7f50d351fae3f9869a8fab1fac34d47d38fe21a6a334c7d50cd11f463e986688f971f4433446a58f9619a200ac6a500291a863508014a253038c02f9128a2c3018c8b050f58216018487a509f8a7a427a899c06b226544ee349913aa0ff022c83f50818116420281ac06d206940ee07d903aa09303fc8244403811a100a059c087016502be04380ae846b01ac11a4405811a1012204c08d081108f6035823c847301ac11c423780d608da11dc06b0475098e045826284b7022c12d425d8116097212fc08b04bd408e045902284c3022c13043b180da0ec20afc06902bd02b604380ac8157021c05540b1810e02c280bc089202d06460448190831f02240c74195811206521d9c06d07650ed603683b4875f01b41d7505986ee41628bdc6130d3d44a68948070a2f3)) (q (ReplayFast.packedGroup 6 0x39ee046808b22ea216a70cc66d05f5384e0cd855c9187183c4614887811a022c2fd9175110d364e043808b05861f12452c08701122292280c5350a02498269ec6250f2a1b2a4a9ce87033a377a4a3c69b0dca069a462c245100d230e046808708e610f2458c2450657022c19588b1033a067c74548b18656021c0458de303363862452c53903c606f2446c08d011617f478c487f87d21452427c48b0951211e04680890a5e211a3bfc71f0efd211e24a852a80430084013815f2156219240cc24522ea2562403c695011602241968d3d23111f16308828e8e671ed43994721819a031416644918f8a1f4a195c087011602247048f05034239ea092c44b24350086010812510010c968ba8818839b1a5419d91aa824b228c092869d0ce600844198695004e057c19e854f0e4205840b1816506c6073474282c31162201c0c18325118621a444f832a864b060c19e82db06521cc43bc83250922050442348078d2a22f44a3887f05b646aa0e6c54f0a92213c19e86730d2a060c45281cd028214ec793869b0e6e0ca416d82d9111907360c1835b010e009c00c808902920bc446288bf26063c346c98e13039a00dc40348c583060cf416d83290e621de44298491108d22960c1833d118a254c16d83150652229439881410ef212444984fa18fa61aa431e4f27811a022c2fc85ff1e3345d448d48b18a92214a390c02702be20cc45887210a9e0cf433986950d361cdc1948183109d0cae122832a9163049434e88b1010e022c1478e851e3122c6092869d114622c474282c31e33208c2fe885a9d0b023404585f09163049434e808d010e022c458828f22ea22ce45989570c02221a459c5f90bfa2222458c1250d3a0334062808701160b34148821d091d228e0668358824b009c09288a189ba057a390c2d505b60b6417e888c891f20bc192c31510510496013815f064a213c0668359004e057c2a48124860f17fc3f5412586b6009c0af830724c2008441980870112123c0b3880103061c8445a93031d0a384c6c98127024a036c403c31b00e21fe639586b48e43200416d8183067a009c0af926106521cd43c888470d43122c28b448f804e057c1839261004220cc35088092606060c0438089091e3a12350c17f0d420c544038301208a0d8a350c2db0ce61a5419e8183116512460438089091613ec254848f9e1a06847094307804e057c1928673004220cc34a814b010e01f40458029011205840b18549109e228c249814105de19c42ba88b11e4e0b6c33e83150ff2201c450833d03060ca47868d931c263c6439881cd006e01c439087bb0d5a0c1c247849103ea1a82793c6730d2a2024446833d03060b64459c3290e6e42dc34d48b1916622fc27f88b091670c5445084ff1121228e09086730d2a1a7c2fb88b326060b6c79388a310293c9e339869509f6228c40848b38bee19cc34a88b3101222d419e92f491670b6c40085f70ce61a54451c33d03064624194489f811a022c2fe889e912f120c21e4325811a022404fc49b0a55008698292ff0ce6009c97d815f213a20cc06780cd00420234043808b01120d640ed809f260206e40de8121027214cc44b88b5117e22cc45e848b09f612a43be8325113f45d446148978ce61a54046808b05b619f418a88971126228444f848b09f612a43ba877d0d4a0c942ba85f311450c9634a808d011602242fd83e91f423c9c19287eaa60b021c044869d037a05840df5303916a13ec45f5301810e022429c81dd03794bfe97d868d10c94bf635584a8a5f7021c044816502d206e297cc1a10336384297bc0cf018a120a97ac48b24a7494c3f752f3a4f2129a978c2a903fe08da977c2a525c54bb602a80ae8cb7196c33184cea5d7056c24984c109d24ba622d903ca35717f412291aaa5cf08141038670a5cb020c14b86caa5c707dc11b43f188960dac1d2915d07e112060808480a5c311341b585b307494b7e2d983a2a5bb042c88252db83e2083296cc333031d4b5e07e80d6a5ab191c229847ea5a70a8c13d92d183f2096a967c411081e379a966c6a90fc14816902839ca59717d43048402a59303fc0788deca58f0f141d152c5854e0d62049d13d01254b0e3cf87eaa583022c15580d6a57f41bc82092bd8c1217ba95dc533037d4ae6083810b1bb510c621880af0c221202882c06122094ade02d8032a56b160c33852b38b46184c30a80b2a563113c2d5839ea55f035406592ada2d608da955c63305714aa608a815ea54f136c952c45b07694a2e22b928aa21707148858152a5470ccc950c2ab06b14a7e1999080a53b0a24169c0f3015d0b2e16980c905954a6e0f48535250d4a6629c9288936726cc1a18c28a52f122427684a8a52b14d434f5293821e063a36fc6df0f314a4610e82fa86571a6c39b832aa51f1254260528d8a66491a945c37707614a2630a869ea50f15cc8db8362a50b183432852838fa61aa431f528181ea02ba93fc055084e49f61b88396a4f719b42d152798efa1faa93bc52f092a130a93ac2df066949ce24a84c6a48b01fc0419244a4e3087417f526f85be0bfa936c21d060149ae1c784c68bcf17f43f487af0bcd49a624984c4a4cf407c13b52658fa61ed42f452638cd6167c2ce805b06e60e5a930c4930985497e16e82fea4bb0e3c2d1525b84aa0cd292cc57b0bd9495e3cc855aa4ab) (q (ReplayFast.packedGroup 6 0x66c706531f892649ae29d926aa16f175c85b531d87f617b296ec617015211026bdc1c725b935e60a481749adb35b46bd8d67033a35e26b6d31d1ada067c6c6531d8342066c6b550a3a14612b2903c013000a481a98dc121039205d242ec85d0d154c66306859c9e0b1224858485d90ba3c1298bc60f237d217642885db107a119442e53158912129a904c36724114c3e0368069092613a2782cf050d194c3606980c70906183c23e530b8a66062c0dd52f58a661a7a93ec6750399486e30a821d237349ec17d518980d601a48bdc2dd06213c16275850d0a121a2c2ec8f04a16f01b40358f5b8af2170a782c83d10a2212442188551d9712243cbd0b10ab61e043cb4e85803a08d271dc2990fed38d603a82269c2714cc0e04e0f86ce0eec1ce4dfb83e2353615082269a771ac43b647418e821d5a697d05b076125462c085f4929b0dc420149438a4a431a49cc54f218d24be85f823482ab071c085815492370dfc33849178a4e410248ac11909ca057a488c39500ae168a487c28f0526085c1314907837a482c08790c692031cd43c88516918f1ed43c748c580d2019c0f48176917f01ac11b802901ad22f633c86889173180c20b48b5892619c2444c3491111227e34e8893837a06ec02880ae9123167c2ce805b24f922362bd824f0bdd22263018091110f1f4c3b1841c91070b8c09a82fe90f741843df48798c3215dc2f148778a1649da40dc0550165123e00a881b091e0234043808b0bee17e414782912372216a247c48f0d1620bc42c868110660b6c00a8695011a021c013808b005245d430a881510b60a4417788290aee163433886770672121c812481b9b262182247c865002a20542474819802a2056043808b0c2a0874148480f8a1a1a32402c7b70cc212a23fdc66f05f51f363488e8511b5005600a883286571dd4022c78109a100560229309008a229400a8f051116207c3e6832b1116230c4ad86010676229440f82db03063c3446289588f9b0234045892101222064043808b011238240c1832b8a8a252a192c53b22f501f63408577204901167828865002a008406780c5010e00ac00c807d064a4624022868d0a9e1a2c275832b08fa0e5c3fd892b120e250c48b848b070a129c3e687750f1214542088123060a3de23fdc021002a01f4192918900560064345832b072e033c062847d0ff60cec43c8873102a21da3fdc0450042005403e8325231200ac00c868d0d160cac1cb80cf018a11f4275854f0d2a203c402881510ee22343fd8914900b21cc48288050ff7122c3fd481588be0e147bc83051dc9203e43c88fd121e201422f855b0f321edc69d83051a99202676583051eb50116022832523121a5443d893b124e0cec40288070cea021c04487fb2626122c0e489390a6606f2403c4eb0d1920162fb902d23551fee33a808701124c4c3f581c90efa06e409084a8864b0c9442390c126190c9634a87fb100a205419d868d0d1613ac4088675100a0c94870880d08ca176c40d47fb808a00543fd90ab26191fee03e8021010e00ac00c854f10f6249c34589010aea24440488385072e1f322bac5310ae91f366fd83051c691cae23086388247048c700840f1bf5048e20884131dc9011602284cb019e048c2aa432b8a7e15d2091c087011214cc85b4045808a132c986407d819a00a411a4045802a1a540468089108e1a2c34684eb00fa14ac243866f0aea0114441880510f221dc091833d0cea221c121c46321c10116345868d0aea033c062808d010e022c23e8045102224ac48788fd0122117c1958e3e808b15d48d5833b0d2a01141214575819e031404680870c26176c44b42438cea13ac34182db0d2a023404589070bb2253485887830f9a15dc97a407d908e021c0158019011614c41cb807d120e220c40a892b122e0e140488f0d1c7609144a841238bb6222203ec5310d1a13ac42380150d2a01f4402887910ee0cf433a8489110e1fac3be84a7070a21ca03ec5310d3a1a3427588470d060b6c34a808d010e022c19d91ab00fa048c335866f0be60114408892f012209146978e8a808b19d493c804480fb14c48d5833b0d3a211c34a808d0116243c33a84890fd640943be8575252e17cc03e4123811a14c48d5833b0d1a211c34a80870116048c4088091048634bc195c2452435090e27587eb0f3e156c22f88fc824714c48d5868d09d6009c0148675091240943f585750efa19c494b84a705de048429891ab0fd61e7c3e9870f0602082c989855b039210541b182af04f101f634a833b0cea14c48d587eb0f3e203c48d82451c26201a022c48909da4a5c253812105fa0114093880f070a2032022c893070a224200acf0506b6231c434930b117e4c3c45e8847116a153c45c8695113e0cec33a87eb0efa1fec046808700fa022427684892626072425384a9008a04840dc8809024e048c0d0819b0656383c18e824306d21cac00a5313a5861572988d279252d4c3e8558513261b033c2aa530b9e0a231c984c50f0d194c1e24593058fd21e2428b48c38a6e230a981c1e902f14c060f48362a5ff0b6c1944e858c0a3a1297ad17512a11f463e8877d094d0c96046808b0bfa0c9290dd175125d46ae301888ca313021c044853d216f076c0de4f198a7645da786c08d011645d2782c823105e023404591750ce6216c745c2db0399) (ReplayFast.packedGroup 6 0x10663f491f90f1210629d6c4250d3d4eae131803108154ea62e488bca74f173c34453a5822a06429d1c31918dd4e8618a8bdaa73f082c87c539d862630929cdc0ff09054e3618b8b36a7030c5c59e53518bb24d429bac46525851ec63d887c30c714d762bb91f8a6930404168463594aa0c4c515462d8c6a18b475b4ca189ea13fc65053478dbe13bc5cc47f1893e19c23e3c7f10f8d4cc6245922d211a129a975c313181d4b7e076914ca5bb0c6455652db89f612b296bd38d02f948d619c9234a2df45bc1af47bb873616d23d9c7bb0f6617a296ac1f90b45461e2fc9186a55713bc665526589f213b46584d3f863234fa92cc313184531de18c8c76a49b0e4c922c21f0b4548ee6478313184148c63398675172948466908319190d442e030910aa3f31a4493251e3839e4b0a8c9c4f909f6332a4a7c94f16820cf44c8518788ca4a0a8a1cca7221f13cc67750f389f213b462746df89f213b45b541a3839e158436f81a2a17307fc1548262a0470324131802d031d3e4e27c84fb09da32d259dc31716753c5e5b18b3d062e2ee278ac3390d2a48ea6a0c339068e0cfc4d74d3f862a2f625a6c6950d222d32696c4fb09da2e824a7c343066e263a4a2c4f909f62dda49ec48900f924b6596831716ed241e29c8906923b03748fc491981da4aaa485c50525d523c607490f291b30a6488748d188ba4e0244fc33d217122361e59330910b4d1c9a4488180764b6a43ec44f25bd21e6070919290df040496a486b854e4b5a40bc1012285200e01f921087d711141f547e5807e4d723eac53f25b91f36305888c8f1f17e443c476781e2478a388c0610fc901ee07c807a81b7036c3ea428386720a0a372c60724b119962dc93748cc71a543e645e78552408a2afcf971f260efc6dc44318b6638d220cc6630a350a0e0408083246906960d2860d10bd09d622d9186834b209c332869d0102021404182750e22181c0d28519128a10643b1879d0dca0d14401886b110a062c2a285e708c6157c0e481bd050602740518f151e2e116421846e588321d8c3ce87670dca09d404080850e22069428c89450f1e205c468879d04ea199420686770bee020403f84630abe1f4c0e4886f10fa34b444f80f51a811e3e13a86650d3a020403f81a70242049c4968495098621dc27585e70ec3118c2ad441984ea02040428711034a14644a286650bee23c20d2c2750cca1a742fb8081010a01fc3c787930ec61b9491884190bce11743b085730392078c40181a5102d21f613a86650bee062c2a2886b2462179a388c6150e2121be305808100fe020c3498695128a23640c58d3f050634b2388c88104ea21bc33285f70c0e221492287110e1e1d9443e88f1a46223462a285e6910309d4440486f867e21bc30588f09103181c478486b8ec621aa3b0c2750cca17dc2858761125921be19f834510dd21f633b894511e21a4c19f87d290d717dc43e886b0c16236243ec6770d2a0ce43e9486b90fa0ce41a2886a90fb19dc2fb87d30d2a181c46c4803868e0d1440b860b10051d86485808500fe11841c284190ec21de483c8507127921d634487dd0ec1179e303894e84eb179c19c833f0bee199413a861510de0d3c43545e78bee199413a8677010a020c2f385e90cc61a442fb86150fa640ac3b1887d2462151444045e78bee1a4433b924c84eb1a4433b808501060d142f3808500fe020c80f82750c661f4c3b184188ccb19dc2fb808500fe020c30386150c1a184c48c891d10ea1a441a2924d0bd2199446888e3a03e09d2468c2b111c607341a788d0a73344dc42b5205854a08ea3a3c747000200349025397860a4e229cad20704514e4e33685c2a72315ec303859ea5974b2c2f7506da0da08aa457c305115d4e3e3378310a27f013489f43a186ce0e829c6d1b102fd4e2e07a80b09c6b481c71a538983e208929c3c057029126ce4d98337067a26f29c2c34706922b1a9c1c53509854e061e2935ea6ff15e42df533794d2172453147f1a66e1fc29a2c0f905a11f1e99b8dd50f8e375a99bd345266d024e01b8092928704744a1520181de48029bec58500650fae1b4840f07d541fe0ff907e8127036c0498070a6f7047429490c6a6f3038c03853778c12161c1fc85eca6eb19ac85f82a5046d35362d98d4ca6e714fc0e053718a76131a9b7c48b094d4b0e9618560a6db149c0c8536b8ade1a7a9b4c2230b454d9e124870925c94d9618192a2a44703749115363894a19c29b0d277072d4d7e9af83d107ae3f729afcfc307ba3f1a21ec53108794d760d080dd01294d6e2ce93598cd6131a9abcd971b360ee46cc535580da01ac2e1535387723622998c3c326614d462bc859ca69f091480446ab8d561a229a6c0e505321e8488286ad000601c29a5c3c707a637029a4d3491f8a0f7c7e3534987aa0f5c7f05347877e0f2c1e48fd0a68b0f241e283cb1fd94d0e0fa87f68d4f0a7435353418de21c5299fcdcf0776372299ec01107494cee308869ea67307140ea4dd19ba2104c6bb4f439e820f147a15337a66e0f6c1ee8fe0a66f3f6c1ef8fdca66b1a943ec53338e92447c83190fb0012053a998c3bd1b894cbe2bc859ea65b19ac274532b8bba15e42d1532981a2031c321861505994c9e29d9260a64b37740e28dd8a64707147815321801a0e92706ce0d1e12067c70f4e0d8342)))) (q (q (ReplayFast.packedGroup 6 0x2f641f4867b09ee118443a84168a0714f42814b7396e6173ca33548188c611945b3509f8a7a04ec84f92ed037d31865be8b7b091a3182a2ed45d09fe13cc5d0545d96ee409e27a8b6a98c32e0c5c3948118c24ff433990268b1f51742c7547b973e2e145d48bb516ea0fa422f8b22a8ef4ee489d544b88b2101a2c7d4710a7a51ec2c74c898d121f8c3cf855b08c62ed43488c888b1f42742c74c89967a3224a3c458f8a7a512c2c79476a8ff2e9c34491310fb6511c3c5947528fe401c1f4948195720d045aa547f957e0d045ad5475957a0d045ac544b8a7a13aca25458f8a7a491c176834f23ae0d54a3a858f176e2eac5bb8bb9170e51fc5d0458f8cde121ca418c190ce62e9c58686890fb6163c0c09480974f1a4c3488ba6a90719f433d8b32a8f319f48985475a71a2ec25d9c5cf0b962ecaa38c2df028a0bf2a33cb6716d6520c5b6544795860d045b0521194020d044f14c89958a0d045b14c61970631845be4c8781e60b32630d13b20322dea60cca130b9e280a5b9cbb50b9e2dca5eccb6f0b9e2eba45cd2a902e91f9e3018b828b1f1e2c3db858f06822d845aa901916b5163e5618ab920322afa176c53d28f20bb4281c49503161544a3a852a85db51e41ca838d0a7a1f9c34f85950b1e1a3ca3386710a0651c4176905b0aa91f9e60c853d248e51e41c78b0d070619dc84e834f19021f9c45c8bd9287e320c6488c93291e31a25ecc34f248e0d545ec48b9961a19dca228c81190e31f46308c8915e2314c3f583e908c21d9445c4c19a8f214f460c8c958d3e16543454c198a7a0cfca3c838f0cee04ec84e921106aa522427584c3090e306464a944709ea13fc8158caca91314f4a3c838f02764274a4481c92422491c19f8b0d0cee0c646119312a9130704976946f81961552908c53d248e0d6ca3c838f161a0e0c908869106aa51bc18b9488a8df51bc68c548f87d221eaa46c2eb05da00caa45c089010e06faa44c319183d51e629e947b213a5174a3c94878a7a51daa3cd1d706aa51e429e9247090e0d3ca4394891ffe2f6618a8bd8a91319dca1f8c91190640ac63454878cee0cfc18c8c1986263062a42c46520192f665e98bcd17a22f6c5ec948388c651f2a40c13b0a7a06fca1a909f003a02ba611c6930d22347260ccc1917f640ac6114c818d261a44640547f88ca51f61f48b22a78b4f1421f5479869e0d54a3c945d27d551ee24a9476a8f30d541a78bd4a8ef04ec2635445867e5112a3ac38f28e70dc4202547185d615fc338546f8cee348c6708b2119860fa41a2846120c222e2a2ec53d28b92c8e9dc9006961b2c8c2fd85fd0bf22c3288cc061223132e6231845f1971516e231945a992b13d427f909d19295146a2885fd0bf22c9aa36d46d0bf617f4587546d964a180c673546b8bb21a3aa34c5fd0bf22b6aa0fc13b283d2c6658c860319ad519e257868ea8cb17e42fe8b1ea8c74fac5eac31506322f52a30c2310b81517e0fe8222a8bb1434a25541b8d26506aa2dc45f199151663498b191902335c15884631aa9515e1bf859ca8ab171c2d054519a4e18045924b23a8a233943018b22a8a70dc420454518bfe1804585544f899e51363c2878c95eb0cfc1a28af4a89704ec26454498f0a42c2a23c4f509fe32c2a22c34515e1510e152864aa8830d144c5543f867e0d1457c543d8b0a19c29f5d3eb191550ee02880f3015550e629e9246a85f19aca17543795820d045ae5435866a0aac12e543388be156aa18c2e5116950be11885c4a26319cc89843c787b20f4c1e38fc2a537142c94d542d8c1a15e42eb859ca85714bc92354298a5e125402d8057098d4da63069368a8031834a00542785ca19c296ad2d504b950563069414a46f184491b53f78a724fdaa12c48b091234229fbc191066926469fb897b06822642a11c33f068e0d144c0542183620a429e6d3cd0d11507e0ed81c0a83b0c545f852d58afe4b52a0dc48b25e5409618a8ad695ab0c5456a42f385e64092a0cc3410fd5505e18a8acca82b101c2048451246e4da2a09c01d2265504618a8acaa4ab16942cf839324a9503e18a8c00a81b13fc5b453118cea2f645e885fd26214bce33a92f2a817420c1b15409862e2d52a03c0530165501618a8bec95a30c545685403891212a248dc37d123550062ed8648a7ff0c5456753698062007c9b453fd8bfa17ec55c53fb8122106a9fcc10105914fde1a4834315694fd619f834515d5499e0489266a6d30dfc1b89368a7e70e5c2d153f180a602b29f7d3ed172a4f3e9e78c70a7db2f3c9d753eb8626307a9f4c31915454f9e1898bfaa7cb0c545e653e396aa0c5c59753e18632294a9efc5790bae167a9eec4510c994f6e2288404a7b3023c149535d8bf64d729ebc4f109fa32c293cd27909594f5622f92c2a7a70b9495a53d186ee115c20253cf8626300a9e6c7db0f16401a9e5c45109054eae06480cb27554f2618a8960a78f0c5451453c58816114422052dda5ba32429e1c55d090b121434453c1a7822d0c19b8b52a7830cfc19c8c2696772cec5b053bfa11e0cb29dec2a304c54eee0f18906a7731e2c92b53b7867e0ce46174bcf86320c545e753b5862a2f4a9d9c49d00652d7e18b8b5ea7632e549d7cb57062e2cc29c6d38d16b947e618b8b34918f13f434446558af2171220cc4190caa195c2f488c70a35) (ReplayFast.packedGroup 6 0x1a5e34b855a95fb0ac41a08fa095eb4ee428a4af3893a19c2576c1af05f91f263bc87c9095112461588490927b0b7c839905c8f93048417e463b85e218ea3e0c38508be13e43c7d0a526dd18ee1a7863a8d2f1e7c3e4463b959a1a2c3c7854f159a0bb48eb83550f8219dc2ec863b0d2e0d1419f93f515ea2b2c5748aed15e62b9c87982d709121a0c2bb83850fa118ee17687c123ae1e3c9468b0d0a9e19dc31d8a530d22291c49e90e121e631342798c6a927b118c22f8c588c770bb43e08acd23ae1e3c946847b0bb2171c586854f06aa19dc49e8b0b0d221edc3e1863b162e2f5487084f909da32cc8058afc97ab118c22f831317d12c5e58687b70f862c5c8708bd50c7e0ac44f74bd599e213cc6544b1788c6117c6544b0b96162c5ca2d8d6124ca450a58bcc9b19ca333c27c84651ac124f617687c1159a475c3c7928d0a661a7c2cb85d90b8e2c342a783550cee13ac58b869121c21edc3e1863b08c6117c5f48cc5196632a416b893c8c7718ec5fa4b1788f62c3433b8b0b150229cca2d8d4b05ea20123c7cacd23ae0d543e082ed0d16171c2ed85d9161a11ec3c78345067e4fd457a8ae915ce2f9c577478f961a19dc5ea86910f6e1f0c3c78635149a18ec65c8639201a186458b478f8cee1a443f487af0c6a2fec52383e90f1e29425fdc6910fd21ebc3db87c30c760fa4231878f201a27d231dc9ed0562403431d84650c3232625fac31317f12f561658b0b0d26516468d4b0b8cee48ec5298b0d0f6e1f0c585945b201a27da585cb0b290a326a59dc38525e52c6e1f4878e96130e0c97947c1869e2b34345944523ae2c2433b85c70bb6176454f8aa114de2c1c34887b70f864a0c31d84610c3232f23d2c7a50f812c1e4f98ad58562293a566c2ed23ae2b349468b0d15aa48c45838b87172a2ec45638bb71772118c348854f069e34b45b2834121c12c1e1768acd0316475c9468ad524622c346578533160e153c1aa834f29064ebc27d8b3b0d222f549f18463191243842ad85c728ea1e6424487770952129c0908383266206fc02985a0960f0d3c58d8ad5869e19dc17691d7159a4a3456a946d287e2c1c2a78355279e2fd45fd8c9118d231ec348846309da43825fdd1d7159a0bb49468ad528da50fc58386770a9e0d549e78bf527ce118c5fd869121c213b49754bfb95aa0d5492c4bf5a73a324a402c55b0f321ddc4024b0795aa2c1a5e7c4590809097619a82ab04b92b56566818b0a66475c176854f248e0d5456a8bcf06322fd41a2941097eb13ec586867727424f9423183151a7e1a4496181c903762b2c09093108d5719ec355907897c70e1483c4bd5a7022d8a58dc35527192c1e1aa93ea960b15e42d04ad586aa2f52568c60d27bd2b368eb8acd0fce0bb44a28a0d15a22e1c5bb8b9517562edc2458be295a32b348eb82ed06aa28344a28ad115aa2cd418b834f16b52b563f38b0515aa2cb418b834f16a52b56245838515aa506c1f4834f288d2c16597834f28112b4656682ed06aa0d3c9d84acd86aa475c1768ad1160a2c1c34c8345159a2c6c5928b0f16062f9e24583e917bb13e456ac38508be2f72566c34515aa13ec1a2869927fe0c542458acd15b22f8e1c2845f07d22f76253841716231d8c3bd4b0785da2b445828677160e51b461187b70f322c4465d8cdb09f250ca588d46d0cee122c5888bdd2056464a5eec48b0cee506c1c2902b19952c46245946d0cee1edc3cc8ce7193e2fec27c82d7283601f41c18ce3285a33a47fb855a960f19dc27d8b1117ba2c1c65b8799062a13eca198be297bb2c44812848b09f619dca0d8315070a40ac5f34b11a83a409434984fb0cee1fac3db831528361e7c3ed8bdd070642ec5fa942d17f211942ad4b059f2619dc5828ce1194a34648158d20960b335c5848b1095a30bb456882ed27fa2c146018313069e31c2582cb0519ea5014a0686770fd61e7c18a943317bd409618a9005a00a180c2fd8ad8a00b2fdc2fe8ace9f270d148128b2096233e4c33b87eb0efa0c545f98be5200a3042568c34515a22c4a582cb050c0617ec5884b05999e17f458253fda81e33fa3f3d3fd0fce2b0a998c1bb037e03c4057501987d24cc268ac48b2031097696a825d19bb00740188396996f1ddc3db86930cc21a4465b84a699af1a4c3488d14963b19749794b198af219c2583cb190bf617f45834b09963a17ec2fe8b08963b33743018b1c94ff29fc2e68a5a996f335c1c28cb6a8e30e2c2d15467a87e2d941a08ac6a8bb27f418b8a0099eb1a4c3488cf4a66b19cc33c8577266a4ea2a06c4ff062a2f7a60fcc1f09f22faa84fc315143d3e4e18a84fb192933b618a8a24995f19b42bf9434994332846364ca59a32122c67f4945928a2ddc5d884f9172925166528945281932965b784fd1719328627f8c4c992b300427e8be4974328b41898a5696e70c6418a8a18912f0c64524458f810e023406280cf112d140e2c78f931942140a2c7cba116e6163a630c1bb255205e25d0cced19fe13dc6524b7389e213f4657487580d2019c0bd458f998613bc687450399e613cc65542ed8a7a0bb464a858e85db51c484e858f071e14f4281924705da0e0c586887528ba2e9c84f834f03023184a3d948116e62edc5d5947d17412dce1a7947b161a0d54a418b7328fd21d65d18b9916fe2eb45d88baf16de)) (q (ReplayFast.packedGroup 6 0x184c92e480381ba200a947c61527cd4406297928e80fb1a4403e4ff980c24402123c2471ff110ee0309332887310ec34e84389ff716cc7fd8d4ca8c70f4401e8072a8bb1bf43598071000a089a6bdc0811af5516e02690aca8b30b0415d80d6a89b0874149544b8bae511e8db864aa88b01641cb543f8c1a19320f5c1eb283950de285938297f717245fd541d86a6035aa0cc1cf0ab95046a088d270bfe339aa08c5f90bf633a2a07c29305220aec131540d8bde179c2e25409810e023421f54058112023429550f3910a371c8798dd682bb05748c984e8a7ff33943f853fd82ae0c42077c0ef015d4fd62be838d0b394e36a31938ca7e716942cf857d072d22e645c81b8a7d7078c90544ab891612aa601c1df06c52f965f28c02a7d3076496053e78afe085c2cf50618afe41829f2c0c701a611f29f1c49d07012e8e5c6936f17454f7e1488293057a098a098c22102614f5e2cc83809f273e4c52253d584464f3e0fb90bc9e2b091478a5381a7021932139c24504e54ee619b8ab2973b2e7427884fd189d4ed650184ff14194ec602b8222a04b101c9a39024a75f18348bf5337940e280c1c28a04a5d70e3424b84c6a16b02240458334a0c318349754bdd826e017220bc45f17ba105c33090609ecf180c9ea4f61811a4cda720c139216938be7178f8f1c9a09bc7b34e2f9c5e099c1388e409c5f38bc1358f60a74333949cec49b0ce14d1e06a9346a7030a8c2f7537d91221b929b3c2a304b54d361228326a68f032c1644879808621e2167c66d03f60b3a912c02d24494cde1b88032a6230dc49ee8402a5d7007401893f2829f053c00487a0a5bb0b0c14951958672465295ac2ab04c54a362f0824aa4b30df42014c958cde0bf25f2cc9509fe2f9291ed143162f1fc458b523b866a06c434f52318cee48c291cd0bd23f30ab411b519388b60ec28a1c2dd0ce144766df8faf077e3eca879c3bd1b9942965e7852aa04b4f742034be597be2f9427d8beaa01729a4551845f14ed04c68188d1b02613e8667286709f270c645014d858f5e1792697c36f1a5d35761b78d1a9aa747c40ba4d5185b2073266dccdb1495225e44b8a069a970464338413182620bf269fc9e3063227a2690ce190b3d346e17082e3006533961738ce499eb015488e4cf189b219c2677c15702ed33ae0ac817499cb0ba401941ad88aa11f20d5c1ab035a05fa671c0632699336e18c8a08999f117c2b04ccb863227fa662c88305fe0b840194c0b981628325f3c5fb17cd32f624f82e90ce104ce29e9015006604cc2614cb7928a0c646504cafa18e06fa656c171037132a609c8300983f19dc78a4c03983e300a650cc5318b631c427c8c8a98a7328427e84fb18a5329617786708e8f01943a34ca38222044c3384c9983b2035a64bc1bd02de06fa648c53f23f9322699b8a669847045c2744c0ba7d2293a5eac45f17a9241e6a9928283c3078406b809d120d2fee2ff913097432dcc5d04bf58af6182c91e4be988ca32e464b4bd5870a13e47e54ba1974228525b9cb7328b90d361a680d6976f0274160828e976b2e7c27b8b74975b4f5c65384f719dd2e7662684f718d52e465c884fd09e232b25c8cceb09ee328a5c1c4230d3d2d8e7728d85078a3b825b0c18b0a552d7696e8bb696b70dbc1d94b31862e2b3a3ddc6190f7511d6245848d19e511b623a846d01ad2bf63388aed8b064df2566cb9909ee2dba3ecc389098d011602287d89587292418b8a1e95830f9428a4abf8c1e110255ec49d25692aee9f58bb095732ae418c91f895734ed45ad493d852e4d9a402c3151815145e3c087d889a3123426885168f4748e420b473b830206ea36fc463258518f609d850d09851346a2684d08c7700c4252448187d2105a1afc37b076d0bb61898a4e859f167402d822284bb0bb431d825d03160b3c1af893d17190d7e167825d0c760bb42408533248e2e4c0c58caf06aa0d3c2a78b3116ae2e248eb868306be13cc5b4435f96f2118c55d82b106822e4434885fd21c2156c32b879b0f3a1e1435484cf201a18f41cc85c70b5616fc5c742cf84ba18ec167848106be153c9a38b6e86bf0b3c12e85330902491c31d8bad28ca1a441a7854f286e2e648eb848916fe4bcc1c28b6e859f475c31d82cf09022b0c12e8533248e2ed4300867503162e0c1a7854f08c62d84a238b9d056213b4402855b02421e8c0dd873b03920d7a167d1d70902097431d854f0dbe14cc923834f0a9e2afc1678ab9158a2af423184890ab61e643bb84a7070a2ada167c7e70d2219d4299818b06820b3c87093130efa07240dd8121252e2e7c2318b7a957f2d545b18b5908c612242ad87990eee129c1c28b52890309740c5893c859f1a442fe941884bb475c167825d247e2b3212ec2cf248e0bb416f8aed0c1a0972167c2ed0c7642a456682cf175a2e8c5bf8b8d091619d41a78ac117aa2d72167c34f174e2c341678b8315862e445da8b61288e118c15886750f6e4a0c3cc85c70d1e13ac2ad42cfa8962e9c5868abf17162d5c55d8b7917260ac41f4846315fa35746a88481020203541674afd96f2118c1f48b5715760ac41a087b710f64a0c5b4879907a6156a55fcba7161a19d45f48b7d157e2ea45ad846315fa186489b8ba497d32c34502848b0cea2f9c5a98ab717ab0d048154b17893a40c2585c1f920b9) (q (ReplayFast.packedGroup 6 0xec2aaac1071ff1554e0ad8510aaa3103ca5485e10ed61d541f6554f80b20522a54c40f2951553697892ef0521478e1a191e28023441421d8011073915c62b89064aa9703d421781acaa93046c0c755478cee22224d8c343066e26c2aa0c3c507723722a9fc3cf1fb51476212851d29ad39ee2e38e7b2a7e21648e2d2bb238954fea9f85cd107d502618c88289cc70fa40488e62913f073c44f52bb8af255042df51c58af247142df493b828a24ea73dc83f2a7e173c430480b901621c249dc53d2915236e34a869111b523ce0438089257523ae47584f109f624ea475c92709ea24aa472c4630ac122c624484f10951200604380890372200441188b11cf5232e30994089017202c47988eb11ca232c704c245011a021c0458089012238f470483e90306236aa04c53b071e50228ddc087011646ea8b7c33722dd551693a8818a38b0314a16860d0c92192c8c584292389550e29a9246aa83033c0158549075d4d7e046808b12a1361633685be8e1709cc1228d850e1540262fc8f0d12b13c0639690088f8b021c04587c49cef171c1e5935e92a7254c73b4e879c2a3c040cf8e869cff067c70b4e0d9c1a39faa9fc5c70d162192a9ec0cd002a0d628e6c0c5239936de17290b49b5736ac2f08db6aa7706740e952758116022493a55398b0216fa92ac61324a954de018802f05dd54d6309859caa6715e4a5c85c4a6b314ec1c7935924b954c634885fb0f6d54be01784a1031e1f2a922c615072a4912a96c2912a5703cc05655298afe085c92e552786921edaa92c5c520b217b289ed17102e9036e89e80daaa47364c00a55218a4e1552a8fc183168d54763568070aa370284149442d885a4882a8cc0e728c5545e4ed812719fd544623c9510aa2b42d40105513a2e205daa88c1e70ae5436607690d8a88f182ca8854018bb61834a239400aa2316042f7550f813a0a4aa86c4612505542e2e29507061219c2a84c4db20b1541e156892eaa0b147434f5503994600ca139c33b04e5540602880b2a9ff185486654fd8c2a087499754fb8c2a167aa7cc53b071e13029ffd3ff0065512e2eb860d28961922a7bc45924194bb61f0874f26dd1eee2e587ba886b475421a861525d953d607280e901da366a9a0c1c703863602106c0e5052e07cc01d826705664d0410654f38d3a06f2a67d4cf222553c624994ef82b613a283dc67b20f51d06296853903210e1e34e828e81df0da41f68741070d012602480ee84fb09f41655085a62a122484254ed891a21faa75c15b02f553a62c09332a9cf184c2d254e58a7a131a703c1a10336381aa71c1f7061e538615682348863113c21854df88a60ed220cc69108313e0e33a87b69efb537c7be85ab1f05537e2d785ad1fb1382e705819f03363872705ce0b03423c1a73fce7f1bd139e673c8de0a9bb40d4744c01f208539fe747819d1cfd39e673c819d1d113fee6f38de11bd2113c0f8836707763fea8d6c4fd14051f96026945e83af03740d087e5235a075aa6dc03b00e55366973825aa9af11644a654d58a260642a69c26b052e0acaa68d2e72101533e87482b297c319f433d8be0a99b04640af547388a251caa65c05b29930e3401954c78106020470454c58892113c72d50d98536436448c54c1806200bca6054c381f20d8aa60c2ef223544e60e291390299436e041829704ce436aa5fc1f1044d52f602682230c2a16728c6c0eb231952ee2bc85d90b3d52e60ff82a9046952de07c82a505a152d622b8377076d52ce16e805705f952c6915839f295f003400987f69193181c46454ad8c220a325aacb55179a0c645974b55862e0c545aa54ab82b605f2a54c44508d1529e68d8033025a0bf2a52c5830756170a9e7c2dd279e48e2598cb3115d10dfe335852b06fe2f3aa51c54f0f4f116420145b58f4e16d2a50d01509814f769ee85eca93f127c274549d941e1ec618a8a268bc71ec42f1549b80b63d82a3dca6314ca186453352138bfe29ca8b3c0ed22cd428611190a7210141360fb82348da703ec03386d291eb022c15480d691df112c1b5839c840f097c12d82070bd923b608a936c91d31f94909871091c303ec2b481ac919315ec2f748ad88c64282436c86d10ba218a436c82510ba23a442884f50cf60c6418a893f115a0d54a3d88c911c2413447a85cf274e11943ed87e10e5e1aa48ca823f10da23b447794998c1617ba476c06d00d617e431c86190b8a23b2436c23f10da091447786070bdd4136a4c9439104a526418a893f063201ac03488ad062219bc82680c700ce07b40ba84bb248d24fe1a8882a91d324fc474831506a222daa4cc85d104a01a40338023002e14440be817b0292076c41b94938632218a474c8e9127d426e034806729251d3e3bb874ea09b01a4033817d21364132a4bc0e500e521ee2ff887a91d30c644745495889e07c47fd549383b604ec0ba513b830644eaa48c2d906720ca245dc3151175523e303869ea9130efc7e654858a5e1a7a897c4ff225e42eaa3fc023002e51faa40c127095951fe0be817b03b60522a3ec06d00d219b4996816f05f951ee03580690cda0c42352c69505b21a92a3ac48925fb4bf434454658c22508e161864aa7cf18549ac85a292330a6c48c48d9860a2362999c6050bdd32460548c9096c314cc5b0463d8a7a18f24c8d4231321493630b924ca4bb) (ReplayFast.packedGroup 6 0xbc6f792d903321b12ad2c3cd14b1568e26582a12b4644549cb8ddeab471bf4831830502a5053e3b687692212053aad0c5bb255e0ec2acfc06701f2035a476d20b11d956761e283c91bda15a46f7559b820237b406c80cb1bce4b3ca3183d10d5a1adc39e877307d6119c28985570aa9563e06c91132b1d458e1e5839f22c601e2aaed55d2b33564c6f6555dab22359c05c80c10886056caae906d860646a4a6f83af1bce169c1bd803d061a41b46f0559182d656428afc299053a37948af8de2ab23059cacc95911bd956660ad8447088a37a4acbd0591bd556569649593889237caac8d59101f605faac8c17f02b65374aaec7b91bd14ade9b68ddaa28f446c95b48ef80ca111404280eb11de0ee41e08de71bde47dc6f28e852b0a1e8437387132aba11948a3558f8b32377aac2c1c502d63762477c0eb00ca111404295851bca3a14477876d21f607146ec958d2ab252a2ac6c6331be5562e1878de0ab0b11741f291f708724b3c52c48ef888a0dac88f839f11de132cac281c5038637646ed92a9061e56266f095878b6637caac2c065010a11141ae90d91be555761ae81d4a95305ac6f7533d82d237ba15acde501da0a6c31992f1056a099c6f1516ba2d6032c0189567075d3a1614d8df28f73113c6f941559be61ee40b38dd902aa379499e8de102e637bc22780f723ea379c1dd8e0f0e92447c831876d29520c0c1568e84a953019c0a892b901120ab436980d71bda1164aae9166a67b0a6c22785b3060a08ac37e870120c61d3499e815082ab1ee422791f71bce05cc6f783bb1c1e1d243a5911f20c6438c3b681551bc20a842d98305045a003c0a84155a3ee379c07b81550606504a0aac0f702aa054c6ed80b50112455c1b0845908aa52dc6f58ded0c5252a2abcd1571ff51ee63dc84cd2af1560e0738072ab030c0c0a8557f878a0f046b3957982e637ba20dc267056909a61e287d7229e09a420d8dea9d0b3a1482154d78b56379c1de95812561504ea099042a8e70f0c82c8de8a6f70c0c1b0834b1bba4dec0e292b90299483e9a18de30116483c6b3835b06ba379415380f928e6376c04087f50fee0c140f88dd91bbe471c13d9346a8e703e415393431bc6019c04480d725460c0c3fa808528b711646f5534381064d0a907c063241e516c8ff808301020d6c1818de32546376a292c05b038a070c6ec8ddb08aa15a426e8069011204542aa92a90a4a0c2c0fe9578a8b7517437690f703a237640cc920f010602046f18ddb022a4b62907c7a10fee1ab40029378a3ff08ac3fa90f1000254728d9c633054216cc22791b32afe16cc227911f0df60e7c009c0131a9946ce8a68d67054216cc1e091111bde03dc0b58ddd1bb20d74182891920d208aa8a6c0ed054241ae1e2843099fb107ca3947cf84ce1f3a49ec44b088e37ac6f6808d0da517a620f8de68017171c157845b127a002c07680e91bda37742b685e920ca183c325493d8c6216b414c87051bb6070c0e38ddd0f73059c6ec47058e0a378c35387010e7218842ef85e11bd61ebe293906e8e0b116c03382ab25820ccc07b89431bba07146ec819723fe147cab694d88c3f02d42d686a70e021ce430f85df0bc237ac382906e8c3f18c42d682990c3d002e31885ad05321ebc04180810016378c6ed906b044e0ccc15582650e02097c39c85df0c411ebe14c80630fee1b2c89381ef03ea1e541328de30c424a7c84085df065e50d2382c0bf0e0a11743b892c91bba070c3d7477186ee115c03686310b5a39ec14c92c11bc607d4353906b0dfa1c04878826720c61ce43568ddf0c42177c9e8841f1bce483c6b390352aee132c24d8dd928b60c1408281508e0b18c42d680bf053237b43d48de900da115c1bb87710e0a4b046f186a70e021dcc39c91670c4210342ef84048f5f149c6ed477186ee115c3189041081610342ef8469233e1d763ca87708e0b37b43d48de9055e171c32786310a4e376c0e181c71bba3764273816903ce1a3c6f7927719fa2aba311c8d91bb117a607690491bd9106e22385e90f721d4c88f8769073e459c1b2801306ce103420d8de68bd30a6c31984470c49106e3d48df1053618cc22394d7179e149c2ef8ddb0b32071c6ef8dd9083637842d986212366089a20dc63301da0c3c382836da972378a134c00d053618cc076844700ca1b348a687390c460dac1b3836d00260034076844700ca34a469585fb08361d743b187af0fa617a413490ff066e24f2ac0d57d0e951ea6319829b0b56111c3d4957f8f7218923d4c6330b560f0c3d485d0aafb1eac2e8557b85720d746ee51eba3d6359c0b58def07820eec6f690cb1bcd47ae03783c9077e0f2c6f78de71be205a48f88117023247aaabcd11b00651c560fa87151a9a37a238ac1f5054244446ef8267044e169c9458deb0bc2092c891871502ce23c46ee557789ce40d2abace7b0c5e18c46f68de5054e1f7aab9c5b306ce113c1d255718c2a4caaab7c6030682221aab6c09d038155ae06b84550c9955a6ab48dc7078a3f2aab4c3b9077e374a620c69118812d06ab0833b06822d02ab3c4e1217d559607181d0aac731c44e4812716c9558619f834506722b72620c6930d2a3102aafc53f086d3ac6aae8eb1082637b2aaec415081e37aa69dc0e71a7652a2aadc1c5099a054aaacc4470ab20f042355557803e))))) (q (q (q (ReplayFast.packedGroup 6 0x1124227844d1bda37a46f5808d0fbd0a768c18dee80ef37846f481f11a9a1bf483186fb089e0a8403181551bba03a46f680e700ee37bc0b595851bb243ec182829c80ef039c6f08de903e23534380877302aa37747fd95590c6647dc6f240078e0243c43a686ad073e001c03b46b1854a0b342238459049637ac8a7874b0f2a1ac46f1829f0bc2189a367c9432a151ac622c8deb229e1d3435b83c501ce09eca6d8dde87d70a7c946424b81ce169c1bc8d67078a561c6f082a525de4bc445f8237059a377c6f1845903de099401d8df31bd60a7c2f0824b0d621c1a1bcc1551bba47344778deb08b2455cac440e9818637a40aa8ddd08aa03ec1bc8def2b0a15a424186cf02aa37743238de501d237cc14d844f222a377c31480fb00ca019c1f58de111ea378c0418267224d0fae3238de51be644546ef80fb07d51b3e0338df11cf61b3c8db8de48d9f115407d83791bde15a424188e10c1e10ee157864a86f303ec22a80c31bd244546ef83791bca47dc8e68de722ae0d9c1dd8de1292a37ca1bcd0cb06f10fae0aa8ddd03e2019c6a686fb0e2e23c49608de2873b10ec1ce4379818637a46f383bb055e44546ef80fb08aa019c1bc88f52b56378a1bccffb1be5030e0aa80c306de0ddc49c8df106f203ec36a903b02f10de600f807b1bca3a140aa8ddd01d20ddc6f5808506de379c1bc802f1bda10e47588445229237bc2ac83cd08ce23dc3b587690eaa1e841f581c50386144c6ec8ddb0d9e139c0af93d3218d452674281551bba03a495395850b7637cc6f0863300c61e848a4493981860ddc1b78de7127237b421c8eb1079e296249cc0fb1272376481dc4e729b924e6061836f06ee1b540aa814b02f11b5622d84db0ad223842aa903b0c1e14c421f40c388b605546ee9193075e132c26d84e71bde37640618de10b7637cc6f88e7b297e1b5449c8dec8dab112436a54bf852a0a6cad1493981f6432c8888b048dab071403080e70ab218bc1ec814f08d5030e22d83af09ce376427084cb297e37b436a80e7018637c43f98df3054235ec6ed8331023624e2061c6d5297e37b422d81551bba39ec06182950532568eacf8de48187464c2d3845b075e132c2738dd9038a039c9a18d7b1bc6030c6ed46d582aa377422d83af09ce37640e284cb2326169c06083050da952fe22d83af09ce37cc0aa8ddd1bb20714ad152ada55a377a073c0e701d652faad6d0451bbd54769738262a9af03a407294bf9bba05546b348f1852e099c47854b781ca444a9bdc3b51bd14ae636c874d07454ab62cc8de6a41f09ec166519f8fe20eba71dc1c9029605d23fbd1a91bcd1dc63fb87a1000a547230fc06d1cf6035c9608295055a0a9c6f18de11bca020c0fa906f044e039471d87010c3e1ce41eb83dd233e379c6f685e11bd61dc481b50db81f20a9411b9043009a013c58245d180760f74ac186b50f5637cc31785ab0ba13a260b48ddc8bab379c1b394d68453111c1148de1055a169c95685a7045237840aa8ddd01d6071403280f91bca0d7486d92f11bc508a6ac381f102aa377407581c504521bf42ea920f127b0a846f947ad8cca0c2433891f71bce0d9c156893d01f205546ee91cd00ce23bc1dc8deb073e1d24831937b296e0b2422c91588bab05546ee80eb038a418c376814d03a2041495c819926da23bc6f545d38dfa1bec83190fb053b00240a64155a97e05520b3c6870ba505566f08df302aa37c42d682a102e6059c6f78dd90d0e0c1411587010f5a0a7486585d51bd90a762d68de707a6174a0aac15501ee0a746f08e892b4152fe07b9043003a0ab411b94bf1be216ec0aac1551bd152fe156801d046e013c02685c716091b5636a8152853b116c14e45d58c5e175296fd28b1bd54b2e1eb91bd87620dbc6f3429d80ce03dc9608de3053a44446ef81f12086059c00c80351bb221ac1828de5044a099c8de86f8a0df16b46f950698bd211fa69ec6331a7903b631980ed052a0ab41558de11bc646cc6ef86a720d2106a3e7c63325bd1ebe6f980d501921124227844d1bda37a46f583ab0f5e1604a7492cb0a86120a3d7c54f20dd002e6ec81c71bb602fc2d38def054e37946f980d501a2033427483ab297e1ebc6f585e10f9e377c0fe803302361fcc6f8800b0c3e0f7c6b354bf847e2322154c5a71bde0a54027805b1ace377c07383db29b61ab487895ad1bc60aa4a5f8de0ab5b377c2d3823f2b3237841528de52b570a2c13389eaab530714ad3c30f1bb1352e187815f022e352aaccc1f3053a089a811c1012b311d6e07c8d6701fa37740808ded01b203243ad8de12b4e408c11b55a781b203e46b380fd1bba1d6c6f080c92b4e37a48a5d14b046d569e07e8ddd01f2359c0e2808300be04046f680d9078a536c35687a1299f0a7c6f9514b8062032c1d85023888a111c6f58de92ace52d23adc1c5053a43da124c29704ce533c8a5824881870ccc4a1806d08b64b0406c80c31bca03e46b3875b21ee37823add4b925e20c24362c5bd0ce1030e199894308b64b040618deb0a4e4eac86385eb2121030ead383331286116c96080d90556018404284450d9a1d6c0618def04ea136c6f392cf075e0da41f680310bbe098a061c0d900c2111404280c30dda0ccc04585590d8a07540cc835b25b2408c951801b005e16047d055a780c24a2c8c992a71bd6) (ReplayFast.packedGroup 6 0x563469d92de831315ec2d141679bc64b646ed40e38c46359a05cc47f0a6e120a03dc06929ae37940738ded1cf604643ef807b1be637a43a585ab07961eac05c81671bdd02e60718e88800f39eca6b8de501ce37b408c87df1bd20f2c05c80b71bb21d0c0358de10b5e0c14003822a8233535c08c407b81b2039c6f68e7b29ae37946f987df01ae37a4228807b06d637aa08dd57d0d6903b63058292816b431c6ed407b87964ac2009c0b51bd21ee46f980ed00461b546ed827d1bca45b46f680b51bd2046c6f085b311ee06240098dd900f61c540e28ddd02aa23c213ec0b51bd2046c6f085b301da23dc0c480131bb201ec01180270e2a07146ee8155242e359c8a68dec81db062408d8de1016a37a413e8df30b660a9c1558de51bc603b43538ded0e021d3497095731bd640dc6f3427d9be61b546ed85271bd6144c0c4811b1bc202d46f485b307e217841558de28313062407394d71bda177c6f24189816a37a40098dd9099a37bc265811b1bc21b546ed807b0046009c13e81c51bba05546b38df30312485c6f6957f086106262b580c901aa15541a9818903d909f60098dd9023637841828df30026376403d81051ff202d46f4811b1bc216cc36a8ddb005e020c04288571bc637ac22c8527081617ac2e2411b855a37cc08d8747016a37a40098dd9020a00b43638d67078a09f42d383a30e92418cac0823482371d1c08d8d671be61b1e36a8ddb023a02d46f4802f0036008c013802d046a08dc7d085b91be2436c3d48de4823702d46f480131bb213346f784cb0e8e23dc36a8ddb00f6041401689390d8e07146ee856b1c7637ac36a8ddb023a046c0168671046e02d46f4836b11ee169c2dc91631be138ee22c9520927302d46f483c50daa376c0178085000237ac03984590a4e100c35b8555081a1dcc2ab84668e8f23dc36a8ddb016a37a40098dd900f604140118027005a37b490b84551bba035c0e280fb1ace1d1c26584cd1bde15a42aa85271bd6021436347478daa376c05a8de90026376403d8105220a1d1c04283bf1bd6379c2939036922f169c11b47f58b661c5691594af07491b566f987151bc2004c6ec81c7016a37a403d85b3089e1b5447b80131bb21c546f083050fe9245622a85690aa91c5605a8de9005a0ab447b823506061ee438a48f78046009c06c80e70fae035a3fac0b51bd2113c38ac0131bb202040e3810500f63fe236bce3b1bb9187e2298dec816b02d40098dd90c3e054236ac2a7055637946f194d72685187e05a8303005a53822efc023004e46da116c03d01ce34ec2348deb081a245a0a8c3051bc102d622d801b016a37b40a890391acd054601783af09b608b46f294d7005e0ec42d383af00f637bc0a890630d6651746f085bb1be20f7c03c422d816a37b401783b1075e008c01385df02021f7c8ad87ae816b00bc1d885a7075e01ec07384db1bde030c6b3861f02a20f6c6f286d720c602d487186b31bc201cc002822c8c3f00bc1d784db1bde054483183db0d66535c03c40b58bbe0a9405a41518026376408284cb02a1177e15380131bb201ec082802f0046009c06b87df2b3e036407e8ded1ace37740e2814d1ff2418c04080010d66376c039811b023a0f743f98df0816b1b546f940139be6004c05a8119854e379205ac013016a0ab46f04115807a46f205ac02f016a11242278ded2aee37a205ac06329ae02d400981151bb6020408c811700f600bc36590e301aa03241558de303ea1c546a68d670bbe37a205ac01301aa032408a8ddb0232045c03d802f016a02fc0e18ddd02aa0ab46f98d671bc2177c6f4843107924cf22efc61f09ce37c482f83b6802700bc00985df231e37a22efcdf3004e008c00980d701b2177c6f081151bb601ec2d9844f11ee37740e187f491ef03640aa92c911e355fc2188d668feb02043fa94b1060647aa435c45b1bd1004e00980e70faf11546f640138886177c6f081151bb601ec00981c31bba116c22a81551be637a46f68d670b6655fc71a40138886177c6f08063022a376c040807b0d9643ec871911f1be621ac22b84511bd237b42d9801308860e7c3eb83c12952359a435c1151bb6020403d84430bbe37840318df321f6447c6f5845b1bd216cc1b5839f02ae47aa2efc157005a08d203dc07b1be509f6016823680f7177c03d8295005a0a7c14d8de31bca21ac11a8237241a1814305827d0696096a435c07b052a00b411a85df053e378c2f5829b1bca21ac6f4807b018202f405b8295020a00b418182e9061e19c46ec84a3046e169c2df88f11ace03a43d68dec91e348240a68de720c640dc2cc86b31bda377c1e294da90d737cc14a807b005a08d44358deb08ae177c14f8de30bd600bc174919e90d70f9437285df80f60a54016823500f637cc14f8de306aa42e203dc93d1bc100962d3801d01ce00946ec891525ce07f485f8de31bbe378403d8d6711e25662012c44901ce16142d3803100c200944358de1054a07fc2dd892f1bc637c4041829f0c5e1b2c3d087950ed218842ef85e11bd6115c95f840509361034a39846890d7009407381ef00520a844358083010a378c6f582a303f2115c6ef959f1ace089c478d0f10d5a444a435c2a100c2112407381ef21f61bec182822c804b00a401281c51bba116c43548e185ce50bca1e470780c2018cac58dd88dab)) (q (ReplayFast.packedGroup 6 0x1b40038df107ca0a9c06b88590b6e17d46f985e110b507be6f2845b00e9045605c8ded1bca01d403680071be200446b3915b0236166422b86291bce37ac01e83d11a75039e05c8ded1bca01cc07386ad21e237ec6f940e78022359c0739112817337940038df10c8e01d42298df300da456c6f1829f017221bc20680730d3e108c2158deb1bce11342f0836907da1d643ca862680eb01cc0038df11bd201d408a86471be611fc05c81ef04520b34206844f0022359c1518de30d3e108c2158deb1bce17841df83ed22ba0e7a114c36b06ce41a46f541ef88fe02e48254155883e11fa08acde900e637b408a8deb0022359c8a7874d0d6e0f140738078829f0a8c168411b8546483a08ac075011a455c6f08ded03de37a203acde9000e37c406a811b0d3a01d408a914505a237cc6f681551bc2175caa64115829e378408a8ded03df37cc0aac2a10022359c073906a829f37cc03a82c30022359c08a86b11bd901d60038073088603546f880111ace0b346f986471bda039c1e28075240e35346f081251bbe00ec06186ad21da453ca2d41258bae4bba08dc4431bd201cc0088d67022a37b41e280e7240e01d46f98d4d1bc2001c6f886b10c861a7a08ac0d501a6033c3a140ef807a00ec95640c3878a560a03dc45d07a23ac469d83692b061864356873d07d901ce0398de10b4e001c6f8807b1be616cc6f4928b018637b4323886f207e114c16580b923f9030e6f980731bc216cc6f4806d0186116c8ad40c39be601cc6f085b31bd2169c9458deb0022359c6f180c325d2379a061c5e108ba113401e83d11d6203ba03dc0731bc2169c06182bf1be616cc03d8de88187030c15382cc818701cc6f082bb018637b408a824b1bd1046637a86b4822b169c03dc45b00da01ec06b40c38b4e37cc2d98de908a61f7c03dc02b076101ce2d380071be20a9497792f100e637b432391e9059901ce2d380071be24bc46f18df3054a22fc03d8de90022359c33283c5049611648d18deb0bc22992003ce7b000e169c0398de10a4e01ec6f485ab1be501ee0088d67076e187a039d06f000f001c0088d6700da37a41e58909000e01b403580690b8e4e4c188800700da01ac0088d671bd20f2c6f08069115e3762003cdf31cf6001c6f0807b004b0a9c06b4007800e37cc73d85c722ae00946f48d850fae00446b383cb1cf6004c07380c31bbe07dc8a38de70daa00f43a686b72b0500961528e7b00261f7c1d48ded00e600d482d8231004901ce0088d67054a39ec3ef8ded07ba18bc08d9582800f39ec0088d6700e6378429382a525de377c00380c31bd21f7c1db8dec81d342fc11b40c38022359c01d81251bd611442e88dec80e737cc73d80111ace0a8403d915b01ae378c08c86a721e21ab40398de9089e018a039c0111ace4b2c0088d67022a01ca03dc2a10022359c221800710d6018e1e58e34800f00446b3807b000d00466f980111be2018c2d58de90b5a37842d380c30192452a061c0111be2018c2d385ab1bd216b46f08077a0864abcaab406380ee37b40088df100c637a48658de7077a432c07d801122222c14531407780c637a40088df10f52379407c862f23ea1752031c45b002237c473d80631bc201dc6f280f922ad01de0318de122d600446f88631055e39ec0aa8ddd055a1b4c11a8ded0c9e56a4383844910be0d7486c4063802237c473d94bf02aa377403180bf0386376caba870480c700446f88e7b297e030c6f294d70c6201dc03180111be239ec03380130e2e1c4c37d9229044e37ec6f581ef1bbe0ddc0268032818700446f88e7b054e567a03bd4d702aa55ea008c0771be5003622381c5078213341bc800d002101de03b8de51d0a03a46f680e702aa377414a8dd9038a01842248633018637a41148def2ab213340a742299bd203a46f682290c450de61e0839c80ef05546ee80e91bda039c14a8dd9038a018407c8df3089241148218ddf003e05e403b8de92b42378418282a10ba64e2203bc0e91bda0e641148076852b0a540748dec852b0a542ef8de523ee03e48e683791be6137422c84e71bde55e4ad64379852a05546ee8deb11de37a426f86c71bdd0a56009815f01d237b40aa80c31bd237744778deb0e2a177c6f2830f1bc247dc6f380f9011a039cac8837908b21b54acf829524551c566ee81c31bb6116447695208d8f37ac22e85df1bca47dc6f38439259e56922efc5df018637a22efc5df078252a21cec1c5099a0e722efc1551bba0d741578363148908a61cc816b1bb21b1c88f82291bca1c546f386d50b4e4abc2ef4715a3ea032c2ef46d5888e0ee48be4229888e47dc07c90452826379c6ef830307720d9c114839e8d8f05ac6ec81551bba23bc6f5808d055a1b1c6f2959f01f2504c95785a70f591b1e37581551bba05ac6ec81c5088e0194073801305360d7487d81d10102066495b45df9bd205546ee88ef1bd60234319829b00ce111c03280e70bbe1c640b58dd9038a0d74365885f281620e22efc1550bbd188e6f485af9bc216bc6ef81f11be645346a68d670df6055438b85df9bba0d7448c45afa36637ca1dbc45b076e0a941f888be876f116c6f285af076e559c8fc45afa54e37bc1ed80e706ca0dbc1bb8de71bd611149788de31be618ccaa84527a2ae0fc690292ef1bbe4bc46f1875b2b4d09f66f3803d07b6) (q (ReplayFast.packedGroup 6 0xc141124005804a376400380d90022359c02f8d291a56030c6f280b906b6000435686b30d6a02ec37687191bba0acc15c81c52aca18043d083490102251a000c00701b200446b3807100f2000400240bba1e21b440128dd9000e004c0ef91cf2332059a05cc0c31bca00946ec80070022359c05d8005038a377496480790d6e1dcc07180b91bd1038e00380251bb207146ee92c9038e376c06380c50022359c009921901c6039c6f3958d0459039e02d836f2159038e00380251bb207146ee92c90022359c1e883db01c6379a03cc007004a37640e28ddd259203640088d6728c601e46f3957f07b637a4071c2751bdd00160618de5004a376400380d9019600446b3805f0f4243ec86b8ce30d5a1bec00284cb00f2089c1cd85a726f502ee0128dd9000e03640088d670106020405d8de31bb64d9437f40c3804a376400380d90022359c07e8ddd038a43da05fc0251bb2001c07e8ddd038a04046f680d9019600446b3805f0f42435c3568003007a01e48828de7078a132c8d48de8816b07dc003807b819208d2031c1f7228d0096012815b00c602fc6f04063800e018c07e8025002202d403d90ed000e018c0808ded004a132c0088d67078a21f46f940bf80f643b40038063020237b401284cb019200446b383f10b4e24bc2728de920464b1a05ac17f09be37a203dc6ad000e018c0808ded004a03640088d67230637bc26f8de9078a01e2031c02501c601ec6f2806301cd01ee01280111ace0f2426e8dee80c7009400380c902b6018c6f484e5125d018e012815b000e036406480111ace018c3569113209a377a031d0ed004a056c01284cb000e0324008801309c647c485f92c92afe08f422385a707450096009815f2b1600946f4958700f6379414c80111ace00946f4801302be5574181800701b2482411580631bce43c46f886ad2b1d01ee0128de90026057caae8303000e03640088d67020237b41e2830f1bc201e435690f12b0e4e52012c01302be557400380cb0022359c0128169235201ec081959b2b2d01ee009815f000e036406580c70022359c836903529be457c2c18d4b1bc100960038011004a4b240bf4025804a37ca03ac4f509f631aa012cdef00ea379414d802480eb004400380fd02fd00960088d6707b6004c0af955d000e0364065863300f21ab43a986250b4e0c2c1af4007817e37a422d80bf1bd200946f080071bb201b49608de3016a1ab4005d0f1239d001e00580751bda030c05f8de9000e00946f082990022359c009815f060602d435690f1044a08ac00285a7296a46046f58de700f637ca05ac00b00ea37b405f8de90022359ca8c87f6801701d46f680bf1bd201b40088d67000e00946f094d72582378c08a85a70d4e43c4356800b09be0a72005c0111ace00946f080751bda02fc6f4806d2582378c08a85a70d4e43c435695191bce02d46ec81c71bb6022427084db01ae0aa4005411580ea37b405f8de90022359c00384db1bde40f413e40e389ce37a205ac0b51bc602fc6f4806d258202fc43540b580ea37b406180bf1bd2001c0128de1053200446b394d700be4d0c97285a70f2a4a2c6f58df30bc2468203ac0bf1bd200446b3800729ae02d42d3903f1bce00f403a91030ead01d605f8de908a602d42d383b106ca537c03a8deb1be601b407192c11bc6178406183ed081a462c273856d264903be0e28ddc816b01d46f58df3017e37a4229806d01c64b046f185e1004a37840fa80c3000e0a6400986a70df21c0489187550e72093431083230c5211fc20683ef0a26061405a40e380ea37ac04280e3000e00946f0829929ae01d46f580850022359c02f80c3017e37a42d3903f1bce00f486b40e38186001c0128de1053200446b394d700be1dc203ac0bf1bd2114c03680111ace001c0128de12582378c94585a700ea1a9c6f390f1007a1ab4a4b83d52a1237ba061c0bf1bd2564c6f680c31be6113496f40c3817e37a40368df3089a37ac886844325821ebc82c40bf8026030c05f80e301de132caae815e818700946f09587000e0a640088d6729ae004c71a83c91bde030c18181151142376208ac0c3004a0542061c0251bc2030c6f695870022359c003829904561c0439c811529ae37cc71a83bf1bce0f246f790e51bbe14946ee90490c52189208ac0251bc2561c00382990022359ca6b801301c603bc265815f060647fa077c115089603bc6f54115800e00946f0829929ae1fd46f940ef818637b422a80111ace03bc1df959d0bd211f2077c007004a039e6f082990022359ca6b84311be5038e00380251bc2004407140c3800e00942d740b9a29a37ca012c2ad004901d60aa94e919f9009603580251bda44346f580b900ea37a205cc0251bda01ac22980d7005639ec6f885bb23bd01d60128ded00d60f9422a88f501ae378c6f985e100ea11540088d670906567441f40759cf637c432085f110b5009601280111ace37c41ee80070c6e1174157864f14cd009600380251bd201d42d38df3017200446b380ef018502e60088d670d5a43b41344075804a37a400382af0022359c9718ddf0076030c35a8719056a37ca039c2970835009600880731acd001e0088d671bca001c6f88075017237b40128de100e716ec1db40259bca01d403681ef00e637ac046802480e7039c6ef81151bc6379403981ef00ea) (ReplayFast.packedGroup 6 0x270c85589bf101e26f44dc8797891211943cb4d2989e21cea671c4332441331619e8339133d11e623c864c997332e40e181c71d7932e69918eb899274d046c681c51afd31ae305858904a617ba612ca75012225da03bd5a10b7600c403b80c9046d2fee3a291ee86630cc4aa4407b80f6410a4bfc0670096540a3e7c33912fd04a622487ce82133e94733826b1f75037e01f80df04d604240cf812897d70d84153917b06b12f6e5ed81b897d306e40e08533218d2f6e70981968107020c14b90fa96ef04042414b5d89de41e43a783e096830fc42e24b1787ca2bd255dc2530b1208224d7c5dd272126062fc818913bd1a8639a87910d41251e0c18010927b118c31f49398bf610aa48cc493017e14143a987f706de130248bc4fb109d24263428944920303dc88848f788ca478a457c8af136d23d62fc85fb170923c62fc8a108c5b00bc00f81488c5718b474f862b1d4523be8c9932c91db060c245890125fd22be0938c3c914341dcaa7487d9f061e6433a838508be13e421585610342221a437c1cf262521ae33a8677140d216e523831914091dfe50889b5024e30ea1f1c77f05ed01be1c2845f07c6333c96d806f26352166337951c822f045c0af4805831e14aa28bc8051421133e33d848d0d12145c2674857980e0c545cc483f891a513ca7647f7825e04fc019470183861c0235bd1d10d6d0036075800c8feb175c8e247df8bae4aea3ecc3c32a810fde1fb952e8faf037ca6942738bfa09ca3e8c50929d51ee622491668f5f18149ee47ad8cd617023d5c61721291ea618783ec8f4703e4a0947718aca552a3adc26516811d6629d87d88eaf16042e04755858652b23a9c50529e10ace30892dc836706cc15947478c0e472a3a1c07f298d10b607a842c8e7b0b7458b473b8cf22fea20bc675082d1c5e33a87d08e2b18449ef41a38686068a389c52d27ed1c2e1a392428e0f18149c0470585ce50f2381c05721591c0606e953a800b0a1400243c9860a439c05b91a481df03bcab483c907820eec6e240ef81de1c041ea83cd1b951c067e183db1b8103be0778fc48dff19b414e42ad855a08ea37dc69522dd1be60a080be8deb2c7412546d78ab6145422e83e52abd1b4e29992888d8f18548f346c58c22479a35bd02f04b91ad63db846524ad1ac63a686d48d5b08c410446a787364212332c67524a5193ea6691b10985190629c92868c6304ec0bf4045808a1a22317c1832609189e29c90868c47048439d46218af2497230fc5dd2a6917d62b292468bd313dc89840ef81de3f6a2f2cb5d27c228422efcf170bbe2f6c18c8c248bbf0c4c18a8c928bab14c430983f7071610fa115c22b294d09e61a48091203e09e22e9c11705dd174691293868b6f062ca1a40e986220ab407445af8c1a167a2d6c14125d516ae02481748a4f0b7491e41898c0e06220ffc15b219a07fc67293d48a4b4f3c8ec4521891219ec97e44e789e6438226ec691230d121692693a088af115c4c0833712fd115e1a0833b135d11461a4834315e1112e1a4833d15c910c60368d5c885719d493c44119b8a10446e1442382463b8a20dc0370082010c6d043f186f60eba1f7c02d0062495466e43ed855a0d621dbc1bd00a206ea0dfc05700a606fa1cec1ed06f303241ac436d818a07b2089c11327650da62f28733064d0afe3089484813f4a4c04f42bba3e6087403942b5821e0642159c0f105530144056429d86f60eca14ac21d01771a7405d927b05fd09f625184a1206109d69c68aba84e32fa465c8cd884df316c5f5831316ed09a6304931c84cf00c49bb8260849b0fec8e4424b89f644c2124c7410d3d08d668d82fe845b0e449b8422ba9664762114c65d0cb2494a113c583075616fa0ffc057009a05ea0fac2dd217907ce30b829283df14d42b941678bfe2cea0aacaf50ab619742424151811a116406b40038006393c71882671c85045633b8f1481df55a41e88dcc81db17ec1f487a329d9039e2a5951101ad018e035806281c7124ca7c40bf8a0a498205dc38d072a12fc66240b98692180c93340b58c32172c31c40738c2a168a01ac60b04aa17ca012c21b028e0bfa009c0f5015500463498675260d001e30086190aee1c2a002c0f300a602bc81691248007000c7c8826f1ed1000e138826b1ec50006001830300e6378400094cf06d9000e000800300020014a678de2800b01cc6f080251bb200446b38005000e036400981ff00f2376c87380350076377c13d90a080f30ccc96c929f218e14ccab64073927a0002002c001000e03f4001ce851bc9000600380012b2a00946ec80110dad00060128dd9000603bc00180790d6a1c6435690ed004a37640e38ddb0002378400280bf1bca001c96480b5061202e46f480bb1bbe01cc6f181ff06664a7c061c0ed217101ce00380d92b1a01ca05dc0072592032406380c5002607dc0318de7122e1b5205cc007259200946ec81c71bb600446b383b724321b1205ac007000601e43568703004a37640e38ddb0002378400280bf1bca036406480111ace004c05c8de3016a434c6ef40b9a5b2077c95140b583e60922001c0011bc200140128dd9000e03640088d6700be435c001803b1ff2377c18180b4800b004c04180850102378c6f58ddb03fe0ccc94f90b9218e182c290869e800300946ec80051bbe07c400086ad21e2)))) (q (q (ReplayFast.packedGroup 6 0x1fc0708f371d360714aaa40c1809a410c06492e326fe169c07d9045120245c406094e301be3afc6fc8edb1dba05c4737859903423b5c43c87450da9037e026904301924b8c9bf80c129c6169c07d91710b32037c77d81239c063ba4070c41500860ee41b3873f0da9037e033804d2086032497180c503ee01ec9bf80c101be05c42cb85d90b32538c2dc80fb019624048b880e11d8a3804739835d0612542c6bf8ddd202a14442ab904f03ae496409140e18182013482180c925c64dfc06f863300ce013482180c925c603140fb807b26fe165c2cc942d0bb20304a7185b901f6032c8b883092a1635fc6ee8487202a14448279259024633a464e8cd119b2335433d83b906564dba06fd4e3009a410c06492e30b7207dc03d80fb01960314480917100ce3bfc77b8ec70c6605e44bf835d061202f488d843902463b9c1dc8c4b28163272060d04501823b640b58fb48183013482180c925c6019c06281f700f64dfc2dc91710182099489f809705e20b748598d7f01c2058c0b593a51d5a39747cc80df1e4503866fe826b1da5030601f804d208603ec06c890122e2538c7778ef11d8637f477681710c6639c4401835d21fa1b0201fc04d2086032497181f700f64dfc2dc8303208a24048b8803f1c26025c13280c1029a538c070414d829a0a6c72f8fe31ea248540b88eae829b3ed479c8e4902e23572070cef105363b62060c4eb208a00fc709804d2086032497181f700f64dfc2dc8097050245c41aa839f017b07dc026807b1202538c1848dfb02f100fe026904301924b8c9bf85b9007e030404b88c906d641147188e3502d602f2060c067009a07dc82180c925c6031403d937f0b7200fc89f82dd1afe42cc2cc80fb01b2411448091712a16405c04b88c906d6030414f829b1e2238e47c68f331f1206740c38878818302f40b890ae817b3f0414b8faa812f01340fb807b227e0b74850907f1bf61b9201fc0c1017a013482180c925c607dc03d937f0b4e0c0c07d9045120245c41328e45050200fc04b80e102a60d9435e8f5902e23a4c2cc81071e921ac40a646bda2e22404026904301f607dc03d830304ca0d9406492e30b72169c062904500ce1af40b88ca306ba0c246fd9147073e10e47e98deb06960ee462546bd8606166435e92150e223964358c6b10db11af60008ea917f61b521b2cfef1eaa39a40b892151d6d054e06080bd060613340a986d90e9a0e8c70783c10b323f3a070cfbd1e7e390c1e089c6812f00fc026904301924b8c0fb807b26fe02f42d3830301f6411414d8097099a34ac1e083bb0b323eba04bc29b007e013482180c925c607dc03d937f1c8a0a0413285b9060641144809171061203846ed8dfb012d03860269043018a07dc03380c925c601ec9bf8e450b72542c80a83091bba35fc14080fb019641148b885990bb214448279259012f0d541cf403f84ca02f404b829b01c2538c026904301924b8c03380c503ee01ec9bf85b9208a24048b88edd1d7e37e40b883092a1639bc6ee90150bb200fc0d085110aae2472070c0970536013482180c925c603140fb807b26fe39141408265018216e42d380fb208a24048b884eb29c63b6c4a383092a160f040bc897f1bf60d941b9839f02460ccc0704097a08a025ca718ede812f099406080bd120245c472894e31c9e013482180c925c603140fb807b26fe16e42d380fb01b224048b88efb1c060f04184950b02f225fc6fd836506e63bd409186bd012e3ba2728c16b02e23b247018e75007e06841ae92229c9f538c77f4e4584ca013482180c925c607dc03d8303208a24048b8944706d63914a718e349c8b391414f829b1e6638e47c7921502e23a52722ce43052e3eac7228f3502e2485474c4e439f82394479f8171242a3a8a71ad0451c6238d21b5c04d2086032497185b903ee01ec2d380fb01960314822806706d638c4a718e359daa0a5c76f4e31a08a0a7c14d94e31da10dae06080bd060613340a986d90e9a0e941d1836506d60f046728d7f08163fa414f8f9e9c27384c7db829f1f15384e14b829b1f3934ae69581528827396c7ea84131f8537fe04091189bf70234338837d12fd37ce291845924b137c66f68def001a3f4c20a8e6c9bdf3f2420a8e5e9bdb3d2420a8e249bd73f4c2078fea873f17b41cf4129811235fc15a40eb8892018404081c7021604a47fc80eb1e7137a618b89e49bcf0d7489c475d88d61d74312c449053618cc31243a19fbe0e847e74de589d24cb43378ddc9bc73f6c3198fb49bc30ac44ae4ddfa02a131a032c36700c9377657993fe9bb7393479e92151d41352e6a58f3e9bb32884525831715210196032844f224137363fb84c4823f064c08f4dc383324db24a3cedb1d7e156476e476f867a251a1cfd0b9051d03861cf80e101d637d21cfc6bd08ce1db43b7911f0dda0e7c3808ee11bfa025c7754d7f8ce21dce25184a100651b0e4b08979062e2592211c5792979048e09184231bfe105477946bd8d7a1b0c88f8773073e119c77785591d85359e0e2814c9abb485474e47019f6a3ce478d8e490ab21c026a6c4f109f62a22222c447089211147ec4d4b801a3eda69dcaaf13f60ac452b446b889218cc2354d2b889e4ae24e3d55b099a4ae24e2d34901aa2dda4dfd3872a9e168a403c807137e44dc4e249bf937e48fc4e349bfa612) (ReplayFast.packedGroup 6 0x3882041c183183d01de74381a103363812001c009000601dc582407b8bda503a032c1b904ba431a001c36f00ee0024033806500062d6c1d880cf01aa08f41008203116a0fba001c0650f46013c03b800900ce116c1b7807b075e124c282868f0106050409790bf0066022c0438e7b0516000c433888b062a21a2041c07b24c21a74997407b872e184c9974065809e410c1b7804f00ce03140658ce507620ebc11885bd1bb90026033804d03ee410c03d80c50192032c971800900ee16f4032836f19ca37741d74065818a019c21182dd06f608aa030c3bd2a7d010e822890106c500fe7e88fe107723fb2007d481024e0f8a006ca4514060c64534400983ee013403d904301924b8c2d380fb01b2032c0629045120245c4033937f0b7200fc2cc808309d6538c6f2800900860f040068123001e3b5c76085590eb9003e1e086d501c2447c6fc8df50eda1564235400d888e0f0400684cd0746447c3b6800f08ce37b423584671e6e105470d404381b2010c7628f55099a113c6bd81528087169c18180d906aa010c266955b0db21d34030844f2642442a030cfcf07760e82021c5a71df63804772807f077601940e186cf1d75003e2ab84eb001d0026033804d03ee01ec82180c5010613ac06492e326fe538c6f28599019600242ab800f8aaa440434685028013013482180fb00123f7c06492e326fe020c27585b9001e113405e8fd4801f019c026904301924b8c0fb807b26fe538c07d80091dda24047a581c522e2396c03f8061007e16e418180d90f423fe46ff86e7020e3c840e98eab03320c240944009809a410c06492e303ee01ec9bf808329c645c48228599007e0c0c07d80d91202003c6fe8e1f1cbe39247298061038a1564a6283cd08d61db43b491090f4200246b3400fa9c6003c778800f009a411482180c925c64dfc2cc942d0b2e0254021863329c63b6204ac90129c63b0a021c00f010601348b8904301924b8c9bf859901f6156402194e31dc1010e1e68415193a413c660400f810613ac02681f700f6411482180c925c6019c9bf85b90b3200fc18180d91202052c0078f511e723d042248633079a1054021846901d61dac78486bb012a0c240cc812902f1003e030807f010613ac026917103ee01ec822904301924b8c9bf85b90b3200fc18180d9120207142ac814d001e37c46a58fc91d5e010c651835d1bce4ce408586e90dce3c9435d87a1012a370c222400fa2e2013482180d903ee01ec181803f208a0324971937f0b3205340418559038a018403f84491ff237fc3d086cb020a003c35c86e70ed21c248c693390332025c7528e9d079a11aa04bc04d208a410c06492e326fe16e42cc80c1012e09948f7835d1f59030604184eb009a45c40fb9045208603249718067018a4dfc2cc80c104464e1c1c394a08183020c275804d20860324971806703ee01ec9bf85b9208a24048b882dd025202f478987011e3e09ac1f54083807e013482180c925c64dfc2dc80fb01b2411448091710182018404180df030e05c472e8fb51e9a3f8c03f81c506ba378c22490ff04ca09ac04b8f98830f037c04180c1009a45c40fb807b208a410c06492e326fe166401f830301f60364480942d030e387c72f8e4900020714a628633020e217c7fc418781be020c060803f009a410c06492e303ee01ec9bf85b906060364480807f03ae3a3c7a8810708923fe40e381871e11075e06f808301820184026917103ee01ec822904301924b8c9bf85b90b3200fc18180d9038a05347578ea51d3a112420a80430d46099413580971d2d05360e2807f020e23a47fc84491bdd037e04180c1009a410c06492e303ee01ec9bf85b9060603ec822890122e23ecc72d8fdb1e9605c4755921504ca09ac04b8f968107013482180c925c603140fb807b26fe45c4480904501b203ec18185b9007e1664060808301be169c0a68e4b1caa3884734800106ce0714227835d020e1c446ff8ff922721b6470880850aae1d3473083a5099638ea0a6c04d2086032497180c503ee01ec9bf91711202411406c80fb060616e401f85990182020c06f85d900fe05347488f55020e113c7fc81c702a7061c785414d80fe07dc026807b0606410c07d80d9208a07140a68fbd1d3e113caaa414d80fe052c480817903ee013403d8303208603ec06c80cb018a45c4033814d089e0d94132826b012e3e9a0a6c1c500c2442c3d084cb0dce0d7499c85570a2215542978dde81bf01840b88fb91fde3d4c732897f1946113c1ae81c500fe1e846ff86e71e5207440cc936d23f60e02041c4470182018401f804d2086032497181f700f6169c06c9045120245c410580df029a054c1dc86d50e921d2c88f90630dda1c643ca876d03ae05c47368e231a6a34dc1ae86330f7207140e882b7010602e20ebc5a70606000438886251c49054e0a681f722e2013403d8901208a410c06c80c925c6169c01f80c101be0c0c72b8e591c3a05c4319942d10be054a0a6c1f722e2013403d8901208a410c06c80c925c6169c01f80c101be111c9bf85b9060601fc070814d02e2054c74681071ff2071c7838187aa160d544a14153888e01840e286cd1ff21ce408386251d51053622380611fa63d140e28d3c81bf037c0b88fc11e7a39347d881c500fe0ee403240df8606037c0008e1b1c8e1ac438840df888e)) (q (ReplayFast.packedGroup 6 0x532a39ec01728b11ce600b941c83d7005c0f5472b802e529a38cc01719311c4600b93e88e13005c7b04701802e1cf2098c0170261149e00b8526869b005c1a64133802e04ca376c0171a3511b600b846c8dd3005c67241e1802e078236cc01728151b5600b948c8d9f005c92a46cd802e4b02365c01725351b0600b91588d7b005c91346bb802e420a10ac01704291ae600b90308d63005c81940d7802e035a019c01700651a8e00b90148d1f0c64496463b8b0e2bca31cd16514c918ce24484f10f91093630783fb049a0aac10340b1a71602c4079864c8c4b0cdc19e89b88b7b0fec90645ab85ba0fc22acc66d05c2420499944cf8b025032266c33b06722ada235c61701520a42234c2ab040e37cca684281a3920a04999446786764d32135c26b0c92113e00b91b688934dbc8468514888f005ca0e94591805108e016863a88230e5448884c6852f1a4453283a5052d0ea62ee8746874b181ca8286e4874717744484365802e45e215bc50524ed0a5e3498a5e8503161c3d3426b8c0a192a0a7d0592a71048e299948e820f14c48bb40fd8c26413a069c693205101be1c490c280db03f40a7406b882235c2034c3bf1ef1005e135801680cf15dc3dd4023a59a1a2200bc86300da171c0118851002e212427a867b0d121f6c3bb828100ce048414b814108cd019e4318023002e01a403381070a2205ea011c06d0b8e218c00b844f02420e9427583a9109214844214017888e108c421883d10a2005c431806d0b8e13ec01186890fb61ddc3f1879f0fc21d44034806f2312034c994884106ca048442790951099008e8c4867d0cf201aa00bc42301a60a0403480670046005c091814903af0d840ba412390a2218c27d806d0b8e0a04034806703b605d409081230cba1a243ed87770891048e03685c710c613ec254877d0fc61a2433e893f0501034632c866125f9031e244866480db218c15b81d706520adc09183a510a2034c03380d1018e01b442184fb059a491c41e87c721e610a49f24329843a185469042b787460ca42838851107a0adc0908364856f0ca4282846907460adc421882b0ffa11ac82e8831067a23b42a7884c88d70ca428280d308d2141c421885109d603440638069043a0b3485b860d10aa173485d87db0fc21f8c3bb87510f3e245c037884d212a2102194c4eb08d20e8c14082b708d6113c1d48121069e210c424882b0ffa20c414b848905b60cf434a87750cca1cb42fb83290d3e060c296884c88d714440a0810688d30a04233c351104a0c5441544498a9e0a041a889171176226a0ebc3a5050201a4033947f084621b2069c28103ae117406980c710c611a4428883d09064c349f284ff0d3e0d8c21481c90ac21e6c3ee90bb285a215214dc6132035075e0eb83a903ae108c431829b03ae041e41e806700d205d40e4817b09d60a0484d867310a221b418082fd020e19bc34a87fd067a08744108f6724d6210214dc1d70846075c0a0886c83af01b4033886308ce0484224829b08d22144288883d01de1f1c1c185990b8e210c96d877710da47643ed81d688d34c041404449907a119c234806d00d2019c22480ef0f8e166417d866f09d11126140844908cd11a61408023002e11340a44467907a0a040338069089e05ec288885110c60d441b2c06700d205d40e4817b09d620ac18a882528fa119c89785c706c9119e89793c30cfa01ae03588c0889f0a04034806703d205d2226c1db06c511260b78362888f141c1d2406b80da01ac32a44458bba1672211c505261d075e0eb868887df0cf447643eb877e3d2a15bc28100d2019c0ed82b68753142c1d2c28100d2019c0f4817c87470d4414043a1a53a53ca1cfc5410d3d0dae297927286cf144c20141f3815207ca1b2d35510a90cae3489334856f04e40ba429f828a3254a724297909222c442142818502462414b429b853613f427b8922853723fc27888fa852f20dc14b826b10c50a5e18b882a8503209441b949304d71a34287885c847b17e430c8638845716042e24203934a0c544c9420193120d1c56241d78cf619f445b41c5830651da0a6c33b067a262a082c14d212e0b8c337810502820c040e284c700b64bac01941c5838a048c84b866d0d3a12e42ce412982523754a448fdc83a719e433e8a26838b05340918505212e203c171866d0cde050485783012132434c08b81870b32131c34e836306a6079406b956b0bba40c41d485c4833705049364187a08a2fac0ba4153858207941b1414d828242bc84c8818824705048578301213221d409180c5004244440bd412382820c0484b866f098a016c1718105299104761558858820f050484c8833020e4a6c28588c4820f425c33781410246131c297869d098a1414275937129ca041c84c8833101e0b8c33681050602088490d859d016604742e3814d147228dc33d86890fb61e2c336866f099e401c1cc83e50701053661a8c39136e30fc6218ae50896117c34980910c06053469984e6829b11ec323905106c504a646887d91b9d048e0a0830100b64264419909705c604141c6811d906200ca085d2a90b55041e84c8a3a820b0b8484b40eb8c260e3c29d935a81c30474998400f868e003a06fc53d0991030e2ff872a818315fc0fb859e817b05442f6409781860a2a03bc07712a5025604a819f033a3a4204ac0010336) (q (ReplayFast.packedGroup 6 0x6ec5e381810229003e00783150cce308456d89ad0bfa24b24c1c383070a54d45fc8315170902f605e8983068a264a660d36f175108061008d3506922672007c315001e26b2659c091024e000264eca2b062a3062330c661094d309e1a4834313d12cce979842b0912049c59943e3868e0f8a601c52d10092d0673d874895fb0d241a2898e8ee30cf419d895c8c6f018c31b45af8b5e206231bc68504dd0d361a685af83ca1b62099c38d0265113e2bc8e7b0b8e32742ce406380c639ec2d7844f15fa0b7410c82210d462c6466740e786ae14d428580e68c67164c5a045af80c6171c69583951982333c3068c270b5d012602481c084e30e2ca9a4063889e018c667426b81e60aa2031cafd0b8e018c135854b0b564dfa031c44f00c6333a0a7d2f119a9018e13585c700c6181c0a7406395fa171ca7e844f00c62c3473d835105960b7458c868504d6051c339851119de498c23d91d904fa166c138835706aa48cc67a87711f2a3e3c7d187ef079e18dc65986331505018e57e82dd0b8e15e41358e7b0d0a184ca9a8511185a4cbc6018062829f053c9064d3d867228ba47ac8f51421335e0298057038131b69798896985b15e42e04afd889e34f460c49c792ca28bc0c18a4c889f183473d85c70c92113c32549a598da280a44dc4931cf615e43828cbd2286226a3b8c341066e279a293c6950d2230b2135c15b138e1dc4667860d0b8e35ec4d28e7b0b26149c65e82e704d5271e3b88ccf0b8e35d42d747718ee239ec2bc8749197a30644e391d8918319b4074427188f61a4c66b82711ac1057624f815c8ee31dc42e38d4b15f91dc66a58ccf1afe0bc42e38dc319ba41dc1358d670b5d09ae1ab855304d639ec02d82230ed64a2446086c105ca21643b883869b87352c6678e7b06ae18342e389470c9135fe6a58ccf1af7171c98c8d758afe359e33692389137226c387c38d0e1d226e2bc85c7160a1674a7f889a9abb0e3ca9a4d4d8d222aaa6a5ce7b0e9234f618c835119dd34d61788345040134ae73d85c70b421694335857d0afe1a743d184c695fb14144858afd0d3a4fd268dc36f0fed32663518c9899eb33d42e789eb14ca09145184cf5a22e27e2677ca450b9e2952087c10f20e5339630a944c8b9329542e48a5099b3283c19c8a3c99ab08dc152828c99a3404c4fc4ccf999e1a146444ccf8b9e173455341479a9a051a660c5791cf6171c5828c9d872a0e34a3088c4913739ec2e3859d0d3a226a387c579072a2312139c2730e1e1dea64cc7a3286d31ce33985cd13ea25cc4448a7098db17345074aef8af632f24e0caef0692270261cd443046d309e73d85c715be055c3a54c1f825633ba03ac07518e613c46364c0382ae0c440048bfb994605ea5f5c1cf199d2d06257867095fb124c8c994ee95db4fc414740b993d6259c05c8a5895bf19b44d24add9cf6171c2d2859f072a1d2a55bc4b90d3d0b3e33682ce939739ec2e389ca947339ec2e3874b0ed64c624e6c1210855272e019874b07164c624e3c6b90afa149a167c2cf0b3d24060bd890102f126c62e39464934b0c4406091f89313251c942497f9cf6171c9fa838f01d616742bf87a281c7141407149538afa23ba4a3c47708de035a49fc5cd153915ce06581ec81bf14d409d81dd0a16037c2b9933b19ea0702135ce7b0b8e1814135492d868e049c332492386322e6a460ce7b0b8e1844360865088af115c460833d06922b72057c01b015d247622c8916840f081c2f8491982f205f4025903891f723ec1a2833913cd07be28581e903dd245e24a852f11ff2014087852a91f727fc19d89e291d301540e048d1892a19c2462c6a30e99125e0b48310828f29e427a8a7c826b051c09a43918a760e4426184c107121e8a1c8c53b092e1a8c3d18391099123061a1845691771c6409b8174916f006c0518be891371c0c263486f868621ba318c1dd0c6121e63018278826b04d401944d18306134243bc2e927f90f8e244812707c612a210ac2dd215e085417d4875948a0c5c50d486d89120d243324869822619c224ec49d0ed9219e231888890c7183c84a485f880217b242ec14110ed19060f188a50c81200e40189ca832f14e40ee920b037645c40cb817688d30b6c122846890874b9c13044cd908613345a147f386f61fca140c60505012156163909290a3505c55b47b3848a1eca234c3e9091a060c9df851a850311a4140484d8d3a0a4a347c141215d18964d88625184d105606481ec84df1a3c137440f8aa6035a035c06b1ba2103c20a8d7490930d44a9e873890870ce41a28ade83c3152c1a981e090830b44145483d827614f40ee850b038215cc67a80de8d1f1a3c5e5831516a520de3748310906302a4657482b851a0a4407982d0904b19ac3378b4090431bb417e48198aa61ce2401c9d109e2273205ec34706922ada00bc01701791ff600b8dde8fef005c6f247d9802e35fa3b9c0170ee51f2600b8ddc8f77005c6e64105802e04123dcc01712311c0e00b87028f47005c3fb41ff802e07fa320c0170c810a5600b8294846b005c11a427d802e09f215dc0170575054600b81508227005c0894795802e2bb23b6c01715f902ee00b80ba890b005c24240e7802e039a3b5c017228d1da600b949a8ebb005cab5474d802e3e823a5c01723e51d2600b944a8e8b005ca00473f802e) (ReplayFast.packedGroup 6 0xaee0788434852b205414a4143902a0aea033c67f00cd04c60988142936b2b4c60684612019261e4c38349067626d24c3cae1067a261a575c579116926f64d183491595114622889c293772eec19e89a2930b2bac1a489bc923b24744dd834915d124761a083431309245e3368b290dd9101648b891d080912de338911b096e51125a0d00322612cce007913096530eac2e24b1f890610e2196d08b06591d666209130845b050464a9436826b19bc3ac82e1026a08b43764b059f5245a47c34afb8a8a31023b8c77112c60d244f34aeda4220d1419f89e881c31a743388ca301c12b2612e85cc958b1a445144ab58d2a1a445e24ab382821402169c28505a52a960f492d6931f19f45104201840225ec19d898e93972a944e58c00954b13ec27a8bfc94ff049c4584a7389f613c45cc4a718bf2484a51fc17f021a05f24e5c4f1180d253e6a0894e8437086c09e926e8db3154c36c49b1856a41ca4bac97513ee024453949ad9cf2381c73f8f0284f309e450b49a58d2a1a4451f46d99032077c36c47b18cf21ec243fc48b10fd257661389650682257249fc93f062a2d7a49fcbd706322ce2428c347068a25723d9c33125260bf23adc75b06760ce4558475b95920d14594414385f60c040a186ec8c7318e41a08337159118e65dd833b15951736ab0875b27722ad20f6c1ed02f909e618b8a2e84030d2419e8ab2817b0c544f1400f817a003c66740bd84f24ebc13c80bd0402003c49f825d248e14cc8da867314b2299453189eb146218e4122833b26b910ee16d87b284f3080442880bd127e1b2c339896714b227ac30682970b8e3484105843b04f1080605e893f0b9a2144923853d0a7214cc007820114fd24fe2e383288f6319ec33e8c088b9b1ec42e680bd001e018c5138317020a29423d8c851127e17340078a7f13ea29c43d88aa5134a0e14348860328364bcc54a84890a862a2a49fc8510b9a003c53f893f13ea25cc5388aa5134a180c56d49a593ea0d244b948518c1e02f473d85c71a42088410c89cb005e1caa3d8c3d907a61734552869118e5080e30a82028d0f05644a944cd95da0a32101c1f30526028c9f942018b9a24fc5528a7117ce2a5205ec00f134a003c4d680630b9a1ec2007c0bd001e171ca7e40bd8d0a018c05e820104dd02f6100800f136226b460c40b981e20a3a007c00f040202e2007c00f020a080c05e883d001d080e57d80bd04022d0433382970ce609742668686817b003c0828ac5040202f457d80631682199c14b86730fd21cb41a78545017a0c54428820314222d0c5b68aff85b609140c1832c958b08045a080bd15f6199c14b86730d0f1fac3cf85c7001e08045a08ac50d0e0c545ec8b750ec22d9a57dc20100c6286a4ecc91724ed1b2e3658afb0bf62bfa365c5fd0c06326a2e7c617237d08062e78b4113b2003c1008e7b0d952b162bc8d5c84032d042e780630b8e0804a7e8c9c840308045a085cf13b3018c5714201869e08024e6c38d05c204d2100cb410b9e2b142e3800f0af23574339820107a613dc1ec84ff1a1a2c7c66f909d11122762100c00f020a2d042e3800f0af235742e780630216080460e831517b108061008ac5161a19cc3db8799139a0c54a198b84821714f484e813b03b6070408581ba939b50cc5fc488d9cee22346e083cf1b9521a607a93f080df1414249853b00de1e8c05f46f787d218de12280911c79003e5a0800f0b8e53f460c89ad00c6173c18a8a2a801f003c52d800f1682173c541400f8c6e003c05cc06310e9003e31b800f1682018c05c88690a721bdc15382cd01e63902434ca1b14ca27ac339825d1d1628c205ccb410c6e199c14b8673139a082c4f5896701720a6c52c8279055e4c0205cc637160a003c4e689670ce60a5c4f582210432082c5a085790d0a39ec2e38a6109f61cac13880b914b202cc23d8cf50122118c16f90a71cca21a428849cd939a003a582cb4114ce18de5a080630b9e18dc5714b018a8a431a571cffd14a918de31b800f09fa173c5a08ca9043227e45808a4106762b8a580caab05be475ca1a8a750302062c1c2901915312b8e5a080630b9e32a46a685c705e22c042bc86731cf61fbc3bc813104e2434c53a94a517c62a3a31bcb410b9e2b8c31b49cd8b8e2c1473d82fb060201642188d848c6f171c5a0800f05e2173c58089cd0af219cc73d8637041608641108d4d12ee27e4395930104e20abc13c8a748c6f171c5a082f10b9e2c0427e8636960317dc808932e939b173c0078b41139a2b8e4bb834913f1273627e85cf168215e473d85c70c6e08641108d4d154225dc43e8a7504e21caa31bcb05070641741808ac51399003e0078637001e2d0403186850b9e177a562c6950d22311a007c6871682306400789ad80c6260e18a8a1a822b0e0c582400f9682173c0078115158a0cec1a78b4e822b0d1419c834f15c5003e0078b411831003e00785cf168215e403185c7062a260c61086910229003e2e78b4100c6171c2bc800f14222b1434885fd13064bcca0d84891752153c5cf400f8af2003c105932f0bee26b2007c3151306003c3488c20935b2c1499783830c260c5461089ad16021a442a48b32960330844d68bf9183a2b6e348887c8ccf199c66485fd1601199e2fc860115fd045618a8c2115b6076c2fe941b182e14cc21581212616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a14339850b0a6a0adc48e8b73026a066c42e8ab302822d3c97584c90812206c2ef87b70f8622f48988dd909ee21d245ec67b0f622f845f786f51369177e5e88bcd13462b2c5e58c5d17a510662fc8b5e856f42745ac426f91964d6492e812f027e1d2a012c025032e1a145b9813517ca09bc0128b730286065c15b800f0832129e2fe89e48833050c34886732262197432f86650242429c4f281cd04f109be0128b73026a22f2116c22d27cd00960cb8685004a2f9413742758d0a2f92137c419004a065c348800f0ce609bc5a787eb22621df432e827518022fcc2ef84a684eb065c01284190d2209bc5a782750bbe287245ec197143d177e0cb8a1f070a286a137c00f032e009420c826f0d22087490d8301070604842ef8c0112722fca2efd21b07061a440cb82750bf6287213ac197001e194c50f426f8d221a1413a8b5527de17ec329838504dd10660cb8b73056f0adc2a192510c710ade61582b6804b065c00780250bbe05040cd829f21322d3c45e84eb24ee24fc4d58bf315ae30445e183e90306091420c493f89fe21d245ec197001e00942ef819b169e0504348913110161414934838d072a0bf441786ec901719ec3428dd88bbf1a44342827516aa17ec40586730fde1f7434288bd127e1bd412185de804b065c342891d02760adc0128ba0923b150c0cd8bbb16560d1c4d14639934226ea2a1c97d13790ade12e8638826b232c0a08134832f0c5c0cb8a52845b087c3fe4197862e065c15b891d045a2dcc3b1800f0a860a6c57b86910cfa1a143618a4f1492309c125454396e6065c48e822d056e1d8c348867d001e1a1492486c3149e29244f48c27173d065e5b9822d027242a44c285070a86065a4c2c91d056e2dcc8da8af7045a42a43b186910cfa003c5ec491d856e2dcc0a1c815043a08d409e812d02860e2c6064235843a185c17f82350cda51c211ac21d102a0bfc11a866d24991d8e29d86f888a30764ab642eb8a0a124c86142b7845a152418b82eb0d0a328448e8ae9136608b417584510ec6270c57886910d0a19cc34d82750e6e050484c82b715fd1d8e57484eb0d2219cc27f83150fa61d8c5a98141056e49a41c18ae71371114618b84571322114427d9099130926ce18b82eb045a4274629491d862e247417586850336328248ec2eb0d0a09d4405c4ff04dd0bae18b822d0d2219f400789b315d2327464a880b226219f4007891d08ae261434487db0eee1e2c4e082eb0c1a31ca4e0c45705be49d41109073030234544e0818d19931ae4410c74b15e5202e64a8c9d136608b428281410df214bc934880b071a0e544104c9d93662ba411686910cfa003c12e909d17b132564d98ae90cfa003c5648ab98d2244c24d9cb7303362ae433e800f0ce61a244d987da957330ac1168c950d0a1b4c13a8b5515722f9c1374c9ba3761b04a8780d6992b42749f6422d862e08b263ec1dd0272482c0dd92a92a250bae93a926f024204f409684ad0e9643e210dc21d102a086c937812d02860e2c01987ab05d5319e171815f12012dee2bc87d896d70e3c10c82210ff92d9e5b384fd09ee2e225b3cb6b09e22da25abcb7b09ee2d9a539d17123ee0a4a14aca73171213d45c6422d8d2219f400786850ce62d5c14a822d16e6319c52a8dd90d8629242fc84f10d1244c43ed89b3184d31ce4b28af70d2229246138f8298cf142c42e8535028200949c192eb099219bc24c838f10161ae417f4c5d89ee398a5a0c8cb2a520e42116c22d052a2e7433e800f0d0a1a243ed877710ea37645248be32492291a116c22d16e52b9e5738c5118960fa49fd4883a7ea3262116c22d0529202e93a880a852b2d5c33e800f16e60a547ff86730d121f6c44189b38eee205410e921b20ba0bec180838305c60b84090813d006612b41c589b32a62317214acb7316ae1a4433e800f02824264012829508ae2d02438c38f06d50a5601285fd15d221c409a4025852a205410e802524e24bac1ca86ec85d70bac1288c61856a0cd25abcb5703ba14e45b98c47827207040dd92a922791b3e13886b90d9d3066309932b29cd2d6629c81dd0276142c6304b578d2219f40078685183201d452786890fb61ddc5ac8b571492092c2fe8ba1060208744f44b598cfa3064348868516b22e84615c13924d92d6634c800f04ba2f625abc12102720c545ab929716b1307624a90a498331a1414f8ba0826b04d417e4c0d8dda0bea604d32b0b49301e10c82fa97b3293c52489e9145e0cec125493b83e601b4235429f853e24ec1c6813097af0a449de829291071a443398965110627a25e3c38d0dd90b1630880c9058a2f1642c828c97770d0c19f898c95ef17f42fc8af695d317f42fd8ae8973f17f4125423d88ca08f25ccc5fb18cd2bfe63e8aff18552d7e2fd8bf8969f17f42fd8ace93430d0c19b89a092fb0d0c1a0897c910717f4a9340c38c32030a012c883028601cc336802495932b244c849538af2254a42ac60f10a91a9633b86a48c63142c3184849869e2122594c4f520f51b3e13886ce95fb0cec57e497f8c2625fa570c58528c11fd601d93788fbf1a4450846f58fea1d22197c7df0e9109c62be8270823b0cbc08e41178616045a317c6950c5d194e27d86f489cf1a4c27342298ca608a2380d42d2ae1178e2fc85e2882f0e1420b44358cd61c0205ac5f90169) (ReplayFast.packedGroup 6 0x17e110800b0d0a14440f48af1025a087498082a7059a03143a586b902020364065816505f2048483891250aae13ac10c800f06b60bc42cc8597209e0d442d5869f0a5a1c4c3a0921f0702121c0b6805f00d62fb45678bbd17f20cec31c416d8cfa2c3400786910ee244c202fc05f01bb2f7c5f092fc80bf0c6c39486b300be2d8ca8c8afe80bf1ca435987270dd61c8c368933921ea3d0ca8c8f0a80170ee418082fb0cda41748ec805f00161a4409e83290b42348449c80150862184c40d816d05f641743378843060203740e481e902de140c23d87c713a233346558cc3193e112c33a86de81bb0d8c17d82e123b244cc06e43b98416017c00583290772170c98082af069e2abc4fd8aa9000e290a2e1c05f06520ee498082a7059a031402181e915e204b4110874b05f208641a890d106610ee6021800b0a22140c49c805f06521a441dc81c90b4f2abc542897914d227ec551867506924dd21dcc22104320ca41ad82f1147e05f483892d706060c3c1dc8f5b155e29a44e08b0486fb0d4496b43318b56170a190cdd7238639aa08bc45316ed03761ad82f106421ca435987270dd60bec82e91d9015a155c3d9811701ba2d7c8e1803b1c0a389c71491511bed02b628892d680bf017c056804b8602012c0b6c16d2986410a056c04300bf002c198837d05f60b84337830120ba47643488939027a017c55285030b4e186c2ca80ad002a210c395838b103638bc581898b16262c845878ae5067a21f2056c301027a41740a18ce5051a02b4064951c8c3717742bc92b30e0230644218e2f16062c4c5908bd5161d169e19891d900be15a61b092d680bf0d6c1988301027a002c2ee837d05f60b84337905d23b215e4178851102ca05bc980829b22660a9c3d9811d2a5601ec166801501961514203805f0862542a02fc0d90e8617742d38569155e017c534456980d629da1bec2fb05c20c0482e91d9027a0df4552847b083730640a1838b002a1caa1bec5690a210cc6198800b043a51442ee86912602140c288837d0442086410e85990836186c30ec2fd02f60b8c0af461b82420be409685ab01de32d44e88cab10da2c0a2d5c37b20b60fc220dd0af05ba2c64090812d090e0d2c1dc80ef13a232ac4be8c3487730b742d5837b20b50df698089ba8663002c2cb83510d3e0d8496b82398ac61442020c21d102e2b9c06a829b16ed002e020800b0d15084610c87688083010c5ac400b86fa176417d811d05f60cc408b91d920ba123c17082390cda0b54180868d06b60bc409e816f0e560d8c153807b059a03cc08092a5001627ac52d927d1461002e00581d506e222341dc81f106421c9439186f10da208440208b4e877336946d485e11b3d07565e8831d083607540f882110de60c820eacda31b4e0ee46d0400b83aa0c8401b803b0e4637dc714800b1c4d0f260ea803700762d5218ecbd31b65017e02f803b16bd017e02f8e331d9e3c3c7af841b0791017e30d861d00be2f3465c405f80be1e845ec872307a2202418e4bd99d9a43dc7ae437d8bb20df25e9cdad077236ba5e6c3210e525172578c2fd022e05d23fcc3210ff22bc25e5c45b2a150df65e6868d0432088410e82a7059a0314395802f102e0d8489293090b2e16342cc837c9367449498482210b2e086410e858d0b320d8415382cd102e0314065872b179600bc1bec91d02be1a7c0ba82f9136619c42a0837d087101a603483d1078a3dda034c0691efd00e601c803700012f466b88d77077235ca5e6c363043247e45e6868d05ba125a5e6c363135605bc3464bcb936a0ed407749ab86c6429c24789ab0d192eee6dd83b91b7926ae9528353135522366d58db0825322340944b5f86421c8c39490f10d664de403891c3016e38546fa93971c2d2cae1e88aff877e3bb20eac3210e521acc9bc91c31655037664983210e461b4457f8b4f01ba075202cc05900b60c025acc68d02e20c0201ec03d1cad2d5601e8e2a969f35a46b791991ad52cae71083c51c3d2bfe6c08d952332363257bc4650d2d2bc690e91c3235e0002574c885267d2b9e08091ec95973f947eb85e11f352ae61c7847a956719b41c049c394ee0fa454d49c18b962aa24ded30106a22a9482280f9060204f4821407ba436185410e814305824a241cb837119c6337482e807a937711544da49b988be33a24dacb7727360d8a3fdc5c52a1643443fd49b3843216343ec46978d2e18fa4d5c16f03ca0bf418081510cde19b417193d70d71268e22d83af00561ce24d0c48912f9261609081051a0a25f41a78c4892fb1a5419e8664927f24fc6588ca709da32fa49fc93f24ca13bc685493fa21e33ea49cd4510286504248ed1d9215e22f616e821902ca47e4188485d877e3c82405c38516b91f0e1cd8b5c8c731a442fc82288bbf1d2c37488b488174d64465838f0a76184c97593c500a61ff4a9480ab019603d4205907c8a870b941fb86e8895719e433d8c74845308a489844a78cf613d489841979a7a2802012c197145200942a481970956129c3e185431016003c3428dd910ea13dc55c44ab96e6202c3e185df004a1a440cb800f0ce608740a1921b06020bec82e838319ba41dc090813d0cde18e43848c0310ba10643f591310efa2e442558bfd09ee2f7a42ec2c5015a1c523e1cb73004a077429c8c468bbf00943488197001e)) (q (ReplayFast.packedGroup 6 0xdc1ef83d307b237121e7d0f3110a4d2c57443c994d2298c52c8a670ee21cea198c9c1155d06767068d6d077e382c0008331033a39f21e2c7f1093a00ca1dcd28b0dc90df61e883c51f590cc674683bf1d1d0c8601b832107aa0f346ea43219b920f6c7e6431d87a2217218dc5dd0b3d0c16307869f08521932124c24908be119453a424995421184537400b860a09240058301208a1132182c13900150ae622989b4806f00dc15c83cf07a2375a15ccdd307ae3fb2139cccd193e118c66142498016076c09c8af083533f4487981a91bad002e082800a847352e4464422986a60b32106c305030f2d8c595818683ef49d400a41d5a24a44aa0e3c4c10d3a168a0c3d3531b0d04962cd869e82331774194403d8a7610fa005c03d060204f417d82e105c6002c0c487090dc9040608c888081fb0a5c4b38a5b13d6296406ec67510f102b682c86e4807b0d3c01e800b0652086484087470c0e15ec8ba93ad1121012e2f785f1011a0d9201ec00b043208742c68597210217ba01bcfd11f960f746e3400b80be002c01b803d06c21834325403d86fa002c1b1803d006e012c03dc60d0c91012e322936a807b00dc3458510806f017c2e3800b01ba00dc17d8301024204f401e930106c6140c28881e5023a1d540558e2f13f627c429089ee807b00dc8ec82fb05c6057c01e836102f900f600586430d3e037411c403781ba03f49808511006e42bc30e4037806e0d3c3d940378016037407e93010a22140c1b18101043a166483890d502c20be409085c720e626943b8803714ca27ac52d8a690bfa08a201bc35b287e18a4178803706f640d201bc0ad006e362c182807a806f480c14c804b006e00f2080c1f70bae47e207ec00b024a03f485790a705fa0b8c0c340fd8016190c06e812d01fa0d84080816525ae0d2c3d941b38ce215f438140fd85f2002c161907301fa0484157820b01ba29944f58a5d14b628c45348273116105b648688f9119e21cc4068e09120903f6005812d0c8603741a8815f01fa0d84080c17d0492144207ec00b058603f41a882f920e6548c22d86ba81fb002c32380dd0b3203bc2888563248d03762ed800a815b02b46da404b81ca0ae487480708017002c0258043001501ae5d68d1325563412034c069063901063d891308017010400580fd020226f449f806b23b20c0496b812103ca071c82e91d9002a0bec336866f0bba2f2c39c406b8082002c03583510c3a0be402b812d0432037453285ab0f8d01ae020810101fa177410c82210b1a165c2cc835125ae0794055861d05f20d3c4dd90d30d3e0054035410180821a3207ec21d02010106275800b00824764180905d024203f41c1816d130e071c0d98297194e199c21541c78d162ab45408a29151a003c33e94748367010417d8301027a41748ec816d002a03f4218866d0cde06cca8585dc8367171c07e804105f60c0409e905d23b205b400a82e10e560e0c0b784eb0016143c1b182af0366176458681d515ee30846888d03038e34920eaccfb1a16306c68f81c78d061a9a0b6c04102030bec170866d20ba05b207ec0410602048482e84eb001603f40e38101139e32c46538667134230ca080c04120ba002c07e898723b213ac2e381010a224cac2fb8a290a8a3104a3c89df1a0a31244768d1c820303f4020830102de0bec33791d906b60bc43428363054e541c166810101e6176495283c903a903f602082fb0cda01ca020c041043a086407e8511260207a41538af1059a0be409680c50ed503f63458599008313ac005804101fa1a140078511260207a41538af102420be410e82cd019604041068cb10a42329a106c3f1025103f6275800b043a03f44ef8d131a0a1444a28848903d2261457840fd8d160106275800b0b8e083434285112436165c98081e9224a01048388af101fa0be40968b0d06a21a7c389852d130e3104a3c8a28841b002c532800b043a083469389df1a0a14445929301224a010407e8ce708c20e140488e54841b165c9a889b3123a0d8c0b789aa830f057c0c341c79c3216820d4c3d1206a3fb20b6c0730c2a1a7ca0780550866338ca9591e101922f12056cf7b077e3e02035c7d90a8210e482c85c480bf010c025400b8016012c021800b80d6017c180812120ba4764005800f0d0a0bc40d480ad154a13ac194831b02d906a61ad81e902de06a40b085031e5a3bf46eb8f73038e0d847df820d11b23ea4a5c8f868367184c1c591b880d7017c17d806b06c2002c342830103ca19b433785dd17960c6c0d98ce510910c6e180813d05f60b8482e91d9083501ee18d91690e46360c35f8d8e80d7017c17d8301027a41748ec800b00d64c04336829b00f62a94275812102db003c3b8816d145618e450f406ba3b21a14056405f8016003c342821d0442017c035837d03ca07a405585031cd60d6c1b090711f7e3ea43eb90e90641037623d92f70d9d01ae03581e506a2002c34285dd0b1a434c4d185c480d70df402fc22104320874005800f0d0a13ac288930103d20a9c5789071059a0be409680c501961ae43a5805f0d9e0d448688331076a01ac2cd83710d3e2b2c389816d144e286c1cd8a2080d7087400586850a224c0415382cd0196086411084eb03d22bc417c812d020203143a5805f0d9e0d448688331076a0484094834f001e19c4243816d01b9) (q (ReplayFast.packedGroup 6 0x2a6c5428979145a23b452144df955a2a145168a43048a19d426f4007955a2aa44fd8a431a76001a30dc50316123062304c5c70e8e003a225c44b161e17fc59345e18c0217fc4f645c386a64b422dfc57b05020f761ee93330e0e4b42237c46f13920cf461745ab86fa0d741e145a78ad62c040dd452d8c020f021bed11d06fa2eea052c6090a7e19b417181090bda02941fd8cae88e714b42378473185d14b608b87ef0a5a1faa239c4731391163e27c842a8b07250449a80fd018d15361b285a28a5b1de43c8852d0a9a27544eb929713b515362a6876f1a124a5c68c454d99e644ec67c452d987a30fc94b8c448a430abc9ec44ed939231a46458c7110fa316a150c2a1006513a64ac881f11be222c4908e091295137e2378f010fd10dfe299818b066a0dfc12887d889231a543488c4888e7320c3b78c7088df0d0c19b89b688a717bc2f885870805112e301860119d110de1fe85ec87d70e0445a4365a2364d8a150c7730541012e025808b06ca217c01943dd88e611bc2aa43db86ca0f34338803120a90f361b28033123617b21e3c847078d004e00984368793416426742118a9e0a02030c21100c22be215ac2b528690f1e1b288d080c3084403043c3a6ae3d0c1e883ea87830d0424843bb8122238a182c0a700b90ae618282b8874f03fc8e34381872a2f1a1bbd3cb087d0d7e0af8174869b0dec82d835e8663431c99843298a72523a182c33b068230ba15ccae5066e2be2152c5830b7d099e3378ab280bf161c133805e80c30d0c4c5403f807e0f1c1528fcd07823f1a01fc03f00c23f2c1e18fc4854b0f341dd8fdc841b083403442a188020e02145d52d051909ce7fb827284230d241a089c883ef19b433789cd038d042616f86ed04ce04220eac02f0a5e100440241178d261a5462141098cda017c37640fd91d624d44aa84ed1281017e1fc91d2806f118c941400b8c1a168a002c05f06a2002c615800b2152002c0ed836303ee002c098801f005e00143678139195205d41698bda800b002c01b83010b2e05d40028bda806f04e4005c0370a92002a01bc00b215600da04fc3f922e90166043808d018a033c58f403786a200dc02c80fd0212002c04f830506c6045c945881908ee03c421c414d829a112c4db4117806e016407e83052859042693a87c5002903f602c809f006e0b0c0fb80fd2516042418082fd224a0e9c0ea8438821303f402c82c3006e183c04f943b0212045c0eac64704e2477a08bd28b087216641ed410980b20b0c04f81f7006e183c17d866d074e168a07ec059058607dc04f800b075a1aea02cc09f006e042402c80fd0572045c17e866d074e187a08bc11700ae4a2c02c81d506de086439541d5887208740ea41178bba016417d866d074e54d207ec0370212016404f800b075603f422940598116021c93a8015070e0162084c09f006e045caa2810906020bf489282e3074e10e41bb86b8821300dc04f81172a8a03f49458109224a10e41b783b1043a0f62084c5dd042103f604f8037001603f417d83a71831027e01b800b2a8a027c42a8818813f551404f85dd006e0a2c08482fc8517551404f85dd006e04b4367421185f6042617186ce813f002c08482fd05f6015c869809f005a106a084c00b0212079440c41098cda1fec1b140fd80ae086404fc2f9022604b43b64059a4ea005430b858e806f0d4400590ab02120abc1a6800b020a0a9402c8301214e0bf4105848f0cda0b8c04f83a7043a03f42ee847b09b600da04fd2d3224a082c157821d0d72027c108917501fa177423d82490662399c7d28fe705163fc204fc3d90bba1d1c9f1854f080d016608482a5069a0414005805905f2015c096821d0e42332202cd2050bba11ec005905d05f6123c33682e305c2167c19493910b421a741e4805908621c240c7809f0f8e09240b283dd1fe23e147ee8f2b1df20a842d991a4854b04241a682a506020bf400590d1044208743908916854b04241a6800b0af20a9402b82f90432087439083c4854b002c17d905d020a04f415283ab288a1bb490d8014854b042417d866f054a1952145c5e112e90426082834d08f6002c1ad82f105160c0485382fd0cda0b8c17084e90bba123c10e82210d72501c3b883c904920c8429084eb09be0dbc0ba87470392098458689a50b4e003c08443c9852e296c5348a6109f60f22290c21d0bba429c23d82f104921f1c09484eb0422166c2f68261134a0424198cccf066104266ea81090ff227d44f6873b13f113a6145830121a6002c14582fd0602088410e81f7122d0a2e1a6828b0bba0ca40fb834d051604f427482f9025a332400544e98bba002c82e82fb091e19bc33686ed0b420dbc274428b801604b409e828b05f2148493a821d00291486358876c851704f482e82fb05c21484395808b010e0a2c00a452185f619bc00583ab09d30d8c0b7816109d112761d58d84869b0d441a6445386020bf417186b888371e542e243a780b210c21a6c34d058e002c16181f710310d361a8836303ca002c1a6952310310d361b181e5001649d416f834d214e4174096816f02c206b420d83a70d71106e996854d0f5e48dc4d843f18bfa44c21efc541248d0f760078aad1552270c7be42a5854a24ba1edc36f076219241ecc0d501960b321eac0f319c50f4e4e18aac86431f1c8c280378642) (ReplayFast.packedGroup 6 0x68e03a80a5236a1772091cca900e9029601b854f00ea068c61582b902460094052803700ea14cc923829f04c20af41658aad0a0627ec5218d3b07910af605285110573151401b412380ea048c01b429f85c2301a127c553088d08d63cc8760806f001401b41a3a25a04e40ed830105c60d8c5f4813580a60b4a070c611193502ee2bb83dc806f00dc03a81390c1a02ec938821d049e047414682bd06b102ee01b8075236a0a0437a8025248e14f4a3681a2814b0a7c03a4037814a01d409c8037046a02ec14f829b0a7e522c15c8117155e2a145518a9b13f634ec53486750c02119427392831bb244b409885c7093900de03a8c2b014a01d405d857901c20a7c08b8139057244b465482e3044200dc2e38e7b1b0a10c42ce869d066100de557844b14ee2a145518d3b0cea00da070c1390a7245fc2a48c7d2512169c00d82e301c102ee03a8135014a111409c853f291632a405d820b000d04d603a8139026a44b4052829f0cda112c34181a2826b1854938821d0cda0c6a052c0750272009409a82fd027214fca4582e31062029209ac025026a16041f685c520824a844a84135804a01d42bd8607074644b433794d10bdd02ee1d1805f026101d603a8135065a153c05d432d8aa6548c2d740bb865a01d405d87630286137a05dc13500ea152419680bb0a824cec26f40bb914601d4282814124d21be405d859307d511be302864c88774b9c95a4135800a04d21eec61907d2118c2f1427992e20cf451d41a389222aa45168a43155a2a1454d83d313f61a042bb8675091610ea09ac135155e2b8c09ac1a3065a124413c857908de2ab42fc855914d204d41ee8aa3043a01cc11a8621070604842c78a848ab30cb40d18aad0bf225e4432849104f215e4237807514ee04d41ee8aa3043a01cc53483eb10fa2a12196d2a11191068e13c8075004a23241f6854f047e1d5c2e385490346291450c8a4f145e259427f867d05b60cf44e3832d0d11068e27685490ce62324372953306d2153c18b8a251446285c4b08a1b039e1a4c0c1846509fe068c96181210c0208d44f243698756528a13cc559155e09e4222855914ae1564237827900ea2aa45168a4312f229dc16d85ff0c2a08742df8549155a2a8c2bb861906d2073c11f828d055e1fb46a486fa8b7f0e8c13c455984f20e8c01244ed866e0d0c4b1427984f20094557807504f2152401283dc84f309e45578279026a0f7616589fb1546290c4bc8d3b14ae18040e786fb073a350a13cc27915c50ea61f2917484f3115c09a86430c0209e434a86730fde1f741d483dd199e19f418b8c5322610f765138be527510ea603a857b1e1a0fac1d441358a9201d609a80752676093430880c9057a0aac266828f085e193203ac3dd0b7e001403a44738c165414906407588e60f742ac813500ea11f455785030922144410e8aad0bf213b42e486c289db31c42768c7b0912186a2e4caa3028611ec1398d5f23c511ce2ac8075026a407423994fd0c2a0874944870119ba4ad4148828b0132338a2dfc00508dd15660cd813488fb02b411c865488e740742c0860b241a492c6f990412a150f7609a807507ba11a62c0860b0bde52e4a924135800a04d2134c67b131d04d609a826909bd0f261228f8e826b01d409a814d82820dac42385790702234209ac269079204d40a643ff859627ec5568a4312f234ec54d824503063c421e4c3dd04d301d430383c90dc901d6002807504d20ffc012846f155a2aa45168a4315222a1416d84890cea18743d5807d0bf629da222c815046a102e09685dd0d9d0ffe0cd807487bb001401243a3843a26ba127c66d06b2093c999426980ea15eca4c824f049b00141ac4075800a01d4126826904160be411083a3004a0f6c00392470a620f721edc87108150e8e786810884d3184c17182e10cda19bc2cf85a307260e2c38486ed20b6177404488c30f961552126c07505c60934134820b074600941ed83ff02be0be4288890087ff1834171948509d2409435c8381254a099a1edc025000d0e8e03a85590cda181c13482e305c217b43b4844484d301d413484df0cde19a42979405070205041b542698ab226ba126c5450cd201d433685590c0e17b494a83a280eb001484b83db08d20bf403a84df020f09341ff407580ea041c26f4075824201d422584571bb2140c5218473150901d6012857b04d21ec422b864708fa01d42e491310d2a0344614447d9bb2400c18b8ac3142e11ce34a80c687bf17844fc860314e90f6e84b83db08d20f7c26f860d0af611f42df8189083e1444383864d211247dc96b43df88d2425c1ef83dba12e11a417e8121027a04b432283db004a24e423943db8c263c341ed4645a12e11a417e81210d4e112c239c64508e51a9e84b80250af61a0e30383a30bd911a6002829b08d21514334c025029911a62a2846881bb2a1453b8d3b13f603744bc446985fa181c0968f0d027a05041ed414d829a11a2323cae30c0217fc59843dd87ba00942488aad14ae2aa45488a2d13f6290c54285770cfe0b6c9a78675284a19a21eec57b07b911a623489fa8c8b19d45424007800e2aba321cde913d111f695091c887ff15ec46486e50c860ffc23e44df804a26945568a5713f617f426f447d819211f43834643a5a2418412d446995362ab44bc8a91145a290c2348a768c3b)))) (q (q (ReplayFast.packedGroup 6 0xc543448a03140a284c12487db0fc217fc3af86a9083a148431f43c199da28321ddc37b029a0eec1bfd3b5062a0dfa1ddc37b057a04c433983bb062a21445128a1d12c2279450d845f0c060d3c50b8695094e22248988a210706074c24985050af2071a1ddc14d13c60af40a6813104fa257c4fe83490cfa44c434a83a3869e27fa1bfca2509fe286a1bdc535057a0dec0f7850b03d22464865816309910dee28581e90a924b5a1a6ca2b062a284a19ac57b0f5e181c78684790e710cc65088b93133a2e145d78adb16e90cb658893fa816b02d45b68b1b16e102d627b8461016a2e6a17dd3c714210b4e56684ff204d0af60a68b7281b7036c8e142b9973a0c645b342a9893e0aa215ac2a506e21b92154cc230ce10a963d386e4853f4dbca408a0a84fb281430189e284ef47d407b817884c7181c94a42618cc21eda030c18919ba018212cc7bf045f0f943724215a5e208bc4154209a0821b920fac6e524fe0a4a0f6c28b0552032413141bf854e0b420d4c6e50c0e05b43269347129906362d085a30c1a17720b6d0370dc90586a348ad90c0230820a6c685000d04c62e39391001d04669b388c880c32324372825b01aa253201bc6130a99001e01b90b3006e0d5400386f5006e1494030406b93d217f45294061800e1bd401b82dd252200dc1a88457000e0d5c16e860d031a0884971821910ee28e4030806b04b2198c34f885310ca208c42585312356129a035c061006e001c1ab860d06a201d2030c0070c1a0634030924b006e0d4416e822106ae4b8c43b8219037e406c812950102820824188816302ca28e41a692d108ae04c4035814d0ce2046424393f901de1b2c40181611606327c61a86f7197505863398b91205618bc519414d8b1a1d2c574816c8263001c306818d00c2406c01b82dd02820d5c971887724960824188816302ca052c10c8221147206fc1a68351026219c408c848727f203bc0a68cc7186a32d465d89d10cfe13420a6c04514b904c62c6874b0afa06a40b641198a9618343388131021f11e406b40fd870a4212022c67b0089001e01b82dd000e03f455e810f102a0852087c03705ba001c07e81f50bce043c1a8845702b615243478b1923b2121c24d8009086a3104459836d295605d427581210cca24d440888e7126224ac47e867311ed03f60c6821d01f9043e2c092bd021d03f60c681610012179c01b8007046204640a6835108ae151416e8b1904422dec46484871cf622cc46d836d01fa14440bf4161806e0b7400381610f5a2c620b0c5c7006e001c0c68119029a0d4422b854505ba2c6410c82210b2e121c13e84a30096144406288b311b60db4821817f01fb048407e4119831a087401b82dd000e0464030814102c241541bd82a48233063408c8009006e001c119835105960b742dc86710d1e04c4857859704c214443d4946f03d909862a5901b0d3e035ca8085670aca040a08cc007006e01840a08161023241520b0c2dd16310466003803705ba0dec32a40fd81fa160c33291310cf6249a003c0370a4a001c867818c800f00dc16e831100c205840b2813d02820d5c43b835106060bc408c82cb04c215140c6820b04324b442ee8503037e001c0078b051f7e0d747ab41bf8c0e06fa130c03706a2046416e831100c2058c0b2813d028221dc0c78357031a08649688209069a17743a383cf07fe26945228c890cce27ac533947b0ce60f0212cc74b0fb1086e40088328413164c1b241bf9e1a0f320d9cc6318de315463f8be71909048e0918670821f160408786708337022c04380c5019a21020c6d1d9006d062e30b828501421d72098c02700561292091c2090d45043e6f98950814b21a41c34075a8de155416480cf0eb901868578037806e0b7c896803724a2018401b82df24ea043c19a80750936063405281b320b901d601b82df021e01d2089c50524d1043e030803705be49d482e90a700ae07e40898671036615ec087407598c2429a030c005006e0b7c93a806100ea0bec0c58533066a41d40df87d90ee615145b085eb0d6e0dfc2db40dd8b02549203ac061249e00dc16f80610246087403a907301ba147c92340dd80ea0094091821d006e0b7c93a806120e6063435c820b01ba14bc2d640dd955a1a4406e4075806e048c110821900c2181c853812d009501860308139014901860308037043600dc16f80a518c201d401b927502620184307869f262e492416f80a518c2095c372937708421094288864d031242248228a3f0d7104c6052803705be09640cd813084b3018401b80a524ea102a0d1d115007d018601b82df00c2068c052819b8c2a08742bc819b194615320d1c061026300dc82e803705be15e410c867108fa405ca1a4061806e4944052803705be3184030807596160ad2030c03705be0294630813d025a018493a860504b20f32030c03705be02946308141047e01d40304123a0ba00da030c061089627ec5428979153629dc69d86750d260eea03ac2df18c2050409087b1047e01d482e820b02461f6c667868910ea13f4561412387be1c343bb812306821ef46128276824727c445889ee814b429c01b407592ca29345258a4714a2292452a8c270d2634a201bc0370a9e048c03a8037027223cc09880a50a660a6c5b5857904fa14446338670826301d401b813911e602940d182710261) (ReplayFast.packedGroup 6 0x93c0308f0d03120e541c686e9054a15ec468441d86aa0182169cfff06320b4a20cd4091075105eaa1824e83db3c9c48f405180a207b21e4cf0d03122bbc1e443a38a0a0e8a1eec4930a0a1eea18dc53512150b164a7913084b331dc508424f829a02ec12c840b049e018409886850bca0ae43488355129e44c415ac5fb10b5096612c814d00c202ec1ee824f056a0c6c1f54259829a02ec127806107ba0ad41ff8355129e04c42a4854f04b10ad61aa906106ae154c38a82b5010e0b1406b431b87ba0184342831a87ff23d418c83ff1732323a1ffc5ff0bf23192130c67304c21f6c344865916390ad68309238849f01841ee86150d0a053412789ae84c31ddc130424f8312093c2a782b486631a543488c3a849f15ec0c49061056a17b483b88a10a8a012c6f98511009e093a18dc61502160c6a12cc673080a1fac3be91310cf206cc18c833113362dc447b8258836706cc64643dd87ba02ec0a6899102621a1420b84190a06102c1ff91310d22179220cc06101760534098868502b60ffc60588970bca0f34348818d0706194a20bc3dd0176053409885450a920ffc15c840b080a2644898440b8cf619e449184aa880b2e9c18c8c8087ff02ec0a6806b8fce0c6403543eb8d0a32da1eec06103120d541ab8cdd04b623221e6c66b11810f261ca838d0bbd0eee4ec927722020dc420243a389261d4c0ad919312a60e340e3437b8bba53ea1a4c53d283d02be05793ba866b078c29c8892857b328c4df42b78af21d4c24985050756071c1ca874c855705fcaa98174853f0e5c1b9836f27a642e42e2420184022bf41a387ce84eb0b9c356424fa34e05ea125c5dd181201549f941a182b605eca77804f1a5d05b656f859e8217056c283895281e30b949ce40bb86a2018607880610d8e05345b9816d0176053407880610556042c125829f026219cc512834d145228740ed869108c60d3c1b18a17055e0ce494140bb829a1a14078806102da0aac085824b0c2a04c434f8533069e0af405d416d8496018430a80f1029a04c40c48bf502da45fc1c18275034228941a68a1d142e287c2ff86950672194a0d0c61522fe3c345978b37167a0684344824f2905092e030861501e2479c0858315029a1a144a2814d02160c5412580f100c20094155867d02621a243f1879f069a28343b08a04855750e43aa906104fb0d3c95a424b80c2185407891e7029a042c0b68189070603c403083150cfa04c41dd86890da60aaa0b6c0f1029a05b45b9410b80c218548bf80f080c303c4030824b02160092125c27d056e1a145f2867304fa03c4030825d029a0adc3ad8ab5200a092c3f5879f026244c432f8335069a1d8450e433598362b5c0e68bc2849704c40a6827d00c203c412e82b70eb62ad48028ad103a628941258a1e856f03c4030827d029a04c418a82b7066a097418a8b4d0fce19f433986890fb623ec3db42b780c2053413e80f104ba0c545a687e70cfa04c45068a0711f6092a030c0f1056e05345b980f10c0e4bd40304335a13a0b4a15bc60723cd09f607882b706f604c40a680f1066a00941a4864109d62c341d1875b05f62b1401281e30a7219cc3f791310fd21de433d87890a9215146028bef04fa2ff21d1c34f00490d2615b8315142219f4012864109d6078c29c86890fb61ddc3c5854506910dee19480f0857b1854997870119ba5304a0780a3072d0a7e20c829f184108262bd82090b89097e1a9825e85571f6c3bb8ba30556068415e4133a48a04ca1a4ca05140e09f45054335a75e03c215eccc1172509f668a8623109d09665c68b7f16de0e145d1416d8c0e479c0b641a18fb61d7c12c416d8312181c97a816d246e01861a7806081e303c413e8a1f01e209f40a681310d0a0af40d0834d12c228a44fe8347024e18e42788be50a92288215ec27d057a05340988ad1066a25845148a1d13fa289c0e98347024e1a442fd857704960f042a4834f1442285c24488b10d4a1dd219ac0f120c209f415e814d031222841bd881b066a258450e8cb313c90cd62bd860d165e26345968ab10692180c19a427d81e20af40a681310cfa0c54503827d03420d341d184fb07910e8e3ef8a7112be0e8c89843c9878213c42a48a0884fb03c40a68315140e257c50282bd04fa0f241d1c33d07450f2618a814d142217ec348867d0262092c1e091ad029a2b445078a110aee1a4433e8549069e28244ff848905b61c5c1c28a0284fb03c4830860d029a0c54503895f140a0af40c4857b06f6280c13e89e306920cd619a85ed07820f9420b43bb829a24221bdc2c3056610b4237433591920cd4161834f26cd0a7e2fc85ff17ed06860a6834d03120e0c303939101e20534098868503420dec50f8a1d12c217fc1a38127053e0f045f280d10ca50dee098814d01e2062430381a113f90a7e342837b0bb906861c1867d062a281c4af8a050bfe0a7c1e084fb08c61a243ed87e30ebe1ddc3cf841d095a0684472429f940e0e0c14f8a030fb6231a1bdc54b241a15144a642ab96f24dbc5be429f8eee281c501895f09fa492c14f40bb966e2cf45978b39142202ec59a40f1857a0eec30a837b0566364c3aa82c3248203c4155875c86f70dec1dd814d06fe0f041e486850c2a302423d8a2b13fa2874231869f097212fc7b882f51d650f26342861518120e0c0a681310cfa)) (q (ReplayFast.packedGroup 6 0x170454283ad000600cc11984f9017623dc4bc426d942a19dc2328629152213cc136847b1aaa4382136c465142a19dc54884f309ce2a6c52b861304da171c2e5897f15522a1428885790912355c584953484db18a413684dd1ab217942de85dc85e704ec35192eb0ffa130c374863280cf172c033422b84564af41b4895081e31a4c34a87df17562d442bd80f08517119408b826d18f6139c641426d88ca10fc941404d86a2203c855804d247e299c145868b0bb20a5c26f85c70d1a13ac52d89eb148a298c5018a5d0c0219fc29684f10b620bca026c51d09f61474026923f142501361a8851d101e21ac855828b0d1648fc2ec82cb15062a9c290851f06aa48fc24e83df21561a3434585d9254a2a3c55389f9101e2a0c2758a4100be09b41cd867f09d63b2c84283d1070636f40c48009009909b616c826d064e1cc43c28f048a431a541aa8a408a3f2a3c34684eb0a4114761a890ab0d16203c28e85d9254a147a292c6010cea14863f587871e09147e53e86750d16176431482cb051628344f98a9d1512180456a867f0736353c278451d8d161764145868d09d61474232868b0b8e1a34275851f0c0227c44f78ecb13e9147e43584650d6a147c15886968a3f1a541aa89e68a3b11945248a511d96292a27dd23f154113c634684eb0fd60bcc3c3865a89bf19d433b8b6889a31bfc5ad859c899323240fe90808823180434b90e1056219dc50041d5892a14bc303857b11a2075420886e8895f16742cf805b0f910136026816b106d0c3e8fc830f003a00b46bc44ad928e2afa255c6750cee2e245088b8d17262e3c0338b68893b334430085f913ed126e1c583930dd112461ca84af071a1d3223fc27f23f90e861d0836288fb340409389dc88f34e14a204471824e2a1222bcb13024e262a19fc8bd0d19065e0cb8337067e27fa228c4930e0a1ee21bbc37708f5111e19b833916c911160c19490888319fc179443f86ba4dd221bc4ef086d08f611e8ac706762d4211ec34506722b92033c06704790bce24482f3018d10c66388cff086232aa21bc4890cfe1c5a21ac58711dd10c647b89d480cf1e94033431f976234b45ca428b86aa1732140c6fd0e520c7a139c2731a4626e4666403da5ce0a2a009c53b002600f213bc3550501077611890bc809314d40ee813b009218c207dd171222203ec220417b84ee05ea20eca510632283a08fc0330d46047a20bc8770065102e30591e6823f0ba40ab812f023d1016044808b010e53cc14843898a7a04ec228404b8c220d5c43b875d18d6012ca37409f8a76027c1c483f904fe10fa1ffc94708dd0fae1fc8032879307f401943358256431a162c1fd0e060bbc48d41e1914a15141a781e0856f1a5419c87b6815f0cd405790c680a301445eb42b5852615cc35e42a5894e336a14fca05062a287213ac3151395098e18a90008397072c883426181f611fa125c2d907c5085623c864d08e221220eac49503a908262978c1c82bb00bc0ae42038b0a09d20d9c587086d066e407800682f34c24003414d8bfe090a098c57915bd02ee00c88ba813b0cf431740978af21a1a039c85b14ed018616b82d9142d0116a9b891a805704c40a68061017600ac2bc8ad100d601cca7d819b1f26025c922838d0e1e1ba43a6823102f2121c1888cdb029613dc0224097829a02ec0158ad100d618547c9857900e60e0c0308131112e063466d854f06aa027490682090f9a49fc4a69155012d063627e86aa82f31d4c2dd90bc813b33745eb8055053e0e5c145828d06de027416882330b8901ae030802b15a202ec0a681310d0a01ac7c983df083205e42f2869106aa173415b8cdb0cf617a20bccf0d03120f2438780ad11c102d6423849522021c14387406b80562b4405d8061029a04c41ef889710b60d542e68f93009f13f41c28260805702d401586c7009e00ac05a909d0176053409886850bba4e442f28691107a2b2415a404f805650e405a402b809e00ac05d8061029a1a1415c83eb02160632027c02b031202d40308685009e1854039866b0cda15fc2be8c09054a491a027c02b031202d405d814d026201ac0278ac904ba030c898865d0cf2102c2a781b306322dc45c08b3b171d013e0a680bb00560624030813106aa05e2015ccdd016a00ac03086850496013c10a83550405013e05a92990057053405d824b00d60e0c05a8061026200ac564825d07d6030c898867904c24e8c5c7402b809e0ae40ee802a82f31524162404f86aa1734061806b03ba098c015ccdd0a0e056ca558179009e51140158d1a858b1734061806b04c7102c898424b84c60182101c6150bba092c10193bd05210a968dd83550e2a028c0d881b70d9200ca10ac6c520c24a241aa8715057645c410a42638af6181c1ab88c90bda0d5428e8df32512536212cc0a317b908560db82aa829f08540a7424f826e23a205ac24f017601840a68131080a02d415283ff0746102c1aa894f01860b4c89840c3969a0c6429340b5880a093c05d8061029a04c418d850b04c610741dd8afb129e0ffc2058673058a1f4c3da86a901860c645088bb5016a2d5a061c0c309ee316462b8c4b18aa2c6c62840c384b231e463a8c5f0186313a162cafb0589098e131824e880b093c05d8061029a04c41d18417083a253c152942b080a0ad634285e519b6302c15a84a6854b) (q (ReplayFast.packedGroup 6 0x2404112403980060d441e886150072302c00685dd0a061444268803f046e01dc232835510ee063c0d19345012a45c48fa90cb2a9e03dc7dc8f5300aa0d744b241a38f8e0f3c1f8847a812b068c604407784da2aba01fc0c901aa120c01f91f50f8d00e6001835107a2072c1aa868d23f221dc0c7803922e205cc0b8805d8d1a13ac4a7847b07f201541248a6114b2118c5334055812a0154785403980060d441e881cb007247e443b8355031e1a34275894f254a1a14181805d270e01dc105847b07f20a045188a5d14b6092c5014281833a092413f8285057216ac14040778d161634001821f10ee063c34684eb06a2253c30a8303082a15cc0b484970d7a0b549c3820b08f60fe41508a5d00ee296a150c18700d2092418e839f05424ad42af86db05690c767538e55033e3c7215ac31d1b210176001835107a2072c01c91f910ee0d5434686150b4606241e6874b256a059402e835701320b442664039a3f21a2c30a859914e600e202ac09525f23a0a01cc8a110ee0d540c78265082200e40ba8357056900e6450868d060605a401c805506164782038ca5114921f0c52540399ada00e403844118d1a13ac4a783f990d6258c4b3896912ee25c434a83058bfe1ad215ac7ed05690a6648085a2844b18540c48bd6841f18544df93870af6014205bca590b56291a03bc3e3140501c66b689ad00ee07c410786ef0de243c43578225016e01c20e5c00306a20f4430a83f10d1a1a2c2e3830506aa49342d181f50c5a0fdc0e5829902ea0c3e8b89111208a03ec88a8439070e0fe49d542998ae615520e5c35507ee18b44a792a509d609940b4816b06ae0c3c944937709564ad462085550196110c1688387085e105c21581cb14c216ac52741cb839616ac43785f90c5628440938ca6839710441be83c300d20a6441c8835039510ae40385ab12cd105e52a85ab14cd104662b8c4d18aa313c5a985f90aee1102182c3f10afa0f342c6815702d60594182803287e30e2c1c981f487a3185440785dd03ce4fd401987a302ae04c40b68ab70b39029e30a857b0e9616340538bd686df15e492686e907890c361b7817b065e16647ad830d22350cbe23d832e865b000c30a82bd08f6000c30a832d043e0cbe01582731d663dc417a8a14865b00cc1cb81571202302218cc6150b4a087c20b416d920205b215cc55f22c201a20fac03323f221da0f3c615043e0e5460441178c2a15fc10b85a2822b19ac92286a2817302e4266403d83fa00f207ec61525060abc0fa40f18d2a03c44578d3881bf48c494180df25860d74ab140df885610c4683406b888e4edc5a840498b161242001c0030a920d4408a86850006336c33d8049022e216c03580df065e225c15c800d083a0e6c07e406b822a045c0359225219a000c02483570a96039c06b85d103ce151492384a50fca158c0bf4049822a0d4469f826d0c02336c33d80630d0a000c00684f7274e1f6c3f087770d52045c42d806b08c22f8c80688970092142c576940712ca024469b913085e7293418c8a0a84ef14d42858c990d460e342604115800615141a8800326122a6c3498115107a2a1408b807313f6180c2a48a9128ce01cc24482f30019045e14d8002822b000c2a4800306a2045491f89fb12f22a440738a850a8a0a6c0398277022e00343018be3070a0cb208bc9c30bc90456001835113220b2c98489fb12f234ec55783d10a8a0d5414d8073001a045c08a43d186a2000c984829b12f227ec0398091155e34ec54882cb001a177423083d12716537c724839b15510f467258fbb10365404a038bb31a56172c23e8e9e87472b440ad861318324cbc1c9849b217a08c42dd87f6822b0244300857908c20e8c9c58d3110f25434444820b0b8e04521d1ce4b06d2206ca03945485e70e1427792f2842311845ae40f98d2a149205dc78109a501d6349814c809b2abc30089fa8007013400183510019000e02680bb00ea018c001804d06a234fc1368749083a19e417983a306aa225c2e680f90bca030c5cf40f986aa0d5c10880f921120ffa179c4ff00c619e469f82f30bca2b2434883f085e72324372835529a21164291855484db295418c8a12844f14f417940eb81d615fc6ae407580ea089a0ffc52f04d9041e5b284f3091a42c43c187850f161e6c80394190ab650cc1f2899f08ba2e1c1e8907d150903e61ab855301ae0d5407c4075809a285403a804d03fe000c55789fb06a20d54521849d020e17920ffc003009a50ac5574075809a2854001804d155e1d2403a84eb09f213cc54281ff152101d60268003155e27ec54d874906a2295c1a2860d06ae19dc2088a8500ea0d542a98a4301ae10fc4bc8719093a179407cc21107fe114407c94aa893b0b6433b81cc88a3232426a94d8887f049c42786e1113d01d61ab807488232aa44fd841115220e8e28281ff83fe0e8a208c693091a42c43c187850f161edc3cd90070c06156c1f28a7708ba41f21e8c48b0cfe42c41cd87830f0a42143c5879b07061b5a075c2710f4603aa1d6c26f00550da66aa890684db114448540038006089e02680bb86a2302a001c35115da000c69f835501761a546658a2e817713fc03184650821000e1a88aed0c520b2c0268465142a27ec52b8d3b0cee1804136815b06aa290c34a92830b8e172c554857911362b849bf8227197a) (ReplayFast.packedGroup 6 0x4dbc97680330eea0e643c48ac127c501268558039807215e40018615009e1674997821f251e01240188c2d00aa018c099830923c1018e99782270a210156075851102ad013e1a88049181600e401880030bae0034027805500e611ec03181d50a222f52031c1170a7a04ec1164055800600e402486150bae013c995821f022e0d44605800d00ee11940618095006202a429f80fb0faa32441bb83e5071207645918511183e06842ea8032809f0d440248c0b007200342eb807708ca030c00186150062066413283830b3229cc027807308f617fc02a8d5f065e35846e9813b288a024c1b993d3032e221a02ac6c70a21013e30a859914e6175c2bc80a90a7e18841c5839303e624ec23585110e9a06f41518c1f094a14a48a2843c809344dc01cc351000600c401c804b07060124817803f012a19fc30a84d1001a030c1cd804f0d8a42140ea404f98160034039845f00ee11ec2e58fdc80974a3c8fc805480931a2c01cc5c706a2000c01880391816025401f800d0bba0e6c8da80730d8a117c40581d480731a3491f8351000600c4369804f000600c401c811723f221dc031835100961854024917102e244441478079037101260018117006247e443b8063043e07d41a8804b0da618548eb806d04fe012491d8003022e47e491f847b006221dc031821f06a21434275809f09be29849e0829d082e02dc03a8a5e80930c2c0249288813f48fc23d81f523f20c0c14e891b06fa16ac034917529ea09245178a53048e157a036d23f08f6045c8fc88770c2a040c147806d17d24ad40b280ad271e03a413383fd0d9901b61728333062205940dc40638c2a168c1e6874b02d60962025c11723f248fc30a81d902d2125c1e685a323aa087c0fa804b037e0a3a025c7110366047201cc00300621b4c286923f06a218542c5859914e600e4025804f854e51bc168404b83e60a4c1468cdd014607d41b99427256a48bc8d38049836e05d201cc61505760a440368292806f045c112403180721bd401c803102b60f34001861506ae0d542a992470d82035c01b804b022e168c91c821f00920d5c0c58543128e0ffc1c393ab0871012e30a804b042e546c66e404b87e201262a78540806f056c07185050c9a419448c403180721bd401c803100060124016857f042e0b9c08b8cdd10c600da024c03906a248fc04a800d018600c401f83570cfe0e6c0ea85111816000c11b804900aa171c025807308be202a025c357046e015443b83550c2a251c053924d0b46012c0fa818b256a12b421c838707e61b02024c48907060fc498a809f0eea052c05d40318072000c0188ad1285a15e410b821f02d900c61a88039247e030c00680951816000c30a803f0736013c018857f042e4a3c17381172a520ecc0158049096e23447568f6f03420bd4083404f86a200e40018355129e0d5c91f803f0186003404a8c0b0c2a08dc43b818f009e01cc22f80df00aa018c10f858d0096179434885fb286643843cd86572891037e1c6839503e9013e1c7804e812b336c548404ba66609ec025406380e600ac2d18189152215f42f28209073619fc41f81a0809f09bc29d818b095900e601c82e700064a3c1a8804f00c607742ee406385ce4a3c10b857f0c2a17640a7831119e21a32027c0030072045c1c1928f0b8e0b9c10b802d003a0d4430a804f0462080ca5d8abb04a2302c0068077018617944a784650d2217e43b6848700c631b406f4063929e030c0068c0b042e54a401581a280930124288404f8072000c94785dd0d1a000c01c928f022e013c0248cdc809f000c01c811705ce15fc01686152a5242541b24039807215e41a88003012a056c027946b1816018c23d80f103fe1d4c92294310756047a078c073001a08cc04fc8a102f5018ea35815b07460e44480862d06dd013e0018095007215e41a885090a0a302c006807708ca027c039847b0bfe0d5465e894f041e013c542897901e221f2027c063009e225a04fc351012a14246058077001a119428284eb007215e4001924d197a0f1401984db0a9e126c133827103420f942e3815515ea122c5424095807215e41a88003013e0454a358c0b001a030c04a807308f60cb40e5823397aa075644b8a84839718b4a35830c83430bcc54d4095a8d615e430a924d02ae30242ce809510ee0d54019814907ee0c3c15584150ae61af49cd843920b203ba04ac2330b76002407781a10292240404a82aa82af0e2c0198157194605ea0d0c15717f5045604f8039226e144204fc0390af20d440018615022a49144078c0b001a01dc232809f016a2d04039847b0bfe030c6b08d5f089e23149e9894f054a0a2a061c00d18160b4c2798a90813f0d440018115101e01dc0068c0b007215e4922861509d606842ce85c7118a4f4c4a7809f00e617fc0d1867319b601d425382f303aa030a0d1c07703461a54521409f86a2000c08a80390af24914407800d118a4f4c4a78615034230242758c0b00ee027c1fb85e5188217e40d1c46521c219cc33b8a14834315e40b6c38d118902562b983a680ab18542ce857d063100fe20e8aa880730d44001861507a200e40ad9239079a0ba417289bf129e00fc605800d0bba48c403b859d02da11941f884eb00e611ec2ff90e10cb2358c69c90c50b9611f45d9403fa4720b94174866f02b61f4428491710342))))) (q (q (q (ReplayFast.packedGroup 6 0x76c34581ab0b8e29d4124838516ba0e6c083d137154d023e02f8a1306b6043a02fca6702622a8402f8a4121322a0c27c90a7025a04f409082df000a29540478977039e21843a5810715e62a3c94b87770f32157202fc1311542023c4bb8a67000a29540018a2b10c20c8c16d8109024204f40968141150619d4083821514ea050c02f814513f1085627c8beb070a428a02fc14300bd041e0838c0c82131a5410a8aaf02622a840028a55011e25dc0e7834314ce0c0417e880f150619d427c821b000628ac16d82f110c2403c11089f9021205160e68aaa811f0854557808f028a0bf4337863c811f299c0988aa1000a2954541867509f244b4854813919520b8c5208695066e475c53a8249070a086c0e4821d14821a5452a89f92ade023c5f4421b94ce04c453a8aa11ece08744fc41ab8a7e06ec9b99171035644f428492a8842b086c0028a54826308540018179026108c6001851681d3000c801408b811603a2115c581045508b62c08434821f000c31a40ff81fe043a075c8cb01d508a60a78bb8844f17fc49e42258bf612020fbc2f903ed086e0018ffc842b4c240028211829e2aba107c003213d08260d9805081bf02a491f80508153037c00280a9140502d605a8051062a48fc534408981124e42027c8c9248e1b94027842508de4b4c0c4414b869e052a101c003078107fe0018a2505da28320fac677068a07ce30087ea83db54dc31d41e78c020da2017c02f02b2464ca4f41dd85de05041c084c483b33d3c7a383bf1b39075692e802a839715143139281277506fe00189a683730b5c21b41b3836606e4306854b0d8217d432641b3a47e01b40dc81b30c1a08520dcc1b9037b0d441a79522837348fc03641b38a961aea0d6d36920ad068e2be85a281bf037c534419b82ca16ac0c38197800643aa0c5d3470f5d022630280891191026e064809b095905b65548a91073629a20aec745013d056e345809e82af082c1f1414b86a6052a0aac685135d053e001834c80c719ec1c786091652018c22e83e520f9052e30388c9099e53dc2f394d909c22092099c1010fe904c631a8a12823f138ca66411d8a6e00aa08ac22906c5043e2b681ac82170dc49b09040820f1ae40a44103852a0c7a07ed19d2202419a07dc4d70fe503de1898a0681e313f452e40ed89de3c12074c6d510b1039e29f933a81c708fc1d4851a81c319dc15b40df800621d2066ca91062a2822062c45501ad030e22b8ac68177032c42a8402816f335c111407d88f24e144cf405180fa02a40288005140501f60288005140601f48558a5c80fb44dc53380510d1a01f42878a6080fb02d453184eb016e0d3c2448a31067201f430085ff13d629643d5902f14be0fbc4b3407d85ae19dc14b892d0f6e01f44b3823514ca474452c40b78a1a296a05ac003143501460288a03148a000c1898a1a80a3000c43a8a6900a24c245304051800621d45228a6914ce0a5c05a819b0d161a3452d85c709d6142433a8a5d00a227ac1a086010a5a031ca3d81210dca2324853837908b21b32028ca5b0cea0a5c30a921b0286087466e8a5920ba32a418080510bfe118c31280fc816b000c43a913714d102b607b91f4815329a40018982814f000c5b9409f80062e8204ac1fb0ba50226969864a80f328241898a2080ef4f6c67e945680eb183403985a3219647dc3264073a22a4114326406d8006001c5d0406b80060092025c04b077a0f5c6cc406389ea4f3201ad25b0cda00d202ed09d264e488202ac42303f9013e2108b8280973d041e58d96809315bc094403f8192470201ccde112ed000e01c817906a200e4859800324ea0b7406780cd018a0db4003868d0d1620542ec88bf0622059410d403986a200fc00190ab007100fe1a88003007e4c2401c403f86a2000c01f923f007100fe1a88003007244dc00180cf06a200e406680c5011a022445f868d0d1615542ba803f25f614cc9c7852a807f000c00c803f007236dc043802701120db40a4805c807f000c407803988322192018d00912b5003679381ed0bf6255a001c00d000644dc003400d8006001c001800d067e4762006d0af000700c400192990062152401c86f500624c241a8809500720034001861500ee00fc0ea84ef09120d5c2a2854b06aa068406b894f0d2601240b38072809311b40509053209e0f941c18448807f00c498483510af2000c28580b5248a2d040d0827700e6045c6358461070603b42f24039800600c430a80390a0e056c085831b02ba26fc0bd8298807300e401880030c2a152c1ab86c1021d00e61a88031261200e40ea803f001a02541cd800300ee17742e5804b251e0e0c1f8821100e500e601893090006039c30a85dd03ce4a3c44140318072000c027861502b604c42ce928f0062427402483511816075400684af0936153c03987c10341013e01c8031213a01240018615009e15e42eb8055022e4cac10f835118160754006807709f2119465e80330a9e0eac0d093e309162c5a02ac04f0bae00e4018909d0092000c1c1859906a2302c0ea800d00ee13e402a802b00e617fc1aa806b2836153c0d040558af202a429f83a3071624ec2358c97038212141998334809f171c01c815b0062427402480030bba0f348da83510aa6153c1ab8cbd18160754006807301c2068427c845f070a085c10f85990916) (ReplayFast.packedGroup 6 0x1c2c0d294851265017602e806f8012209a02ec0350ffe020403f834f101e01bc14188d3024e1c2c370805c80df020403f87350dc61c2c422405da1560d3c46688d3015a235201ac009034a4bd2017c02f08160172017c49300ba040c04c806f0a9e31ac080800301f2141401780cf01f200241778035045a19c2017c5050202000c02e80990c16124c8c8803d1e1a00ba037c1030202000c02e809901f2182c9af920d0b0231ac0198ca30a0a01bc08582a88207000c04c805d01f2040c9af8c6b07b9040e001805d013203e408188b50202182c00484930a0a0bac089803d019e0bba081c5810b1214141ee802111dd040602e80030132002400e801b05de124c2bd86708053000c02e8099005203e600481ec805301743058f19290a00a420186e48133017478c854f00ba0954305855308a500be01780f880bb4304363805d010f0d3c036405d80da002400184930876185434f805d05220e1c0fe8087027e04bc17780f91632123a043d0450a0a00240898593116a02541b0817680bb14142e78615010e0b04135805d0225021e2e79201010e1414001849301721334146809903fa03e40ac812f02ed03e628284930066077441040f18c220b0c05c9240806b05649d280330e1200d4010408d811a0faa074ca5712f2073c55140e591e208a206dc1b506c5035695a828e819f04344778ca2815b13bca01407188ca037a035d1f7015a0d8a01dc00300d200ec03584eb0a6a193c0f781e9123101a603880f100e21a140348007171101c627b8209007501a618a800317f901663428103000609d201dc03b000601a427a805880d3000c01d885709fe297202cc263141900ee0a3810501d100e60f0834f039500260bc80070d1a00e40b88301000e1a3401c81710012429c06d4009828a002492f4039800600ec0e480070d1600e4171812d02ea0bfc08f91968073033c002803901aa11642a8819106b21b9416f905d252241ca01cc0070d1a142489b92a5000a06ac067803b039205ac06f80e50072486c02c905d06020594038806880b3001490d82cb00b204f48f8820c8073001c002868b02d6166482e803900e30de48234039800e1a2c2cc905d07061a34002803b019e037c2849137035607642e384eb101e05ac1788101021e050c4ae803908ca29f454489f3153a03e451d403992ba01c401c8f751b7e079c0998f64821f41741c1824900e213b408783df06d200e658381cf0071043e82e8ce506f24882080d05d2589016623d904701ea01642aa85d50d7103960878a24819f00ec0e490b30272061c0cb403b819e001c01d912d05c219b43468005216606ac0c3813919521424345816b226e475c2cc821d04424a9423d810102d201a2067c16b00a100ee0b58051000600ec072800702ce4174346830102de0014284868b02d60de482380cf0785059e072803b000e1a34002800303561424345816b226e486c2cb92a502ce0594034869f08f614c448a4167800e1a342849137254a1a2c2c682210432039401d80050006429c1ce8101800e429c346850902ea0f0c8f88021122a0b8c3ec40e5800e1a340018171214e0c0406dd1110192093201dc003000e1a34002803b02e247d485383788077001c346800502d600ec1658265138a0abc0f981d90d16171c27580e508ca15846cd879d0d5218fc11385f701b61a7c1ea8e2081cb001c346800502d60b2c13289c503e6076428484eb101e29f45278a8912e20404244834314de09246a38166807707cc1c180070d1a001400181ab03b21424275880f0d1605ac178803b01ca119453e8a6f03e2417451d82791512040434a84890c024bca0f8c0070b321a2a080c14313e50396003816b0d1a1a2c00281d9000606ac0f984eb01ca11ec21491e481cb00146a38d451b363cec79880e504ca2b54300895d26e9039617880e50b323cba072c101296d00ee1c185c7081a118423d85991b363cec79891371e5e0394889807103e200ec35782b10de2084a0f9c0070d1a05bc003868b0b320c020ecc16b011d065e17e817505c647c20c3c007225a0b8c09c90a90d1a05cc8b88be8820f0cec34a81f280d30b2c1be8187041a01a40838197056227920d5c3ed21a641720cdc6010d6905ae91f8006828b0b740b58310827b066c03441318d3a5082067c5d9254900a606580cf1031006601480190445043e50c81cf12c1012e02581d8811f04c4550808f024204248558a8f021e2a0c94b87750f0244dc55380ed14cd043e407810880bf017c098810f14ea023c0908aa102762a0c0a78aaf21562a3c94b877b0d161d442e38a67070a3fd42ec8aa6821f017c509810f14820b6429f808f024204c4550813b1506053c557917721562aac54792970eea40bc396846713f1043e09886b682130424557408f82122abc407805f011e0842084c05f029d041e02f810f1425023e541805f142604c45508a6721562a3c0478a55021225dc09392970ef61d44345813d0b8e29d41c28ff5020d04f602f8a1312ee2a0c0938a8f02622a8494b834f14821dd43c4814515321eac4fc81ab1556454c09e41ab82622a8402f8a13024e4a5c3ba872d048a46520a2d13b069e290209eca8f150604c4550805f142625dc09392970eea1e045478a6706a24ddc1a7919b01da2a9c23484ce8213023c52a835121562a3c541813114ce)) (q (ReplayFast.packedGroup 6 0x761a7806525ea018c00480031aca0074034c0690d0a039418a816080cb181c007803b0c2600ac2cb80031aca18542fb806480d30024100806900eb19cc004867b0cfa520c1188bbf1aa22b4a032c03b00120d3c47d82691665018e2978847092a00241d68063069e01942cc836b025e23fc1a882c480cb15142979289001603ac23d83ad00c6125403a83bb00ca0dac0b888ff27a204a402840758e8e019629781250759018e24a92f50b36521a02dc5db009f01b4012c025069e0192012cd93000618541a98025005e206402780e7069e2edc02d86e501f202ea027cd93004a206401781b3267621542a04025869e1854161864d009e0b0c99d861523ce0c941a9807500c600948774063856610b4099404f80ee0d3c02780e71b261d240d986152846171c2ed8062809f01941a9933b058601dc073804f00b6036c1c3407786a64cec1618d93036618542a089470c9901961a9933b05860afc36987ab00ca01d402d80258af61ebc0124075858602943aa40658f561b4c15f8353058611bc078805ba56a43bc830404f805651942c6933b05861ebc23780258ae2490200fd045003d007600e800902b5007606f868b00e6183401284d1003a01d4001804f007e06cc28885030706002402d800f152205b45548a2d150a28546ad8f810b5206e202dcfe11f0e3fcc0b685b3019d012e4f280bd13f5009600e80090c1a0b3c001804f007e06cc1a7911b21be005440c80c9058e19444c4807701ea478483b94450a9e019402d802b0d1602b200ec07b00e6000c01f860d036600242d2859d00324894866866b0e96007400980530116022406f83b1025211dc832804b004a0d3c0c7819d0d16002403f4025804a1a2c074408b8c1a169400480190b3a48943a580530cd6004c01f81b30112056c032d2f503be0192044c01d01ae0a9c325407b8c1a0224865807a811300242d2859d0cd61f9203ac60d018230e4039c0090e920064568406381be2a145488a77201605b4405404fa47e002c036401fa3ee1692005c60d001606f41a9801f058e192a00fc0d7003b1154324400b80160e3c1ca860d23ce00fc2eb85db0b1616640ea801d0cde12541a7835304be13a40918351047500762ed800b0b1616640ea838f0c1a479c1ca80b3071a00fca15835328a619c4045834f0159002e30694850015004e02b801e80170d3c0d9860d0026002c1a88015003a013c004922500e60d441a9801f02be51bc3ae869f096a075a009c04f003a0d4400a874503660d4c01f860d25aa479c004866b003e06b4a3780130156018a027c01d06a200543a28353007e183496a91e7001220642498855035a02c4031801f8012517a00ec351002a007400f83dd007e002402781ad06a200543a281b306a6183496a91e728de0314324907d0b1a02c4031c02b0159013e1a88009003a006c17780150e8a18348f381b306a600fc96a800b0b3a244445a80530b8e0f6ca0a80ad0406021406f80630216282a01fc57b1192013c1a7803f0b86002a01fc57b009e0d3c03a83510c1a00fc00486e526d223241ca838f29464204016820502be02241e3931081130d8434f84bf02e9013e01f804f071e50ac0d4404f807e00243729369119215ec786800b03164504a148403009e14ec12b809b05920ffa01fc8c90af605141a7803f001607e4840403f83663c343728145069e02244648599007e11bc163811920c20fd439c403f883e00fc66e825a828b0024786815c8223433491284a481fb087c926802a80d71a742bc85a3000a47dc1b0806b06a2044425f84b9096614d40ba80fd2a15044615e90771aa501ae00285790d3a497415e85a30a6e0e4ca5d835123ee05fc0ba851109b20564010876d0aa61cf4288855310920794288800900d604440a48d52822304446754143a0ee3374177413f8d3e48341a8846908e6154c212894c806b00d43d0413d8b8a139441241398366177207dc0fb075d038e39687890306038c91a4133822e062495a408182a60202031c0031652018c22f829e825b000c89b8c130d1a13ac60b90ab0a1a143c6028bff00a20014608806707362cd42328c1510162d74303857b069e2fc41c18bc123ae168c16c81571351047e00481a0821f000c085c3151445041602284028207055c0c441018c160b04786873908b217c2076c471142901a600780692261033e001949c819b000c1bf40ad92f227ec53b83d3155a18dc5214085819a021204cc0cd181d02160018a2081030d4c2a880d680ff25844bc831512bd00e60f1853900720edc1a78942807312640f18539007212c40dd834f218d01be0c48383045e21ea02ecb87133e02445634035800620b401a83171072000c0028035105a0c544134035806a20e4001882d062601ba01ac03500fe02640428081006a01fc4a480ad126648b43c9873705060172056c03500fe252404080850a3200d403f810511521e4c39b828301330d3c46e407f800a1a34040807f2156143404c889d126e240c494834f11ae0a0c39887350ef21b8c5f1870b1226475c40940998d1a143485580ad21561a3428680990f261cdc141834f019d02b604c878d0f0a226444780ad1129033e04c878d0f0a234c46a88cd015b03b49cc40998102021491690071249017600288a8806b020403f800900ba22a41a788dd05061cd43718035103a) (q (ReplayFast.packedGroup 6 0x290a03bc01714ed01d600b8b1480e7005c563406b802e27ea034c017133d019e00b8a1480cb005c5164063802e2a12030c01713a9017e00b8aac80b3184c1c581a2804b0094372405586d6002a029c4ef01bd014628291dc80971dbc024c54f0015010e22f80de808303bc06f403b8a8a002a01cc159079100ae298800a80534bd4005401d8ce207f437686d505de02545fd400b805200e401d802b0016037c00e8a7b00be42ac89b8a87152a0e6c2e5880a8077203c0054039807200ac06f845f08c2345a01cd309001500ae00e91d714d900a691f800a804f172c06f400b9536002c08f402388c2037a00ec02700460c4c00e8a4c804f000c511402598d6023200ec01d00162a6a011c0091415007698480df0d1a13ac004880f21562a4c00e8b8b172e48fc5d491370f2e2e9200ec01d247e2a6200ed0ab150e44dc54a868b0b8e037c54984650c5200741cd806716ba0e0c34585c7003a1a34275812d05ae25bc0818a96803b203c91f801d19ed007e34882250eca07d200ec01f0012281c00e80df004629f434684eb001221ac503896b0672475c1828a6a80470d3c51a401f869e1a5451a401d816a42ac1a78a7d068e1a34275867708ca066c182868d09d629e451a89ef14d61eac0e28a7a802f002c00480a6802718a43cb8050801b0d3c346817306a20d4c89b848f055a1a342b5880f02d207940ed868b01fe4a9c91f84eb001a072400480d70aa21504944869f161a08042ca89a5011e037c4359375041a2892007c5ff115900361a886e508b20d3c1d280388017004c0068549001e15e400b867100164a24006811d0a96000c10b94e11049005e0059289001a04741a7854b0006085c00482ef004e0072007c00d0a92002c006868502720094944829b253214d408e821f069e0d4430a8077042e4ad4007801709a2014402492d6802f00242c988a120ee0e5c0a18af306bd004e0f4800d801a0d3c00580250c2a1a148b88013002e1774947801f01a9005e009800b001a45c41a7861506a615e407e90430582243a009c00d0086002c012861502aa04fc0c4400fa2e241141c3400d802e002c16080250026046c080800f055e000c0048203029e00341928029053e00ec1348023044d00360048003001600940a7800d069e005c160801302360404620800f21a61a140158a1101ca20a44848a0b140e27f44ff873d091619f416d845b22620cac32a8cd88057002c0128009029e005c16080130236040400190d3069e00343428315021e083c030882f17ca28a4245873d0656116c32a80ce8027005c1a7800b004a18543428c090056475c00582c12512009467191e900d6004c0aa857f2569005e1a7800b2512185400b802b22e60a4c2198132802f005c1b140398012041200bc00b042e0d4c1a79289002e036c0ef838702a21b9495a4017869e002c10f82170c2a0d4c9448685002e4ad414780b908661af43b3832508b6154c28880ef0151005e2bd8353001618540f2801680271a141bd400b80060024005829b06fe0024005834f0536004c00791d70402003462086850ce6080c054804b0336042403981d3226217f417d401380060d3c01f801302960552009c01303f22322009c00b007e052c2bd8685002617746ae40138af60034031857b0016184c009814b0bda00fc342849f0ed2187a009c57b001219c491282ee801700ac1a7800b0c0e15ec2f68df30991002e1a78003002a002c015800d002614d402081e319ae00e40fe80588083002c2a4803b03662c34006834f1882003c0018009040201d48984013801606cc006834f0006010406580af0a92004a020c34f0006005400581b30056003400481eb0a9201540098539016d004e5868009040201d4020400b80a600340058541248e0034029834f0056170c00488c91882080458680030ce60024101829f029e0334121400b801a0d3c01585c3001223246208053040219cc0058b0d0006004c101829f0486053a009c009244a0064275803b092607f4009873f0989014e001802b069e0024912801900ca19ac3a5801300a6076c5f44065801a0d3c0158009219a489400c868503b601948f3806321a60d8c36c8353026a0f64acf8be900ae4ec400981fb24c6177403480fb083501a609e817c80c70024912806280cb076c006834f00560024912869d19ae431c1d0406380aa044465240598012479c29e86a30b3616442638ca319490106007803b0eb1007639e8362801b018c2a28685001a153c288400d8a9e01fc00e806525ea0d3c01d85c700c60024044800d004a1bd400182010f62010434487db0eee0164342808500d228442fe89e280d329fc1074059a79228442fe897a801b002403185c7007602242a2800300d21eac02c807b067a00341349130801b1eac006808080d3002401d806901131a5434883310efe034203fc07f003a01943428003047203742ee407f804a00fa03dc009147601ec5a38b49168601fc5a2407b862a01ec0018bbe80f719ec34487db0fc61ddc3cf8a7f186250cc61b40598b8e016403d8993132e266403fc385031901ee00193c880b3265418a81be803b1514031800900b20194031801d00f6003a00ec06500c6007403dc57b0bda0fec03bc57b26f9007600e928f0f5600ac13e821f0006019497a806300ee007c2b44077851e21a4900832101bd) (ReplayFast.packedGroup 6 0xc1c3c880c906b60124008800f23b606140c181d107ce0d4437380a9006a0b6c1208326800f04fc010801f000e017c01c82450106012201cc02f008204fc191800901ce000491880b900720252003c13f06460024073801f027e1a54017800100420b640318127000d010601f808e803f02cc035806d004204fc191800901ce000491886950fd21cb401f835103b60d8c1a982cd29221274079818100be53cc07c94a3040d000600f8001007b0024042401f80da00f41a4801f0276015429e81db23ce093c94e844c803f00f4036802f007e14f409d81db037606042ab801e807b04bc004813f01b600bc010803f0d2a19dc2ab80e5023e4382013c123004e037a01cc695023a0532017c03f02120024017805f007201b430a80a500764a6494a81330a9615e408882bd00ee00ec1f49299024204fc191803d0306042c740403da53202ca01cc02f00120294033803b00be04fc01f82d900ee01ac05a824520421ccc233402f814a00ec001813f06460024303802f00d6027c0228132805f0294004813f0006019c04f80770a92038c04c402da2ea017a010c03f00ee17fc084401f81ca040200ec02b2095005600194c0800f19dc3f7871b05ee082c07840058522109c2f94001a1820054280931f007e11ec07280010a0a02fc089869d01ea0e541c680052722167c003805f021e025c7f3874b07d20332002c02f003a007c00a8113072a02fc07a909d00024304280931f007e039423d881b1cce00840029225044600b408280b3033e3caa010c0d705963eea00ec015022600fc86084931cf600bc00e812901d22bac1c087e4803b39ec00a81130b260e341ca85050006124c00e401f802a044c1c68395218214140008501263e00fc072847b09263ad473d8007007205ea003c015017e1a7428280010b3e025c56e4001802a02fc00a80010b32044a000c69d218200fc00380011811001e8608015263e01da000c01f0b8e00f48608015000e00fc98f8501004208a4000802f01190006072847b0122000417a8e2c80430e0c8608015000e03d43498501263e00fc07285ff0042283433b834701164a0c157884c8043430400a800701ea14f4280931f007e039423d802f0d2601f402e806f0041007e8608015000e03d4349853d0d3a140498f803f01ca01a405880ad015e19dc6048383005e01f4055806f003e017a01ed0c10d3a00fc60480150a7a4c7c017881a8043031c43d4015805e010400a80510b36164c2cc8141059e22d200ac03f04de430400a8141013d005602080510a0a42740108057002a480400290c1005e0d3c01e401580421414001817d03ca00bc1a78353002a103a02bc1e9226a151c130817c804343040438020807b0e0c55c80e500ba042403b80a500f601ac059869510cd00860018021021a015c1ca874b116a0104923849300ae0e3c1ca8003004204341c68033213a00f42a4805a807b185401e405b80ae12f4001802103ee4274860838f01ca0e0c02486930259015e02880418006124c34e84bf0976050c02081c7034619b42bf805700421e8a02bd0b507b901060a1810d097e1a7400180570082167433695150e95010629e80f5028a00b40208009276101060a18057097612fc29d85352182124c02d816308f6177402083ab013600e20a2c58d028a430401f85dc828712ec25f869d2182254c2d1859d007e00bc0a185dd028b000c2498aeb194607f417c82ee828712ec4a9853d01ea1a7425f85a3005a05049d8402d805a535483a406585ee0b5c03240e38076123419c8121065202cc0c1809101c61b740d340dd807e042205ac03b0a920b64004806d016a03a40a5805f07d202140359007211e119a05ac61900be232411f840d01ba00ec19480830165022e04580b4827f021c03d413d80e21a5a080c11f28ed03f607e8101001504e6245806282674a242b3854b069e0d8c39e8351091d04be0048066818f0fa402f405380a6031a090c12f0242001498480eb81d602ca090c12103664fac0f18539022b0d8c34f80f305120452097c1210006140429a850b0c9e4c0a045c889011504b603b806b00ce551c0594129804e023a022c54b241a01141b340df87c2037a092c3bf01bd048e1cd80de823f13cc06f411d89f2037a08dc5130a81046628984a48223144c203410f8a261022085c513032504162898194801714ac005410387f6002a080c401001503fe2a8800a81fb128400540fb8946002a07ac52f0015017633b805d1a6503c60c483830b1e037a077d0ab13e103b68558a78807f48fc043803e811300240228bce807f48fc01f404f85b20b5c044403f809e00fc004806700be19dc03d8d5100d5005e00b951680bb005c02e4099802e0262075c01701d9030e00b80c281d3005c554404d802e0132018c0170061039e00b823c80fb005c03e40e5802e09ca06ec0170895036e00b8cc481af005c69d40d5802e2602068c0172011033e00b8474819b005c49040cb802e22aa064c017114d031600b881e8183005c49a40bd802e343a05dc01719a502e600b8b0e816f005c5c340b5802e3382059c01712f102c600b89d2815f005c4ed40ad802e2782055c017131502a600b8b3e814f005c5ca40a5802e2a8a04dc01710c9025600b8b12811b005c593408b802e2c82044c0171791020600b8c3c80ff005c46f407b802e)))) (q (q (ReplayFast.packedGroup 5 0x44dc0478027141d0096010800900224cda010d1d7000e0104000801f26120d3c0048a0d0042007401280710056266c5458b4b03060402015c001003e1a349848009141a13ac0098a08804b0004010801f001200444cb8b89247e0a6c5c9904b141a00ac0388101069e547a010c0210022002450340218012009401089e2804b00049848009141a00fc038808e804319d4000868d26120d3c0048a0d007e13ac2ad879f1426002408389fe803f42ac00040178d160002008c80f0001003e6dc8db31b1245446c8400b80e2008c5374007a26e0002002c68d000300141928000800b04bc09f8007000a002c0368121002d0016000800b0cee001419c86950fd21cb4007801f0a924074067801101a5007e33b80050672002c34a87e90e5a001c22280ae801f0ce40028695000e00ec0248a7d00a602f2003c00b0cee001419c86950d361c7c19182f100da00040078617003e001c2a9873d0062082c14980a11031007e0058677000a0004007801d019e0274059400f8cee001419c86950fd61df43f4872d003e0124010800105b219dc0e6800f0206017a010c00b05e20254061929700e9007e34a86770016001419c87e90e5a1e2409c8515002302741f280ab001f0b6433b9195039a08fc016400ba3ae0002002c03f021200bc2ab80210a0617e402f801f006a15ec9268025004213ac2fb80d10bf2017c00f80350022019c5fa857b197a013c154902f005e00140058699047204741dc806101024834115818307ca08fc9df8518801715ec926802b0206002c2f9800f006603ec8484035804200bc2ff811d0175008601085f7006a00ac34f40358bf2017c00f8bf500f600d4398803903061a8403140398ef21c6c06885f900be007c0088067205e1a64030803d26dd00d606885f900be007c0088067205e00d42228060806b00bc01a803909162bd201cc0350bee03442fc805f003e0044033902f005e15ec34c83e50be608fc01c87350e3a48d40c180610f1e00f61c180d5041600c201cc03521ba00ba01ac071005d00c600180eb00c9009e98a874f004d00be017829b014900be2ff8076803f18a40264011843a15ec9268059181900162bd8117042e094c002400f871611fc02c400b81fa002c07d8032800f00fc06280310182012c03f4001825e00bc06e8007099600042ab813f00420384281823500ed001e0048007010a01dc30a806d251200840178009000248c409f86950aae04bc19c87e90e5a1e240249195023608fc5db88c91032017c43f80c0800f002409f832301ce00f4003807300da0024065803f045202dc00080a7027e1a54017802124621fa4396881901b2) (q (ReplayFast.packedGroup 4 0x42ac544848909521dd43969195047e2324000930900822a7c00080112612000c00f834f14760b6434a8a7d0d16171c33b8a2521562a24244800f226e2a72007c6810c3215dc09185b48017000400591d70019002e01f91d7003611ec000801506c6475c09a801b208a00fc00190ab011e002c00b88b900021a348558009002204ac0b2800f003243343818597023200a2007c00321a20664132828704f61a7c0d7800f0126384471b8e0122a238fa00dd309000100560008021007e475c011929908f60d8c1608405054e066400f801106b642ac00a80a3022a06c40db8175238e006c22d808f0016009401582f5008e3a447418d7d038644a2015cda7024a3db200dd077072e0dd41b991a702bd005601091d70012004400d834f005600541cb402b806e008a010c00106c6008c160868d02e245c48218021038222dc199813080470d8c153803f219200fc1b1802b0046475c001801100360e5c1a780092981008e0018001002e171c0c4913706c600fc015800106c600fc1ec91d7161a2b9c157868d09d642ac98483b504ba0224047813d153a29bc54480230246104a00dc001003642ac09b817517d20d2c0af402b854e321a012cea705ea3daa010d1711959007e0008009261228340108a05008600940088a07003e282434684eb247e) (ReplayFast.packedGroup 3 0x46c07f401b8002005c008801f003a060c22286a101d90036000801f0d1a13ac0e4800d0ac200743cc872f08890066000800f003e005c1a380710d2a00543009137069e1a3427581c5003227d41a8801d091e00341b180ff0e790066007801700e2007c1a38695002a18042fc85f705b20064000801f0d1a13ac00889ef13ee0f8c013857b273d0066000868d09d6003c00b8071038a007c1a38695002a17fc00c801d002229aa00cc0010d1a13ac00940178002003c008800b0d1a13ac020896b215625b489b801312e50056000801f0cee1a3427590e0801f000400f930900220d3c51d8a7d001625c4093868d09d6))) (q (ReplayFast.packedGroup 2 0x1040ff80010016001428480070a1a292452584eb00262942006c00301ee287a005c0410002003c1a7913700160004008868d09d628d451e90ab002628da005c00f00e2007c00b83470d2a00543008019001603bc000400b80020064007801700e244dc008834f2612002c1a89289091e00341b1873d0036) (q (ReplayFast.packedGroup 1 0x203c34684eb000e000c006800b0026289a005c00100120014407800d0d1a13ac00383130026283a003c00b00024c240ff40058002002c00480050a1e) (ReplayFast.packedGroup 0 0x1f808f0002002400290ab000e000c03c4007800244dc00080050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33584 : (runProg 6 (evenMask 217) (s33584,get4 s33584 0) p33584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h100 h114 h119 h123 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s33584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4052 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5075 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5466,Z1914,Z1914⟩,⟨(R u62 Z2787 62),Z6912,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5153 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2080,Z5628,Z2080,Z2080⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4480 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5255 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2269,Z5781,Z2269,Z2269⟩,⟨Z3506,Z7293,Z3506,Z3506⟩⟩,⟨⟨Z599,Z4924,Z599,Z599⟩,⟨Z1706,Z5368,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z6749,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3716,Z7614,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4122 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u114 Z910 114),(R (R Z5093 u20 20) u84 84),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1952,Z5503,Z1952,Z1952⟩,⟨Z2848,Z6941,Z2848,Z2848⟩⟩,⟨⟨Z289,Z4288,Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R Z5175 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z5663 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z7124,Z3317,Z3317⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5296,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2330,Z5848,Z2330,Z2330⟩,⟨Z3575,Z7378,Z3575,Z3575⟩⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨(R (R u114 Z2610 114) u122 122),Z6798,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3763,Z7674,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4146 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R (R Z5112 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1976,Z5562,Z1976,Z1976⟩,⟨Z2916,Z6978,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,Z5201,Z1222,Z1222⟩,⟨(R Z2183 u122 122),(R Z5690 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3378,Z7194,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z482 76),Z4616,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 Z1515 62),Z5327,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2396,Z6275,Z2396,Z2396⟩,⟨Z3635,Z7461,Z3635,Z3635⟩⟩,⟨⟨(R Z704 u94 94),Z4983,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1823,Z5423,Z1823,Z1823⟩,⟨(R (R Z2661 u119 119) u123 123),Z6856,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩,⟨Z3826,(R Z7729 u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4180 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1074,Z1074⟩,⟨Z2042,Z5601,Z2042,Z2042⟩,⟨(R u57 Z2943 57),Z7022,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4422 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z5231,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2226 111),Z5736,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3454,Z7265,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4906 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u95 Z1640 95),Z5348,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6675,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3674,Z7508,Z3674,Z3674⟩⟩,⟨⟨Z799,Z5054,Z799,Z799⟩,⟨Z1839,(R Z5445 u100 100),Z1839,Z1839⟩,⟨Z2735,Z6888,Z2735,Z2735⟩,⟨Z3862,Z7828,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5079 u20 20) u84 84),Z859,Z859⟩,⟨Z1922,Z5476,Z1922,Z1922⟩,⟨(R u126 Z2806 126),Z6920,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4244,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5158 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z5635,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),Z7069,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4494 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1378 95),Z5261,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u76 Z2278 76),Z5794,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3524,Z7300,Z3524,Z3524⟩⟩,⟨⟨Z632,Z4934,Z632,Z632⟩,⟨Z1743,Z5373,Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z6759,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3733,Z7635,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4128 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R Z5098 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1961,Z5511,Z1961,Z1961⟩,⟨Z2878,Z6947,Z2878,Z2878⟩⟩,⟨⟨Z293,Z4307,Z293,Z293⟩,⟨(R u71 Z1167 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u46 46),(R Z5669 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3335,(R Z7151 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R Z461 u12 12),Z4559,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1470 u31 31),Z5313,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2339,Z6029,Z2339,Z2339⟩,⟨Z3585,Z7388,Z3585,Z3585⟩⟩,⟨⟨Z679,Z4958,Z679,Z679⟩,⟨Z1803,Z5394,Z1803,Z1803⟩,⟨Z2617,(R Z6805 u119 119),Z2617,Z2617⟩,⟨Z3795,Z7683,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4154 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R (R Z5117 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5582,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2925 u119 119) u128 128),Z6985,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4370,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5208,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2188 u122 122),(R Z5702 u100 100),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3386,(R Z7201 u119 119),Z3386,Z3386⟩⟩,⟨⟨Z491,Z4643,Z491,Z491⟩,⟨(R u62 Z1520 62),Z5331,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6345 u119 119),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3647,(R Z7467 u119 119),Z3647,Z3647⟩⟩,⟨⟨Z758,Z4989,Z758,Z758⟩,⟨Z1827,Z5429,Z1827,Z1827⟩,⟨Z2671,Z6861,Z2671,Z2671⟩,⟨Z3831,(R Z7802 u119 119),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4196,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1078,Z1078⟩,⟨Z2053,Z5606,Z2053,Z2053⟩,⟨(R u57 Z2948 57),(R Z7030 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4434,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5236,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2239 u123 123),Z5750,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3470,(R Z7271 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4910 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1666 1),(R Z5353 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2485 111),Z6714,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3689,Z7520,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5060 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1879,(R Z5451 u100 100),Z1879,Z1879⟩,⟨Z2744,Z6894,Z2744,Z2744⟩,⟨Z3873,(R Z7836 u119 119),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5084 u20 20) u84 84),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1928,Z5481,Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z6927,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z267,(R Z4268 u100 100),Z267,Z267⟩,⟨(R Z1127 u94 94),(R (R Z5163 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),Z5648,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7077,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4520,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5273,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2289 u100 100),Z5811,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3533,Z7332,Z3533,Z3533⟩⟩,⟨⟨(R Z647 u79 79),Z4939,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1756,Z5378,Z1756,Z1756⟩,⟨(R u114 Z2593 114),Z6774,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3739,Z7641,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4134 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R (R Z5103 u20 20) u84 84) u100 100),Z958,Z958⟩,⟨Z1966,(R Z5522 u100 100),Z1966,Z1966⟩,⟨Z2885,Z6957,Z2885,Z2885⟩⟩,⟨⟨Z297,(R Z4324 u100 100),Z297,Z297⟩,⟨Z1197,Z5193,Z1197,Z1197⟩,⟨Z2166,(R Z5676 u100 100),Z2166,Z2166⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨Z472,Z4580,Z472,Z472⟩,⟨(R u95 Z1485 95),Z5317,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2382 126),Z6057,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3593,Z7418,Z3593,Z3593⟩⟩,⟨⟨Z687,(R Z4967 u100 100),Z687,Z687⟩,⟨(R Z1814 u100 100),Z5401,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2625,Z6812,Z2625,Z2625⟩,⟨Z3803,Z7708,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R (R Z5122 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5590 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2930 u128 128),(R Z6991 u119 119),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4379,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),Z5212,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2212 u47 47),Z5714,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3422,Z7227,Z3422,Z3422⟩⟩,⟨⟨(R Z517 u12 12),Z4660,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5338,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6509,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3656,(R Z7473 u119 119),Z3656,Z3656⟩⟩,⟨⟨(R Z779 u12 12),(R Z5000 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1831,Z5434,Z1831,Z1831⟩,⟨(R (R Z2689 u20 20) u50 50),Z6869,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,⟨Z3839,Z7813,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4204,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1088,(R (R Z5143 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2064,Z5615,Z2064,Z2064⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7046,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4455,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,Z5240,Z1288,Z1288⟩,⟨Z2245,Z5758,Z2245,Z2245⟩,⟨Z3489,(R Z7277 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4914 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1692 65),(R Z5358 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6723,Z2495,Z2495⟩,⟨Z3694,Z7557,Z3694,Z3694⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5064 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z5456,Z1897,Z1897⟩,⟨(R (R Z2769 u119 119) u125 125),Z6899,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,⟨Z3877,(R Z7848 u119 119),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z899 114),(R (R Z5089 u20 20) u84 84),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1948 u46 46),Z5486,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2826,Z6934,Z2826,Z2826⟩⟩,⟨⟨Z285,Z4279,Z285,Z285⟩,⟨(R u7 Z1135 7),(R (R Z5169 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5658 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),(R Z7117 u119 119),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4539,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1407 28),Z5288,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5821,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3550,Z7339,Z3550,Z3550⟩⟩,⟨⟨Z652,Z4943,Z652,Z652⟩,⟨Z1765,Z5383,Z1765,Z1765⟩,⟨(R u114 Z2602 114),Z6786,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3759,Z7669,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4139 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z5107 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1972,Z5540,Z1972,Z1972⟩,⟨(R Z2899 u64 64),Z6971,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4336,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u20 20),Z5197,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2173,(R Z5684 u100 100),Z2173,Z2173⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z478 76),Z4592,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 Z1507 62),Z5322,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2390 126),Z6151,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,Z7437,Z3613,Z3613⟩⟩,⟨⟨(R Z699 u94 94),(R Z4979 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1819,Z5415,Z1819,Z1819⟩,⟨Z2643,Z6824,Z2643,Z2643⟩,⟨Z3821,Z7723,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4172 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1067,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1067,Z1067⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5595 u100 100),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2938 57),(R Z7015 u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,Z4407,Z334,Z334⟩,⟨(R u57 Z1242 57),Z5218,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z5729,Z2219,Z2219⟩,⟨Z3430,Z7241,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z523 76),Z4716,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u95 (R Z1600 u79 79) 95),Z5343,(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩,⟨Z2472,Z6527,Z2472,Z2472⟩,⟨Z3668,(R Z7485 u119 119),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z795 76),Z5039,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1835,Z5439,Z1835,Z1835⟩,⟨(R u114 Z2694 114),Z6884,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3858,(R Z7822 u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4216,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1102,(R (R Z5148 u20 20) u84 84),Z1102,Z1102⟩,⟨Z2076,Z5622,Z2076,Z2076⟩,⟨(R u57 Z3020 57),Z7055,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4472 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,Z5245,Z1322,Z1322⟩,⟨Z2253,Z5766,Z2253,Z2253⟩,⟨Z3500,Z7285,Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4919 u20 20) u84 84),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1700 65),Z5363,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6732,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3710,Z7607,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5070 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,Z5461,Z1903,Z1903⟩,⟨(R u62 Z2774 62),Z6906,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5471,Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z6916 u119 119),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4228,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R Z5154 u20 20) u84 84),Z1112,Z1112⟩,⟨(R Z2081 u100 100),Z5630,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3034 57),Z7063,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z386,(R Z4483 u100 100),Z386,Z386⟩,⟨Z1341,(R Z5256 u100 100),Z1341,Z1341⟩,⟨Z2271,Z5783,Z2271,Z2271⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩,⟨⟨Z609,(R Z4925 u100 100),Z609,Z609⟩,⟨Z1712,Z5369,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,(R Z7622 u119 119),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4124 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u84 84),(R (R Z5094 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1953,Z5504,Z1953,Z1953⟩,⟨(R Z2849 u63 63),Z6942,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z290,Z4300,Z290,Z290⟩,⟨(R u71 Z1158 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5664 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z7127 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z447,Z4554,Z447,Z447⟩,⟨Z1447,Z5307,Z1447,Z1447⟩,⟨(R u111 Z2332 111),Z5850,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3581,Z7379,Z3581,Z3581⟩⟩,⟨⟨(R Z675 u46 46),Z4953,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1790,Z5390,Z1790,Z1790⟩,⟨(R (R u114 Z2611 114) u122 122),Z6799,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3764,Z7678,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4150 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,(R (R Z5113 u20 20) u84 84),Z1028,Z1028⟩,⟨Z1977,Z5564,Z1977,Z1977⟩,⟨Z2917,Z6980,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z317 7),Z4356,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,Z5204,Z1223,Z1223⟩,⟨(R Z2185 u122 122),(R Z5691 u100 100),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3380,Z7195,Z3380,Z3380⟩⟩,⟨⟨Z483,Z4624,Z483,Z483⟩,⟨(R u62 Z1516 62),(R Z5328 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u111 Z2428 111),Z6305,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3642,Z7463,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),Z4984,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,Z5424,Z1824,Z1824⟩,⟨(R Z2663 u123 123),Z6857,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3827,Z7798,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1075,Z1075⟩,⟨Z2044,Z5603,Z2044,Z2044⟩,⟨(R u57 Z2945 57),Z7023,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4427,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2228 111),Z5745,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3456,Z7266,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4907 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5349,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u111 Z2481 111),Z6683,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3675,Z7510,Z3675,Z3675⟩⟩,⟨⟨Z800,(R (R Z5057 u20 20) u84 84),Z800,Z800⟩,⟨Z1844,(R Z5446 u100 100),Z1844,Z1844⟩,⟨Z2740,Z6889,Z2740,Z2740⟩,⟨Z3863,(R Z7829 u119 119),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4072,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5080 u20 20) u84 84),Z864,Z864⟩,⟨Z1923,Z5477,Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z6924,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5160 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z5636,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z7070,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4499 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1379 95),Z5264,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u76 Z2281 76),Z5798,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3527,Z7302,Z3527,Z3527⟩⟩,⟨⟨Z635,Z4935,Z635,Z635⟩,⟨(R u114 Z1744 114),Z5374,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2589 114),Z6760,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3735,Z7636,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4130 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R (R Z5099 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨Z2881,Z6951,Z2881,Z2881⟩⟩,⟨⟨Z294,Z4308,Z294,Z294⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5187 u20 20) u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2161 u46 46),(R Z5670 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,Z7153,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z467 76),Z4564,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1471 u31 31),Z5314,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2346 u125 125),Z6031,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3586,Z7390,Z3586,Z3586⟩⟩,⟨⟨Z680,Z4959,Z680,Z680⟩,⟨Z1805,Z5395,Z1805,Z1805⟩,⟨Z2619,Z6806,Z2619,Z2619⟩,⟨Z3799,(R Z7684 u119 119),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4156 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z5118 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5587 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2926 u119 119) u128 128),Z6987,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4372,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1230 u84 84),Z5209,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2189,(R Z5703 u100 100),Z2189,Z2189⟩,⟨Z3388,Z7207,Z3388,Z3388⟩⟩,⟨⟨Z493,Z4644,Z493,Z493⟩,⟨(R u95 Z1580 95),Z5335,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6383,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3649,Z7469,Z3649,Z3649⟩⟩,⟨⟨Z762,(R Z4992 u100 100),Z762,Z762⟩,⟨Z1828,(R Z5431 u100 100),Z1828,Z1828⟩,⟨Z2672,Z6864,Z2672,Z2672⟩,⟨Z3833,Z7808,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R Z5138 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2055,Z5608,Z2055,Z2055⟩,⟨(R u121 Z2961 121),Z7032,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4440,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),Z5237,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5753,Z2242,Z2242⟩,⟨Z3471,Z7272,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4911 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z5354 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2487 111),Z6715,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3690,Z7541,Z3690,Z3690⟩⟩,⟨⟨Z804,(R (R (R Z5061 u20 20) u84 84) u100 100),Z804,Z804⟩,⟨Z1893,(R Z5452 u100 100),Z1893,Z1893⟩,⟨Z2764,Z6895,Z2764,Z2764⟩,⟨Z3874,(R Z7839 u119 119),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4091,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z889 u50 50),(R (R Z5085 u20 20) u84 84),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1931,Z5483,Z1931,Z1931⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6928,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z268,Z4272,Z268,Z268⟩,⟨(R Z1128 u94 94),(R (R Z5165 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z5650,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7081 u119 119),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4523,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1395 28),Z5275,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨Z3545,Z7336,Z3545,Z3545⟩⟩,⟨⟨(R Z649 u79 79),(R Z4940 u100 100),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u114 Z1757 114),Z5379,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2596 114),Z6775,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3741,Z7662,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4136 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R (R Z5104 u20 20) u84 84),Z961,Z961⟩,⟨Z1968,(R Z5528 u100 100),Z1968,Z1968⟩,⟨Z2888,(R Z6958 u119 119),Z2888,Z2888⟩⟩,⟨⟨Z298,Z4328,Z298,Z298⟩,⟨(R Z1203 u20 20),Z5194,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2167,(R Z5677 u100 100),Z2167,Z2167⟩,⟨Z3355,Z7163,Z3355,Z3355⟩⟩,⟨⟨Z473,Z4583,Z473,Z473⟩,⟨(R u95 Z1487 95),Z5318,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2384 126),Z6081,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3594,Z7423,Z3594,Z3594⟩⟩,⟨⟨Z689,Z4969,Z689,Z689⟩,⟨(R Z1815 u100 100),Z5410,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2632,Z6813,Z2632,Z2632⟩,⟨Z3805,Z7713,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4164 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,(R (R Z5123 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R Z5591 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2933 57),Z7009,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4383,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),Z5213,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2213,Z5715,Z2213,Z2213⟩,⟨Z3425,Z7231,Z3425,Z3425⟩⟩,⟨⟨(R Z518 u12 12),Z4664,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5340 u100 100),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6513,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3661,Z7479,Z3661,Z3661⟩⟩,⟨⟨(R Z780 u12 12),Z5010,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1832,Z5435,Z1832,Z1832⟩,⟨(R (R Z2690 u20 20) u50 50),Z6874,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,⟨Z3840,(R Z7814 u119 119),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4208 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1098,(R (R Z5144 u20 20) u84 84),Z1098,Z1098⟩,⟨Z2070,Z5618,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7048,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4456,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1291 28),Z5242,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2247,Z5759,Z2247,Z2247⟩,⟨Z3493,Z7278,Z3493,Z3493⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4916 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1694 65),(R Z5359 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2506 u128 128),Z6724,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3696,Z7562,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5066 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z5457,Z1898,Z1898⟩,⟨(R Z2770 u125 125),(R Z6900 u119 119),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3878,(R Z7851 u119 119),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R (R (R Z5090 u20 20) u84 84) u100 100),Z907,Z907⟩,⟨(R Z1949 u46 46),Z5490,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2828,Z6935,Z2828,Z2828⟩⟩,⟨⟨Z286,Z4282,Z286,Z286⟩,⟨(R u7 Z1139 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z5659 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7120,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4540,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5290,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R Z2320 u46 46),Z5832,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3566,Z7346,Z3566,Z3566⟩⟩,⟨⟨Z653,Z4947,Z653,Z653⟩,⟨Z1773,Z5385,Z1773,Z1773⟩,⟨(R u114 Z2605 114),Z6788,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3760,Z7671,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4140 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R (R Z5108 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1973,Z5547,Z1973,Z1973⟩,⟨(R Z2900 u64 64),Z6974,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4338,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,Z5198,Z1210,Z1210⟩,⟨Z2175,(R Z5685 u100 100),Z2175,Z2175⟩,⟨Z3373,Z7183,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z479 76),Z4596,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1509 62),Z5323,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),Z6213,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3619,Z7439,Z3619,Z3619⟩⟩,⟨⟨(R Z701 u94 94),Z4980,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1820,Z5418,Z1820,Z1820⟩,⟨Z2649,Z6831,Z2649,Z2649⟩,⟨Z3823,Z7725,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1070,Z1070⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5596 u100 100),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2939 57),Z7017,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4408,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5219,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2220 111),Z5730,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3441,Z7243,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z529 76),Z4724,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1606,Z5344,Z1606,Z1606⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6639,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3670,Z7493,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z796 76),Z5040,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1836,Z5440,Z1836,Z1836⟩,⟨(R u114 Z2703 114),Z6885,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3859,Z7823,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4220,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1103,(R (R Z5149 u20 20) u84 84),Z1103,Z1103⟩,⟨(R Z2077 u100 100),Z5623,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3021 57),Z7056,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4474 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5247 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2254,Z5770,Z2254,Z2254⟩,⟨Z3501,(R Z7286 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4921,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1701 65),Z5364,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6733,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3712,Z7608,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5071 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨(R u62 Z2780 62),Z6909,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5077 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z5473,Z1920,Z1920⟩,⟨(R u126 Z2800 126),Z6918,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4239,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5155 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2082 u100 100),Z5633,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3071,Z7064,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4484 u100 100),Z387,Z387⟩,⟨(R u28 Z1349 28),Z5258,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2272 76),Z5784,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3519,Z7295,Z3519,Z3519⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨Z1723,Z5370,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6756,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,Z7625,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4126 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R (R Z5095 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,Z5506,Z1955,Z1955⟩,⟨(R Z2850 u63 63),(R Z6945 u119 119),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z291,Z4304,Z291,Z291⟩,⟨(R u71 Z1161 71),(R (R Z5183 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z5665 u100 100),Z2131,Z2131⟩,⟨Z3325,Z7145,Z3325,Z3325⟩⟩,⟨⟨Z458,Z4555,Z458,Z458⟩,⟨Z1455,Z5308,Z1455,Z1455⟩,⟨(R u111 Z2334 111),Z5863,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3582,(R Z7382 u119 119),Z3582,Z3582⟩⟩,⟨⟨(R Z676 u46 46),(R Z4954 u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1791,Z5392,Z1791,Z1791⟩,⟨(R (R u114 Z2612 114) u122 122),Z6800,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3784,Z7680,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4151 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z5570,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2920,(R Z6981 u119 119),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z318 71),Z4360,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,Z5205,Z1224,Z1224⟩,⟨(R Z2186 u122 122),(R Z5699 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3382,Z7197,Z3382,Z3382⟩⟩,⟨⟨Z485,Z4635,Z485,Z485⟩,⟨(R u62 Z1518 62),Z5329,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6329,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3644,Z7464,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),Z4986,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z5427,Z1825,Z1825⟩,⟨(R (R Z2665 u119 119) u123 123),Z6858,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,⟨Z3829,Z7799,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4184 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1076,Z1076⟩,⟨Z2047,Z5604,Z2047,Z2047⟩,⟨(R u57 Z2946 57),Z7027,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4428,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5233,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z5747,Z2230,Z2230⟩,⟨Z3458,Z7267,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4908 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨(R u111 Z2482 111),Z6695,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3677,Z7517,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5058 u20 20) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1871,(R Z5447 u100 100),Z1871,Z1871⟩,⟨Z2741,Z6890,Z2741,Z2741⟩,⟨Z3866,(R Z7832 u119 119),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4076 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R (R Z5081 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z5478,Z1924,Z1924⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6925,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4256,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5161 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),Z5643,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7074,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4500 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5265,Z1381,Z1381⟩,⟨(R u76 Z2284 76),Z5799,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3528,Z7303,Z3528,Z3528⟩⟩,⟨⟨Z644,Z4937,Z644,Z644⟩,⟨(R u114 Z1746 114),Z5375,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2590 114),Z6764,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3737,Z7638,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4131 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R Z5100 u20 20) u84 84),Z943,Z943⟩,⟨Z1963,Z5517,Z1963,Z1963⟩,⟨Z2882,Z6954,Z2882,Z2882⟩⟩,⟨⟨Z295,Z4318,Z295,Z295⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5188 u20 20) u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2162 u46 46),(R Z5672 u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3351,Z7154,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z469 76),Z4575,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1472,(R Z5315 u100 100),Z1472,Z1472⟩,⟨(R u126 Z2377 126),Z6039,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3589,Z7393,Z3589,Z3589⟩⟩,⟨⟨Z683,Z4963,Z683,Z683⟩,⟨Z1808,Z5399,Z1808,Z1808⟩,⟨Z2620,Z6810,Z2620,Z2620⟩,⟨Z3800,Z7705,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4158 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5119 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5588 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u119 119) u128 128),Z6988,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4375 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R Z5210 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,(R Z5705 u100 100),Z2198,Z2198⟩,⟨Z3390,Z7210,Z3390,Z3390⟩⟩,⟨⟨(R Z514 u12 12),Z4656,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1581 95),Z5336,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u111 Z2438 111),Z6429,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3651,Z7470,Z3651,Z3651⟩⟩,⟨⟨Z773,(R Z4993 u100 100),Z773,Z773⟩,⟨Z1829,Z5432,Z1829,Z1829⟩,⟨Z2674,Z6865,Z2674,Z2674⟩,⟨Z3835,Z7810,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4202,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,(R (R Z5140 u20 20) u84 84),Z1080,Z1080⟩,⟨Z2058,Z5610,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z7033 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4450,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),Z5238,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z5754,Z2243,Z2243⟩,⟨Z3472,Z7273,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4912 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1675 1),(R Z5355 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u111 Z2489 111),Z6716,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3691,Z7547,Z3691,Z3691⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5062 u20 20) u84 84),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨(R (R Z2766 u119 119) u125 125),Z6896,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,⟨Z3875,Z7844,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R (R Z5086 u20 20) u84 84),Z895,Z895⟩,⟨Z1937,Z5484,Z1937,Z1937⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6932,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z269,Z4275,Z269,Z269⟩,⟨Z1129,(R (R Z5167 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5654 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7107,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1398 28),Z5283,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5819,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩,⟨⟨Z650,Z4941,Z650,Z650⟩,⟨(R u114 Z1758 114),Z5380,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2598 114),Z6780,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3756,Z7663,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4137 u20 20) u84 84),Z35,Z35⟩,⟨(R Z964 u84 84),(R (R Z5105 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1969,(R Z5530 u100 100),Z1969,Z1969⟩,⟨Z2894,Z6963,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z304 7),Z4332,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z5195,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2169,(R Z5678 u100 100),Z2169,Z2169⟩,⟨Z3357,Z7165,Z3357,Z3357⟩⟩,⟨⟨Z476,Z4584,Z476,Z476⟩,⟨(R (R Z1498 u94 94) u125 125),Z5319,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z6085,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3595,(R Z7433 u119 119),Z3595,Z3595⟩⟩,⟨⟨Z693,Z4975,Z693,Z693⟩,⟨(R Z1816 u100 100),Z5412,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2634,Z6814,Z2634,Z2634⟩,⟨Z3806,Z7714,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4170 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,(R (R Z5124 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5593 u100 100),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2935 57),Z7011,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4387,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨(R u111 Z2216 111),Z5722,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3427,(R Z7237 u119 119),Z3427,Z3427⟩⟩,⟨⟨Z519,Z4668,Z519,Z519⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5341,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6515,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3663,(R Z7482 u119 119),Z3663,Z3663⟩⟩,⟨⟨(R Z783 u12 12),Z5019,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1833,Z5436,Z1833,Z1833⟩,⟨(R Z2691 u20 20),Z6876,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3841,Z7818,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4211,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1100,(R (R Z5145 u20 20) u84 84),Z1100,Z1100⟩,⟨Z2071,Z5620,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7052 u119 119),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4458,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),Z5243,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z5764,Z2248,Z2248⟩,⟨Z3495,(R Z7282 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4917 u20 20) u84 84),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1695 65),(R Z5360 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6725,Z2507,Z2507⟩,⟨Z3707,Z7583,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5068 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,Z5459,Z1900,Z1900⟩,⟨(R (R Z2771 u119 119) u125 125),Z6902,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z908 114),(R (R Z5091 u20 20) u84 84),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1950 u46 46),Z5491,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2829,Z6938,Z2829,Z2829⟩⟩,⟨⟨Z287,Z4283,Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z5660 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z7121,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4543,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5294,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u111 Z2323 111),Z5833,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3569,Z7372,Z3569,Z3569⟩⟩,⟨⟨Z654,Z4949,Z654,Z654⟩,⟨Z1787,Z5386,Z1787,Z1787⟩,⟨(R (R u114 Z2607 114) u122 122),Z6791,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3761,(R Z7672 u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R Z5110 u20 20) u84 84),Z969,Z969⟩,⟨Z1974,Z5549,Z1974,Z1974⟩,⟨(R Z2902 u64 64),Z6976,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1212,Z5199,Z1212,Z1212⟩,⟨Z2177,(R Z5688 u100 100),Z2177,Z2177⟩,⟨Z3375,Z7189,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z480 76),Z4607,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 Z1510 62),Z5324,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z6245,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,Z7440,Z3620,Z3620⟩⟩,⟨⟨(R Z702 u94 94),Z4981,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1821,Z5420,Z1821,Z1821⟩,⟨Z2655,Z6832,Z2655,Z2655⟩,⟨Z3824,(R Z7726 u119 119),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4178 u20 20) u84 84),Z87,Z87⟩,⟨Z1072,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1072,Z1072⟩,⟨Z2030,Z5598,Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7018,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4415,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5222,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 Z2222 111),Z5734,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3451,Z7244,Z3451,Z3451⟩⟩,⟨⟨Z535,(R (R Z4904 u20 20) u84 84),Z535,Z535⟩,⟨(R u28 Z1623 28),Z5345,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6653,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3671,Z7496,Z3671,Z3671⟩⟩,⟨⟨(R u76 Z797 76),Z5049,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1837,(R Z5443 u100 100),Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u100 100),Z6886,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3860,Z7825,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,Z4223,Z194,Z194⟩,⟨Z1106,(R (R Z5150 u20 20) u84 84),Z1106,Z1106⟩,⟨(R Z2078 u100 100),Z5625,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3022 57),Z7060,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4476 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5249 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2256,Z5771,Z2256,Z2256⟩,⟨Z3503,Z7288,Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4922,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1703 65),Z5365,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6743,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3713,Z7612,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5073 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1909,Z5464,Z1909,Z1909⟩,⟨(R u62 Z2781 62),Z6910,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4060,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5078 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,Z5474,Z1921,Z1921⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6919,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4240,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z5157 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨(R u28 Z3091 28),Z7068,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4488 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1367 u31 31),Z5260,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u76 Z2275 76),Z5786,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3521,Z7299,Z3521,Z3521⟩⟩,⟨⟨Z620,Z4933,Z620,Z620⟩,⟨(R Z1735 u50 50),Z5371,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2550 121),Z6757,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3722,Z7628,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4127 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5097 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z5509 u100 100),Z1957,Z1957⟩,⟨(R Z2851 u63 63),Z6946,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z292,Z4305,Z292,Z292⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5184 u20 20) u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2157 u46 46),(R Z5668 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R Z1469 u31 31),Z5310,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u111 Z2336 111),Z5869,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3583,Z7384,Z3583,Z3583⟩⟩,⟨⟨(R Z677 u46 46),Z4955,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1802,Z5393,Z1802,Z1802⟩,⟨Z2613,Z6801,Z2613,Z2613⟩,⟨Z3789,(R Z7681 u119 119),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4152 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R (R Z5116 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5581,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2923,Z6984,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z319 71),Z4364,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,Z5206,Z1228,Z1228⟩,⟨(R Z2187 u122 122),(R Z5700 u100 100),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3385,Z7198,Z3385,Z3385⟩⟩,⟨⟨Z486,Z4636,Z486,Z486⟩,⟨(R u62 Z1519 62),Z5330,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u111 Z2432 111),Z6331,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3645,Z7466,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),Z4988,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,Z5428,Z1826,Z1826⟩,⟨Z2666,Z6859,Z2666,Z2666⟩,⟨Z3830,Z7801,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4192,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1077,Z1077⟩,⟨Z2052,Z5605,Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z7029,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4432,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5235 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2233 111),Z5748,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3469,Z7268,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1663 1),(R Z5352 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2484 111),Z6713,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3679,Z7518,Z3679,Z3679⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5059 u20 20) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1873,(R Z5450 u100 100),Z1873,Z1873⟩,⟨Z2743,Z6893,Z2743,Z2743⟩,⟨Z3868,Z7835,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5083 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1925,Z5479,Z1925,Z1925⟩,⟨(R u126 Z2812 126),Z6926,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z247,(R Z4267 u100 100),Z247,Z247⟩,⟨(R Z1126 u94 94),(R (R Z5162 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2100 57),Z5647,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3121 u92 92) u122 122) u123 123),Z7075,(R (R (R Z3121 u92 92) u122 122) u123 123),(R (R (R Z3121 u92 92) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),Z4516,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1384 95),Z5266,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u76 Z2287 76),Z5800,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3531,(R Z7319 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R Z646 u79 79),Z4938,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u114 Z1755 114),Z5377,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2592 114),Z6767,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3738,Z7639,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4132 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R Z5102 u20 20) u84 84),Z954,Z954⟩,⟨Z1965,Z5519,Z1965,Z1965⟩,⟨Z2884,Z6955,Z2884,Z2884⟩⟩,⟨⟨Z296,(R Z4322 u100 100),Z296,Z296⟩,⟨Z1182,(R (R Z5190 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2164,(R Z5673 u100 100),Z2164,Z2164⟩,⟨Z3352,(R Z7157 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z470 76),Z4576,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u95 Z1484 95),Z5316,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2380 126),Z6053,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,Z7406,Z3591,Z3591⟩⟩,⟨⟨Z685,Z4966,Z685,Z685⟩,⟨(R Z1813 u100 100),Z5400,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2623,Z6811,Z2623,Z2623⟩,⟨Z3801,Z7707,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4160 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R (R Z5120 u20 20) u84 84),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z5589 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2929 u119 119) u128 128),Z6990,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4376 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,Z5211,Z1232,Z1232⟩,⟨(R Z2210 u47 47),Z5713,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3415,(R Z7214 u119 119),Z3415,Z3415⟩⟩,⟨⟨(R Z515 u12 12),Z4659,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5337,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6507,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3653,Z7472,Z3653,Z3653⟩⟩,⟨⟨Z774,(R Z4998 u100 100),Z774,Z774⟩,⟨Z1830,Z5433,Z1830,Z1830⟩,⟨Z2683,Z6867,Z2683,Z2683⟩,⟨Z3837,(R Z7811 u119 119),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,Z4203,Z141,Z141⟩,⟨Z1082,(R (R Z5141 u20 20) u84 84),Z1082,Z1082⟩,⟨Z2059,Z5612,Z2059,Z2059⟩,⟨(R u121 Z2963 121),Z7042,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4454,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1282,Z5239,Z1282,Z1282⟩,⟨Z2244,Z5757,Z2244,Z2244⟩,⟨Z3488,Z7274,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4913 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1689 65),(R Z5356 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z6718,Z2491,Z2491⟩,⟨Z3692,Z7548,Z3692,Z3692⟩⟩,⟨⟨Z811,(R (R Z5063 u20 20) u84 84),Z811,Z811⟩,⟨Z1895,Z5455,Z1895,Z1895⟩,⟨(R (R Z2767 u119 119) u125 125),Z6897,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,⟨Z3876,(R Z7845 u119 119),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z897 114),(R (R Z5088 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1945 u46 46),Z5485,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z2818 126),Z6933,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,Z4276,Z270,Z270⟩,⟨(R u7 Z1132 7),(R (R Z5168 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z5655 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3183 62),Z7111,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4528,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1401 28),Z5287,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5820,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3547,Z7338,Z3547,Z3547⟩⟩,⟨⟨(R Z651 u79 79),Z4942,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1760 u100 100),Z5382,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u114 Z2599 114),Z6785,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3758,Z7668,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4138 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R Z5106 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,Z5532,Z1971,Z1971⟩,⟨Z2897,Z6966,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z305 7),Z4334,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,(R Z5196 u100 100),Z1206,Z1206⟩,⟨Z2171,(R Z5683 u100 100),Z2171,Z2171⟩,⟨Z3359,(R Z7166 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z477 76),Z4591,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1504 62),Z5320,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2388 126),Z6087,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3596,Z7436,Z3596,Z3596⟩⟩,⟨⟨Z696,Z4977,Z696,Z696⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨Z2642,(R Z6817 u119 119),Z2642,Z2642⟩,⟨Z3818,(R Z7717 u119 119),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4171 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1064,(R (R Z5125 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u71 Z2016 71),(R Z5594 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2936 57),Z7012,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4391,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),Z5215,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z5728,Z2217,Z2217⟩,⟨Z3428,Z7240,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z522 76),Z4712,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5342,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2454,Z6519,Z2454,Z2454⟩,⟨Z3665,Z7484,Z3665,Z3665⟩⟩,⟨⟨(R Z784 u12 12),Z5027,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1834,Z5438,Z1834,Z1834⟩,⟨(R u114 Z2693 114),Z6879,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3854,Z7821,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4212,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1101,(R (R Z5146 u20 20) u84 84),Z1101,Z1101⟩,⟨Z2072,Z5621,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7054,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4469 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1313,Z5244,Z1313,Z1313⟩,⟨Z2250,Z5765,Z2250,Z2250⟩,⟨Z3498,Z7283,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4918 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1698 65),(R Z5361 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6726,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,Z7605,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5069 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5460,Z1902,Z1902⟩,⟨Z2772,Z6903,Z2772,Z2772⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z909 114),(R (R Z5092 u20 20) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1951,Z5492,Z1951,Z1951⟩,⟨(R Z2847 u63 63),Z6939,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z288,Z4284,Z288,Z288⟩,⟨(R u7 Z1145 7),(R (R Z5174 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5661 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7123,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z436,Z4544,Z436,Z436⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5295,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R u111 Z2325 111),Z5843,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3570,Z7377,Z3570,Z3570⟩⟩,⟨⟨Z657,Z4950,Z657,Z657⟩,⟨Z1788,Z5387,Z1788,Z1788⟩,⟨(R (R u114 Z2608 114) u122 122),Z6794,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3762,Z7673,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5111 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨(R Z2904 u64 64),Z6977,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4344,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,Z5200,Z1217,Z1217⟩,⟨Z2180,(R Z5689 u100 100),Z2180,Z2180⟩,⟨Z3376,Z7191,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z481 76),Z4614,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1513 62),Z5325,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2394 126),Z6247,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3632,(R Z7443 u119 119),Z3632,Z3632⟩⟩,⟨⟨(R Z703 u94 94),Z4982,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1822,Z5422,Z1822,Z1822⟩,⟨(R (R Z2660 u119 119) u123 123),Z6834,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩,⟨Z3825,Z7728,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4179 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1073,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1073,Z1073⟩,⟨Z2041,Z5599,Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z7021 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4416,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z5223 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z5735,Z2224,Z2224⟩,⟨Z3452,(R Z7247 u119 119),Z3452,Z3452⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4905 u20 20) u84 84),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5347,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6673,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3672,(R Z7500 u119 119),Z3672,Z3672⟩⟩,⟨⟨Z798,Z5052,Z798,Z798⟩,⟨Z1838,(R Z5444 u100 100),Z1838,Z1838⟩,⟨Z2719,Z6887,Z2719,Z2719⟩,⟨Z3861,(R Z7826 u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5152 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z2079 u100 100),Z5627,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3032 57),Z7061,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4478 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5254 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2259,Z5772,Z2259,Z2259⟩,⟨Z3505,(R Z7289 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4923,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1704 65),Z5366,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6748,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3715,Z7613,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5074 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5465,Z1911,Z1911⟩,⟨(R u62 Z2786 62),Z6911,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33584 ok33584)
