import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s16339 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1053967664244621384) (lf 155659) (lf 155659)) (lf 97318390292621) (lf 6510272537) (lf 12214919222)) (node (node (lf 14026940557) (lf 7674737322161552801800) (lf 14026940557) (lf 14026940557)) (lf 135252682399910) (lf 15772442787) (lf 981868289704280088)) (node (node (lf 981886983818403986) (lf 7674728328156437577760) (lf 981886983818403986) (lf 981886983818403986)) (lf 125358017388738) (lf 13651122103079349665842) (lf 954855488033030184)) (node (lf 99517413531813) (lf 5436465223) (lf 3547567) (lf 963869284357554228))) (node (node (node (lf 319495) (lf 13691191372) (lf 319495) (lf 319495)) (lf 11879702695) (lf 12765570287955625001034) (lf 6346382606463792283672)) (node (node (lf 29139004497941) (lf 7674737324360576057356) (lf 29139004497941) (lf 29139004497941)) (lf 104466155454634) (lf 16040927399) (lf 774704905868115996)) (node (node (lf 2214846487) (lf 7305703380186586021930) (lf 2214846487) (lf 2214846487)) (lf 57729796874311) (lf 2023639) (lf 100067101294636)) (node (lf 12282306727) (lf 16040845519) (lf 3440987) (lf 12214403126))) (node (node (node (lf 81000834017446539126980612) (lf 981902374564741206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11879653521) (lf 6510321741) (lf 810731500642664472)) (node (node (lf 954862087519248530) (lf 1071950177184858134) (lf 954862087519248530) (lf 954862087519248530)) (lf 12819292319) (lf 66527500738601) (lf 8043735265026314502172)) (node (node (lf 88521357631641) (lf 7674755369545411149892) (lf 88521357631641) (lf 88521357631641)) (lf 50033081294923) (lf 3195149) (lf 981879283209945132)) (node (lf 128104447402121) (lf 14295916739) (lf 3359091) (lf 128655075131446))) (node (node (node (lf 1695889) (lf 15704342624) (lf 1695889) (lf 1695889)) (lf 3557072917) (lf 1004422578034032798) (lf 963853888912949272)) (node (node (lf 87971199090824) (lf 1071965570347876374) (lf 87971199090824) (lf 87971199090824)) (lf 15235342531) (lf 7315742765) (lf 774711501327269928)) (node (lf 15235080355) (lf 1679437) (lf 3244321) (lf 837768494790950964)) (node (lf 129205167038635) (lf 14295793812) (lf 3441023) (lf 1026937269984591944)))) (node (node (node (node (lf 1335431) (lf 128650914381896) (lf 1335431) (lf 1335431)) (lf 96768634470540) (lf 6510256201) (lf 9060679752)) (node (node (lf 11879587985) (lf 882782497342144524) (lf 11879587985) (lf 11879587985)) (lf 8120623145) (lf 107598678076771388835266596) (lf 125354526933016)) (node (node (lf 15944730714125) (lf 8781541979780278698016) (lf 15944730714125) (lf 15944730714125)) (lf 12027628456416746422278) (lf 1859795) (lf 11275075624)) (node (lf 810742502202319010) (lf 6375989319) (lf 3227975) (lf 981883682867068980))) (node (node (node (lf 1630343) (lf 981901273442500692) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 122610245066907) (lf 756688306724732952)) (node (node (lf 99516071190675) (lf 8191102047635353419796) (lf 99516071190675) (lf 99516071190675)) (lf 4094124085) (lf 15235342503) (lf 810733701276532764)) (node (node (lf 4228112407) (lf 7305766433879904206896) (lf 4228112407) (lf 4228112407)) (lf 57729259986953) (lf 991337) (lf 954857684640268332)) (node (lf 1384489) (lf 101553310987325458780586000) (lf 3514795) (lf 8412670160794827784246))) (node (node (node (lf 112711552966797) (lf 117655798022230) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 6241755165) (lf 8412526029114077249560)) (node (node (lf 1253401) (lf 1071953475719790614) (lf 1253401) (lf 1253401)) (lf 1564833) (lf 15638241449) (lf 963856088607408156)) (node (node (lf 10805813401) (lf 8781560015069509140550) (lf 10805813401) (lf 10805813401)) (lf 120410282221763) (lf 3162383) (lf 94566053838892)) (node (lf 128104984289417) (lf 14430134419) (lf 3187075) (lf 102261024423994))) (node (node (node (lf 1695903) (lf 15301804132) (lf 1695903) (lf 1695903)) (lf 12148162724) (lf 6510223393) (lf 10201137176)) (node (node (lf 87971199090824) (lf 1044949469739221014) (lf 87971199090824) (lf 87971199090824)) (lf 1613893) (lf 1957999) (lf 810740298346299432)) (node (lf 1351717) (lf 44535388872717) (lf 3309863) (lf 12080185396)) (node (lf 837765199746654370) (lf 5839052823) (lf 819738704125280280) (lf 117654187327560)))) (node (node (node (node (lf 1597603) (lf 8634058123372137234508) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 5704851481) (lf 117656804655190)) (node (node (lf 1812127763) (lf 1071933684510277644) (lf 1812127763) (lf 1812127763)) (lf 8120606745) (lf 127558718603428) (lf 6346436651858344083484)) (node (node (lf 88521223397517) (lf 8191210142822503530532) (lf 88521223397517) (lf 88521223397517)) (lf 14430036163) (lf 991349) (lf 6862999537914772619308)) (node (lf 1026919682631073957) (lf 14027448519) (lf 3457357) (lf 125356405981236))) (node (node (node (lf 92368641532038) (lf 116556286394452) (lf 92368641532038) (lf 92368641532038)) (lf 16040583343) (lf 122060489244826) (lf 6862963498122637312024)) (node (node (lf 117110136283283) (lf 792721498568917014) (lf 117110136283283) (lf 117110136283283)) (lf 4094074909) (lf 1108016365787955398) (lf 102265050841116)) (node (node (lf 12819095707) (lf 7674737344151785357360) (lf 12819095707) (lf 12819095707)) (lf 7047028805) (lf 210014640652382) (lf 94566053642284)) (node (lf 3288670217) (lf 14027440272) (lf 3457381) (lf 963870383869182006))) (node (node (node (lf 253969) (lf 14630518874) (lf 253969) (lf 253969)) (lf 12148170899) (lf 6510338135) (lf 8412535036313332006936)) (node (node (lf 2214797335) (lf 891820483057057814) (lf 2214797335) (lf 2214797335)) (lf 4765294659) (lf 13355938164705535475754) (lf 981870488727535644)) (node (node (lf 1335331) (lf 8781650087062056714310) (lf 1335331) (lf 1335331)) (lf 129206509461699) (lf 3211543) (lf 1053936878858616876)) (node (lf 1044931881915957384) (lf 46734814781461) (lf 3416479) (lf 102262635233338))) (node (node (node (lf 2214731789) (lf 720650709317632008) (lf 2214731789) (lf 2214731789)) (lf 4228309031) (lf 1876195) (lf 954846690329395224)) (node (node (lf 120407194837147) (lf 8781532969282489057306) (lf 120407194837147) (lf 120407194837147)) (lf 55531042086981) (lf 958563) (lf 963862685005971496)) (node (lf 55528894341157) (lf 114912724082829) (lf 3391797) (lf 8043735278220454035508)) (node (lf 1053944579064422562) (lf 135254360342726) (lf 10201653272) (lf 117655797940296)))) (node (node (node (node (lf 4630618117) (lf 112158239883340) (lf 4630618117) (lf 4630618117)) (lf 7449468971) (lf 8120967193) (lf 119855828107354)) (node (node (lf 12013756563) (lf 8781370831999322030092) (lf 12013756563) (lf 12013756563)) (lf 11584825526706189451290) (lf 15638225095) (lf 6862963500321660567580)) (node (node (lf 87971467575436) (lf 8560289139485441769508) (lf 87971467575436) (lf 87971467575436)) (lf 4899528773) (lf 991351) (lf 98967589650476)) (node (lf 100616656707747) (lf 14966972619) (lf 3244369) (lf 954863182198407222))) (node (node (node (lf 1155085) (lf 14228062292) (lf 1155085) (lf 1155085)) (lf 11879702697) (lf 6241869909) (lf 774702705234247704)) (node (node (lf 117110136348821) (lf 747687700647411734) (lf 117110136348821) (lf 117110136348821)) (lf 12819325111) (lf 1108016365787725990) (lf 981870486714122268)) (node (node (lf 1318945) (lf 8191291221909447508030) (lf 1318945) (lf 1318945)) (lf 5436416009) (lf 3318163) (lf 954857687056285740)) (node (lf 92919941079177) (lf 6107603027) (lf 3441003) (lf 1026920777310273590))) (node (node (node (lf 81605370723245044590002182) (lf 1053962167626055770) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12550824099) (lf 122610177982670) (lf 7527109335172172431384)) (node (node (lf 204821) (lf 1044942872669356054) (lf 204821) (lf 204821)) (lf 14161584323) (lf 130857655943338) (lf 10469965852)) (node (lf 12013838499) (lf 1053955576194228418) (lf 3326231) (lf 100067638165556)) (node (lf 102816082665643) (lf 14295908548) (lf 3539325) (lf 112156629106760))) (node (node (node (lf 5436219409) (lf 8560081958509419560968) (lf 5436219409) (lf 5436219409)) (lf 104465887019174) (lf 1925347) (lf 963853889584152600)) (node (node (lf 120409073868947) (lf 8191093047033168429088) (lf 120409073868947) (lf 120409073868947)) (lf 125907840311491) (lf 974899) (lf 7896161319033439420456)) (node (lf 125905424130211) (lf 114362968260748) (lf 3178809) (lf 954862085102796852)) (node (lf 90673421238059478307651596) (lf 5839167561) (lf 94567060668460) (lf 125351037239368))))) (node (node (node (node (node (lf 548875) (lf 15301640264) (lf 548875) (lf 548875)) (lf 95119232770189) (lf 8120885321) (lf 100064618807350)) (node (node (lf 10805715081) (lf 8560181037701221892104) (lf 10805715081) (lf 10805715081)) (lf 3691421737) (lf 1876069) (lf 1053925882802733080)) (node (node (lf 981886983952621714) (lf 8191237162221244547104) (lf 981886983952621714) (lf 981886983952621714)) (lf 125358554259650) (lf 2023651) (lf 963862685677174824)) (node (lf 125905692598437) (lf 6376005711) (lf 3178821) (lf 981883681256456244))) (node (node (node (lf 581639) (lf 963886874932985940) (lf 581639) (lf 581639)) (lf 12819243183) (lf 12765570287955625000986) (lf 6641530511643681980440)) (node (node (lf 46732801155093) (lf 8781541968785162420236) (lf 46732801155093) (lf 46732801155093)) (lf 104466155454618) (lf 16577798311) (lf 6862999529118679597084)) (node (node (lf 4228128799) (lf 8781541985277836836906) (lf 4228128799) (lf 4228128799)) (lf 44535120453641) (lf 2023607) (lf 819749698234925100)) (node (lf 12282290339) (lf 8781650092566125297862) (lf 3473755) (lf 100063611781174))) (node (node (node (lf 95118293082253) (lf 1026938369496318038) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 6510321693) (lf 7896017195049270280216)) (node (node (lf 84022336846697872777953286) (lf 855780690384781334) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 860289795624386718) (lf 57731139051561) (lf 954848889352650780)) (node (node (lf 10805829789) (lf 8560226106682844512324) (lf 10805829789) (lf 10805829789)) (lf 58829979623499) (lf 3244301) (lf 981879284820557868)) (node (lf 97318121808009) (lf 14295916691) (lf 3424627) (lf 1053942376416755766))) (node (node (node (lf 1302663) (lf 128650914381920) (lf 1302663) (lf 1302663)) (lf 33538661720085) (lf 6510338129) (lf 981868287690866712)) (node (node (lf 10738671764) (lf 936859778536783894) (lf 10738671764) (lf 10738671764)) (lf 14161633475) (lf 7315693645) (lf 94569274638376)) (node (lf 12013887651) (lf 44535388921925) (lf 3277089) (lf 954862082686779444)) (node (lf 102816082649251) (lf 1761367) (lf 3506559) (lf 14227767368)))) (node (node (node (node (lf 1597575) (lf 983112) (lf 1597575) (lf 1597575)) (lf 95119165653132) (lf 8120967253) (lf 963886877550231636)) (node (node (lf 14027071633) (lf 891789696731103244) (lf 14027071633) (lf 14027071633)) (lf 8120623129) (lf 107598678076773038304034852) (lf 128653061865496)) (node (node (lf 18143888187405) (lf 8191291205416773091360) (lf 18143888187405) (lf 18143888187405)) (lf 12027664488512367419398) (lf 1859763) (lf 92367030583336)) (node (lf 1026915284316102818) (lf 7449731143) (lf 3260743) (lf 1026919677798645812))) (node (node (node (lf 79790579942186610048679940) (lf 981901275053113428) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 122610245001371) (lf 92369177608216)) (node (node (lf 117108257235091) (lf 8781541973183208931348) (lf 117108257235091) (lf 117108257235091)) (lf 4094124077) (lf 16577847463) (lf 98966515908636)) (node (node (lf 6375596055) (lf 7305793455477668479024) (lf 6375596055) (lf 6375596055)) (lf 5436416069) (lf 893021) (lf 963864884029227052)) (node (lf 3288670247) (lf 12396576851988690042896) (lf 3375461) (lf 116560447045686))) (node (node (node (lf 94568470151309) (lf 125358687682646) (lf 94568470151309) (lf 94568470151309)) (lf 12282405043) (lf 1826911) (lf 98966247473176)) (node (node (lf 18143619768341) (lf 882809985133166614) (lf 18143619768341) (lf 18143619768341)) (lf 1450145) (lf 15638233256) (lf 117658213859356)) (node (node (lf 10805813393) (lf 8191291226307494019142) (lf 10805813393) (lf 10805813393)) (lf 129206375243971) (lf 3244303) (lf 125355869110316)) (node (lf 792726454291169416) (lf 14698569923) (lf 3219847) (lf 918836586618650682))) (node (node (node (lf 1695919) (lf 15704457322) (lf 1695919) (lf 1695919)) (lf 12148162708) (lf 12986944728738600452128) (lf 83570937364504)) (node (node (lf 1269787) (lf 1071971067906097174) (lf 1269787) (lf 1269787)) (lf 46734412161093) (lf 16040943823) (lf 98967321215016)) (node (lf 29140078370853) (lf 100344827939109294114947140) (lf 3457325) (lf 98964100153396)) (node (lf 1053937981860438178) (lf 52232641372183) (lf 83571943997464) (lf 1026938369496236104)))) (node (node (node (node (lf 106663500726406) (lf 119860458373196) (lf 106663500726406) (lf 106663500726406)) (lf 4228259887) (lf 8120868889) (lf 117654187327499)) (node (node (lf 10403094675) (lf 8781343810401557757964) (lf 10403094675) (lf 10403094675)) (lf 8120508441) (lf 1044961022799544484) (lf 7822176177757792567324)) (node (node (lf 86322065875085) (lf 8191237164420267802660) (lf 86322065875085) (lf 86322065875085)) (lf 14430101703) (lf 958565) (lf 810742495758942252)) (node (lf 88858040197222780681601030) (lf 14966989007) (lf 3490125) (lf 128654940913716))) (node (node (node (lf 92369178402950) (lf 1026937271326900308) (lf 92369178402950) (lf 92369178402950)) (lf 1450033) (lf 122060489179290) (lf 774702703623634968)) (node (node (lf 99516339658901) (lf 882793492458504214) (lf 99516339658901) (lf 99516339658901)) (lf 4094009373) (lf 1108016365787955366) (lf 837755300651417628)) (node (node (lf 14966579355) (lf 8191246178216592326704) (lf 14966579355) (lf 14966579355)) (lf 4899512329) (lf 210014640652350) (lf 112161729380396)) (node (lf 7046832169) (lf 14027423888) (lf 3539301) (lf 8412697182392592056374))) (node (node (node (lf 385041) (lf 119854821277786) (lf 385041) (lf 385041)) (lf 12550856883) (lf 6376087639) (lf 8633895965198249279512)) (node (node (lf 1677910025) (lf 909834881834975254) (lf 1677910025) (lf 1677910025)) (lf 5033746499) (lf 13355929156955920744490) (lf 10469769244)) (node (node (lf 2886000675) (lf 8191291228506517274698) (lf 2886000675) (lf 2886000675)) (lf 129207314800843) (lf 3227927) (lf 11543707692)) (node (lf 1044931881915941000) (lf 5704818709) (lf 3441021) (lf 12483231802))) (node (node (node (lf 3288473613) (lf 1044909887320145928) (lf 3288473613) (lf 3288473613)) (lf 4228309015) (lf 15772459235) (lf 8412670144302153367576)) (node (node (lf 102814874558611) (lf 7674737332057157451802) (lf 102814874558611) (lf 102814874558611)) (lf 55531042021381) (lf 958547) (lf 92365419773992)) (node (lf 88253503491431971867082756) (lf 112713566560397) (lf 3424565) (lf 954862083492184116)) (node (lf 1417261) (lf 135254830145734) (lf 83571944390680) (lf 119853210615880)))) (node (node (node (node (lf 2483200005) (lf 125358016593996) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 8120770585) (lf 1106016)) (node (node (lf 14161240211) (lf 8191093036038052151308) (lf 14161240211) (lf 14161240211)) (lf 105015911276715) (lf 15638225063) (lf 774704902646890524)) (node (node (lf 86321998758028) (lf 8560081975002093977638) (lf 86321998758028) (lf 86321998758028)) (lf 57729259987013) (lf 974935) (lf 810742498980167724)) (node (lf 11342766243) (lf 16040714443) (lf 3260753) (lf 981884780365283382))) (node (node (node (lf 42334217805837) (lf 981902372954128470) (lf 42334217805837) (lf 42334217805837)) (lf 11879686313) (lf 6241869901) (lf 8633850929201975492632)) (node (node (lf 810733705035423890) (lf 765702099425329174) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819325103) (lf 1108016365385072806) (lf 85768350007324)) (node (node (lf 10625473221738958618640) (lf 7674737355146901635140) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 57729796874249) (lf 3178761) (lf 963864884700430380)) (node (lf 128104447402149) (lf 6107619411) (lf 3457387) (lf 12214599734))) (node (node (node (lf 1187975) (lf 14630715482) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 122610177982622) (lf 837753100017549336)) (node (node (lf 270361) (lf 1071964470836232214) (lf 270361) (lf 270361)) (lf 15235326147) (lf 129207784521898) (lf 6641602578033813061672)) (node (lf 15235063971) (lf 1053962173398221003) (lf 3391773) (lf 819754096281436212)) (node (lf 129204361732267) (lf 14295908500) (lf 3359103) (lf 13690830920))) (node (node (node (lf 9731940489) (lf 7305793433487435923464) (lf 9731940489) (lf 9731940489)) (lf 1107989974220161190) (lf 1859779) (lf 963853891194765336)) (node (node (lf 837756402579759250) (lf 7305703374689027883040) (lf 837756402579759250) (lf 837756402579759250)) (lf 125908377182403) (lf 811091) (lf 8043735271623384268840)) (node (lf 99517413499043) (lf 112713499443340) (lf 3211577) (lf 8043744285419708792884)) (node (lf 90673421238057828838834188) (lf 8120885333) (lf 963869285364187188) (lf 128649974775880))))) (node (node (node (node (node (lf 548883) (lf 125352379449416) (lf 548883) (lf 548883)) (lf 97318390243469) (lf 5839069209) (lf 963872583899070522)) (node (node (lf 11879456905) (lf 8560226073697495678984) (lf 11879456905) (lf 11879456905)) (lf 3691421721) (lf 107598678076773038304280644) (lf 10201333784)) (node (node (lf 1286173) (lf 8781532972581023940640) (lf 1286173) (lf 1286173)) (lf 125358554316997) (lf 2023635) (lf 981877084186689576)) (node (lf 125906229469349) (lf 7449747535) (lf 3162439) (lf 8412697181293080428596))) (node (node (node (lf 1122439) (lf 8412679184486756958292) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 12765570287955624935450) (lf 702645112806801432)) (node (node (lf 46732801187861) (lf 8191291194421656813580) (lf 46732801187861) (lf 46732801187861)) (lf 104466155389082) (lf 15637995687) (lf 810733699665920028)) (node (node (lf 6375612447) (lf 7674755355251759988778) (lf 6375612447) (lf 6375612447)) (lf 7047028807) (lf 16577650871) (lf 837764095133827116)) (node (lf 12282355879) (lf 1712209) (lf 3490139) (lf 112162400469046))) (node (node (node (lf 112710479126669) (lf 1053959967663194198) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 6241820749) (lf 8043591147639215128600)) (node (node (lf 84023517438318590189256710) (lf 882802288551657494) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819243169) (lf 66527500509225) (lf 954848890963263516)) (node (node (lf 10805829785) (lf 8781587035567761784900) (lf 10805829785) (lf 10805829785)) (lf 120410416455883) (lf 3260685) (lf 1026915279752134700)) (node (lf 128104984289445) (lf 14698602707) (lf 3252619) (lf 12214796342))) (node (node (node (lf 1695879) (lf 983136) (lf 1695879) (lf 1695879)) (lf 93091568025196665124454420) (lf 6510338081) (lf 83569326751768)) (node (node (lf 10268868744) (lf 1071967769371164694) (lf 10268868744) (lf 10268868744)) (lf 15235375299) (lf 7315693613) (lf 774711502937882664)) (node (lf 15235113123) (lf 44535388921869) (lf 3195173) (lf 963869282075738164)) (node (lf 129205167055019) (lf 6376054855) (lf 756688309341978648) (lf 116556286296136)))) (node (node (node (node (lf 1335443) (lf 954875279242330188) (lf 1335443) (lf 1335443)) (lf 96768634421388) (lf 6510256153) (lf 116557293027412)) (node (node (lf 14027202705) (lf 909804095509020684) (lf 14027202705) (lf 14027202705)) (lf 3557105689) (lf 128108474179749) (lf 1053925883742339096)) (node (node (lf 85837127663781805736280084) (lf 7010510435711887654948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12027664488512300269574) (lf 1728691) (lf 125355600674856)) (node (lf 1026919682362613922) (lf 7449862223) (lf 3342663) (lf 12080382004))) (node (node (node (lf 92919001391241) (lf 1026937269984690260) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 120410684874907) (lf 6641602569237720039448)) (node (node (lf 99516339626131) (lf 7674755343157132083220) (lf 99516339626131) (lf 99516339626131)) (lf 4094124061) (lf 16040648871) (lf 810733702887145500)) (node (node (lf 10805829787) (lf 7674728336952530599984) (lf 10805829787) (lf 10805829787)) (lf 57729796874309) (lf 892989) (lf 94564443029548)) (node (lf 2751782921) (lf 12396644407632502259728) (lf 3391845) (lf 954863184614424630))) (node (node (node (lf 112160656195725) (lf 1053959968602800214) (lf 112160656195725) (lf 112160656195725)) (lf 12550840499) (lf 53332690034775) (lf 810731503863889944)) (node (node (lf 1677910037) (lf 891817184522125334) (lf 1677910037) (lf 1677910037)) (lf 12752126112) (lf 1925227) (lf 981870487116922908)) (node (node (lf 10805780625) (lf 8560226107782356140102) (lf 10805780625) (lf 10805780625)) (lf 129207314784459) (lf 3260687) (lf 1026915281094344748)) (node (lf 1044931881915957412) (lf 14698569875) (lf 3375485) (lf 954865383637680186))) (node (node (node (lf 927837191354318982) (lf 666607513118081032) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148048020) (lf 1859683) (lf 918817893310365720)) (node (node (lf 50031738724379) (lf 7305631313796454940698) (lf 50031738724379) (lf 50031738724379)) (lf 55530505183301) (lf 16040943791) (lf 8633895973994342301736)) (node (lf 55528357437477) (lf 100344827939107644646129676) (lf 3522861) (lf 112162266251316)) (node (lf 1053944579064430763) (lf 122060220809414) (lf 963853892201398296) (lf 1053959967663112264)))) (node (node (node (node (lf 1409359877) (lf 981896877006602316) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 8120967241) (lf 117656804851798)) (node (node (lf 12013707411) (lf 7305631306099873546252) (lf 12013707411) (lf 12013707411)) (lf 1405189058061467672) (lf 125909249589412) (lf 756690505747988508)) (node (node (lf 88521223348365) (lf 7674755351953225105444) (lf 88521223348365) (lf 88521223348365)) (lf 963883583311200390) (lf 958549) (lf 7527082324569524437036)) (node (lf 10846928731713944436742) (lf 16040730831) (lf 3178833) (lf 1053941276905127988))) (node (node (node (lf 106507) (lf 128657088397396) (lf 106507) (lf 106507)) (lf 97318524526761) (lf 120410617757850) (lf 7527046284777389129752)) (node (node (lf 117108525703317) (lf 891800691847462934) (lf 117108525703317) (lf 117108525703317)) (lf 1564735) (lf 1071984269831225510) (lf 918820090991411228)) (node (node (lf 14966841503) (lf 8781541988576371720240) (lf 14966841503) (lf 14966841503)) (lf 57729259970569) (lf 210014640521278) (lf 954857685445673004)) (node (lf 7046766601) (lf 1728595) (lf 3228009) (lf 119858981978166))) (node (node (node (lf 385055) (lf 125358956118106) (lf 385055) (lf 385055)) (lf 12282388643) (lf 122610245099727) (lf 100065759117336)) (node (node (lf 204823) (lf 936856480001851414) (lf 204823) (lf 204823)) (lf 13356277955) (lf 130857656139978) (lf 85769960816668)) (node (node (lf 11208532131) (lf 8781587038866296668234) (lf 11208532131) (lf 11208532131)) (lf 129207314768067) (lf 3277079) (lf 8043600170231632674868)) (node (lf 1400875) (lf 51132995510293) (lf 3473789) (lf 963882476215304264))) (node (node (node (lf 5435957261) (lf 6494001586253917896712) (lf 5435957261) (lf 5435957261)) (lf 3691307031) (lf 15369789635) (lf 116558433779736)) (node (node (lf 120407060603027) (lf 8781541976481743814682) (lf 120407060603027) (lf 120407060603027)) (lf 97926681079912863791333380) (lf 974947) (lf 11274879016)) (node (lf 95119098552483) (lf 114362968260804) (lf 3473717) (lf 8412670159695316156468)) (node (lf 24741897609229) (lf 1108007568553951430) (lf 963856091224653852) (lf 14630469704)))) (node (node (node (node (lf 73735) (lf 128656551526476) (lf 73735) (lf 73735)) (lf 7449600047) (lf 1794139) (lf 9060679776)) (node (node (lf 945853788618653843) (lf 7305703363693911605260) (lf 945853788618653843) (lf 945853788618653843)) (lf 105015911211163) (lf 16577847529) (lf 774704904257503260)) (node (node (lf 87971467526284) (lf 8191291208715307974694) (lf 87971467526284) (lf 87971467526284)) (lf 40136939708425) (lf 974903) (lf 7822239236948668891180)) (node (lf 100617059377319) (lf 14966972615) (lf 3342673) (lf 100062001168438))) (node (node (node (lf 80999653353768227677749252) (lf 8412697199984778100822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 97318390276241) (lf 6241869853) (lf 94568200896536)) (node (node (lf 954848893111279762) (lf 855774093314916374) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819325087) (lf 1908841) (lf 7896125283639350624284)) (node (node (lf 87046200935750735069642768) (lf 8560181070686570725444) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7047028745) (lf 3260681) (lf 8634040091381441675308)) (node (lf 97318121824393) (lf 14430150867) (lf 3285391) (lf 100063611977782))) (node (node (node (lf 1302673) (lf 15301640288) (lf 1302673) (lf 1302673)) (lf 6863008549520194945170) (lf 122610177917086) (lf 918817891968155672)) (node (node (lf 204809) (lf 909835981346619414) (lf 204809) (lf 204809)) (lf 13624729795) (lf 7315742821) (lf 6862963506918730334248)) (node (lf 11476983971) (lf 1053962173263995074) (lf 3178785) (lf 837768493180338228)) (node (lf 102815948431523) (lf 117112082825364) (lf 3383707) (lf 963886874261880904))) (node (node (node (lf 10805715085) (lf 7674728314962298044424) (lf 10805715085) (lf 10805715085)) (lf 135252682399922) (lf 1859747) (lf 981868288093667352)) (node (node (lf 981871590655615122) (lf 7305766425083811184672) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377247941) (lf 811059) (lf 954855486422417448)) (node (lf 125905692565667) (lf 114362968211596) (lf 3359035) (lf 963869282746941492)) (node (lf 90673421238059478307602444) (lf 6510272585) (lf 12080701492) (lf 786504))))) (node (node (node (node (node (lf 1204359) (lf 15704342600) (lf 1204359) (lf 1204359)) (lf 96768634470564) (lf 8120885273) (lf 116557292929096)) (node (node (lf 14026940553) (lf 720652908340887564) (lf 14026940553) (lf 14026940553)) (lf 8120623157) (lf 107598678076773038304280612) (lf 83570937561112)) (node (node (lf 18143888236557) (lf 7674737335355692335136) (lf 18143888236557) (lf 18143888236557)) (lf 98530627489893313900199942) (lf 2023603) (lf 1026913080728879144)) (node (lf 125906229502117) (lf 7449731147) (lf 3211591) (lf 119858847760436))) (node (node (node (lf 1368199) (lf 963886876543598676) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 12765561280206010400794) (lf 7895963151853741735960)) (node (node (lf 86321931657363) (lf 6272631656766815633428) (lf 86321931657363) (lf 86321931657363)) (lf 102816283967642) (lf 16040878247) (lf 7822230220953321111580)) (node (node (lf 2080595991) (lf 8191291210914331230250) (lf 2080595991) (lf 2080595991)) (lf 4899528713) (lf 991351) (lf 837764096744439852)) (node (lf 6715398561535624495238) (lf 53331750395977) (lf 3408225) (lf 954863183003811894))) (node (node (node (lf 112711552868493) (lf 14362083414) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 6241820701) (lf 810731502253277208)) (node (node (lf 84023517546408279848181766) (lf 936845484885409814) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1564849) (lf 1621361843598065704) (lf 8043744272225569259548)) (node (node (lf 88521223381137) (lf 7674755370644922777670) (lf 88521223381137) (lf 88521223381137)) (lf 129206509478091) (lf 3326221) (lf 11543511084)) (node (lf 128104447385737) (lf 14430134467) (lf 3449251) (lf 963872580610621498))) (node (node (node (lf 1433759) (lf 128658162139236) (lf 1433759) (lf 1433759)) (lf 99517816152213) (lf 53332689952801) (lf 1053925882802536472)) (node (node (lf 10738671752) (lf 999913472794427414) (lf 10738671752) (lf 10738671752)) (lf 8338874188302428700867) (lf 7315497005) (lf 6862999535715749363752)) (node (lf 8338730055520019054755) (lf 42336231399437) (lf 3162407) (lf 98962489540660)) (node (lf 129205167022243) (lf 6376054807) (lf 810731504870522904) (lf 981902372551442504)))) (node (node (node (node (lf 1597587) (lf 8043744298613848326220) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 8120868937) (lf 981902375571374166)) (node (node (lf 1543675923) (lf 936825693675896844) (lf 1543675923) (lf 1543675923)) (lf 8120606761) (lf 127558718603460) (lf 10201530392)) (node (node (lf 88521223397525) (lf 8191102056431446442020) (lf 88521223397525) (lf 88521223397525)) (lf 13893165251) (lf 135255098540210) (lf 11275272232)) (node (lf 1026919682631049378) (lf 14027448523) (lf 3375437) (lf 98964100350004))) (node (node (node (lf 83572548509830) (lf 14227865684) (lf 83572548509830) (lf 83572548509830)) (lf 16040452263) (lf 122060489244874) (lf 6715389545532692463640)) (node (node (lf 117108525670547) (lf 8560226080294565445652) (lf 117108525670547) (lf 117108525670547)) (lf 4094074925) (lf 16577519783) (lf 837755299040804892)) (node (node (lf 14966595743) (lf 7453376415266868084784) (lf 14966595743) (lf 14966595743)) (lf 44535120437257) (lf 1711431637323710524) (lf 11543314476)) (node (lf 7046766631) (lf 14027440332) (lf 3424613) (lf 8412679167994082541622))) (node (node (node (lf 112161729937549) (lf 14362280022) (lf 112161729937549) (lf 112161729937549)) (lf 12148170915) (lf 6510338139) (lf 819738701508034584)) (node (node (lf 2214797335) (lf 1071961172301299734) (lf 2214797335) (lf 2214797335)) (lf 1597507) (lf 61030076604459) (lf 119857237147676)) (node (node (lf 725166411895472272) (lf 8781587036667273412678) (lf 725166411895472272) (lf 725166411895472272)) (lf 120410416439491) (lf 3162391) (lf 128654404042796)) (node (lf 1044928033423917192) (lf 8043744303020015894674) (lf 3391869) (lf 963872582892437562))) (node (node (node (lf 1187857) (lf 8559955857719852957704) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 7181475939) (lf 112160387203096)) (node (node (lf 102815008792731) (lf 7305703371390492999706) (lf 102815008792731) (lf 102815008792731)) (lf 55531042054213) (lf 131407344681134) (lf 100066832859176)) (node (lf 55528894308389) (lf 100344827939109294114897932) (lf 3375413) (lf 7896161325630509187124)) (node (lf 1053944578930204834) (lf 135254830145746) (lf 1053925882802143239) (lf 14362001480)))) (node (node (node (node (lf 1409392645) (lf 13690994764) (lf 1409392645) (lf 1409392645)) (lf 3154468903) (lf 6510157849) (lf 14630838362)) (node (node (lf 14161191059) (lf 8191075021639542636556) (lf 14161191059) (lf 14161191059)) (lf 11584834534455804051482) (lf 127558718357668) (lf 6641602571436743295004)) (node (node (lf 87971467575444) (lf 8560226089090658467876) (lf 87971467575444) (lf 87971467575444)) (lf 44535120453701) (lf 958517) (lf 810742497369554988)) (node (lf 10846928735012546469894) (lf 13893198023) (lf 3211601) (lf 12080578612))) (node (node (node (lf 221195) (lf 1053958869091172436) (lf 221195) (lf 221195)) (lf 11879702701) (lf 6510321755) (lf 7895981166252251250712)) (node (node (lf 117110136316053) (lf 936836688792256534) (lf 117110136316053) (lf 117110136316053)) (lf 4228341815) (lf 1108013066850189478) (lf 963856087936204828)) (node (node (lf 999903581619609754) (lf 8191291214212866113584) (lf 999903581619609754) (lf 999903581619609754)) (lf 7047094345) (lf 210014103650366) (lf 8634031084182186917932)) (node (lf 97318121824421) (lf 5839167571) (lf 3359083) (lf 981884782378696758))) (node (node (node (lf 647215) (lf 128657491050586) (lf 647215) (lf 647215)) (lf 12282388627) (lf 122610245099679) (lf 819738703118647320)) (node (node (lf 1677893641) (lf 999906875724562454) (lf 1677893641) (lf 1677893641)) (lf 13624713411) (lf 130857656139946) (lf 1053928082765594652)) (node (node (lf 11476967587) (lf 8781650092559614853200) (lf 11476967587) (lf 11476967587)) (lf 981897982156300482) (lf 3293463) (lf 8412535051706494795828)) (node (lf 58827831877675) (lf 117112149942421) (lf 3506557) (lf 981896874993221704))) (node (node (node (lf 5436088337) (lf 8560036922513145774088) (lf 5436088337) (lf 5436088337)) (lf 105015642841255) (lf 15369789603) (lf 954846691940007960)) (node (node (lf 120409073885339) (lf 8560289133987883630618) (lf 120409073885339) (lf 120409073885339)) (lf 117111747289283) (lf 974931) (lf 112161460944936)) (node (lf 99517145063587) (lf 936861435992506508) (lf 3522869) (lf 116560312827956)) (node (lf 90673421238059478307651620) (lf 6510272597) (lf 11543830572) (lf 119854821228616)))) (node (node (node (node (lf 188423) (lf 1053954471044661324) (lf 188423) (lf 188423)) (lf 11879702699) (lf 52232909840411) (lf 1106040)) (node (node (lf 1220629) (lf 7305793435686459179020) (lf 1220629) (lf 1220629)) (lf 102816351084699) (lf 16040927431) (lf 94568469331996)) (node (node (lf 2214846491) (lf 8560226090190170095654) (lf 2214846491) (lf 2214846491)) (lf 5436416071) (lf 7986667575) (lf 8412535047308448284716)) (node (lf 11745435815) (lf 16040714439) (lf 3359067) (lf 1053942375476953142))) (node (node (node (lf 81000833945388945089052676) (lf 119861129461846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 11879686289) (lf 6510321749) (lf 774702706844860440)) (node (node (lf 954862087250813074) (lf 792726996127137814) (lf 954862087250813074) (lf 954862087250813074)) (lf 12819292335) (lf 66527500738633) (lf 918820093944234012)) (node (node (lf 10625756950164884619280) (lf 8781541999571487998020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1663051) (lf 3178765) (lf 963864886311043116)) (node (lf 128104984289447) (lf 14698586323) (lf 3482023) (lf 125356540198966))) (node (node (node (lf 1433745) (lf 125352379449440) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 122609909481630) (lf 954846689523990552)) (node (node (lf 88520954912905) (lf 936857579513495574) (lf 88520954912905) (lf 88520954912905)) (lf 14161600707) (lf 7315742797) (lf 7822194198753371848744)) (node (lf 12013854883) (lf 1053962173398212802) (lf 3211553) (lf 102266661453876)) (node (lf 129204227498147) (lf 117112082825364) (lf 3408255) (lf 116554675683400))) (node (node (node (lf 11879456909) (lf 8560172030501967134728) (lf 11879456909) (lf 11879456909)) (lf 135252212596902) (lf 15772442819) (lf 119856968712216)) (node (node (lf 981886983952629915) (lf 7305793446681575456800) (lf 981886983952629915) (lf 981886983952629915)) (lf 116561924366530) (lf 679987) (lf 8634031081983163662376)) (node (lf 125906229436579) (lf 5436465227) (lf 3350935) (lf 8412679166894570913844)) (node (lf 97318390292645) (lf 8120967255) (lf 963870384875814966) (lf 8053850184))))))
set_option maxRecDepth 524288 in
private def p16339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc2d14a63877a2436292850e890b11bc24243d189f60f44186488f809e04622c8c34d06f50dbe2e9859106dd0d9e21b844f08410d96024820884e709cc486436386ca223c1b1888886cb0d941b388d494c325842994a5f8b6215d252ec09f0235296e25e849094b3176c299491b889e108a481c16302ca143a43cc50f02ca0a9a43bc46308d2240a0d8c12f00d906ae0d58879035a246a0d5c1b3035606c443b4a57878a285a52ac46f0619294e114806c80b3007c02c4a5188f6293e291850e949b018402f84ee938b04844e280c6844308840de8242949713d42984a498572094c1504a4780920472522c0b304d5290e04980fa94830efc1ec4a3f809208321b8c371075d28f61b982d705fd28ee1df83da94730efc1ef4a3785fa0f7a51ac52507e928ce1de83dc946306141364a2f8ba616dc2694a2d8a12123c16c82fe94570ef41ed4a29869a10d2513c2fd09292896292827c9447061c4c64a2183c20a9a50fc47309a928761a6842e94370ba41ec4a198a4a0fba50bc0f70861285623b8012884b113c2124a13830227c2508c47708ea004a507c3bf085d281621c8a04941b078426b4a0b88e61242504c5910b45281e23784d2940b0ee42134a03935201b22b3c5410b0d153e097808b0acd14fe2a7853e940311e426a404180e60d9c00c8040891301cc1b38019091127fe22a83c5085d27f6030805f08f213ba4fac08513e927ee03a801906d201024f6c48113d90b8617082df0a1d27e61de83d893ef16d42d0842093eb072401849f3877210824f8c24b04d126461c18548930311cc247413b857a01b201ec13b0079173e09a85ce92f313bc2eec47909b5176616883068baf021401745d185020c0a2e7c2311301172e23c84b687270e4c22f45c985aa0bfa2e3c011060117162a489788b8705dc00945bf930a063a2dec2d1061116ee24683028a8b01ec018413b8a8a158c09d456185aa0c0a06bc0d700390a0616d82d90a1d09e613c85070501122601a8560864b12f419240cb8242032a015c3391321007600e802a861b144c2444041806a0102184c023061100f601a803c860f008c183430b80460c320cac023061500860108194832f00840cb40c5803e0312063c01f018d030e00f80c2807f00d401f42658a2e0992245c513091512162898484890f144c24345b58b8e170a2d7c5c70b5d16a62e885ce8ab717442ad45818b8a16d22a4c5c90a9115de2c085768adb16042b645a58b5216922c9c5a90b2516de2df85ba8b2316fc2c845b18b7e16c2280c5dd0a0116762ee85b68aff15fc2ce45638b7a158a2b2c5cb0ac914be2ec852e8bab175c29745cf8b9e14ba2e6c5cd0a5d174e2ea852e8b83174c29745018b8214020a9c02102a5270e048801f1385276601389d8834f009c0d3431580520c524c1c2dd130527be03d802e93db11fc009456b8b7e15aa4f5c47309b527a61e284348197023c06580c293cf003c1814031804a00c24f2c15503152726041802e8acf0e4c03645619392010210bc561027d054e10b815280b301642b380c493c7009c110806c92f316541d5446788ce25e22a4c54900b127860ab82088b1b15fc2c649c9939201624bcc059075a25e42a449df82aa0622226c4370776113421149c1804e27022b0c5530ac1277601280850061081603f82050095276e0a4811693b308840d349c1844227024ebc1a104f5275628d84510a69274e1ca806c93a30e8422e457d8bba15f24e7c069058515062e5854092df1404297896f0b8127362ed8534939714444de85db8a5e25bc2ed49c98a92172429f454b8a9601622c4c5c50b11271e1c7806c938b159c02c454d8a9a01622a9c5c50aa5159e2a985c50a9515362a685550185153e2e4854e82e705cc2b349c3824e030a017c025005d16162e485668ad317242c2453b827601644e1855c82e7172429d401b84c2006c0b945398a7215a20c9c22903d9054e0a98192938717242a449c182aa069a019c02500650586008818882bf057c0b0850e937f00b4073410d81da04324dec5190a6915c62e88570937702cc2d3c24b04d511ae297846b0b4e173a4dcc51d0a6926de126826a8b4f17442d349b5816a045a4d9c3bd136302d41ed49af816e09aa2e1c5c30a01167e2ee859e935b14042d085c70b8526ae15182a504b207aa2b9c5c70ae526a60a580450231269e11481e8934b089c0f549a385fa0dd21d9c34d06e90ebe1d780610765268600782fe933f05640ab82a6933b0a8c1538157133708a40f5499984ce025405d43f385ba0fca4cbc39705ba0d7a192c991110a0c94440499580ba018422e499380c201a40a74991866e0c7c44140df804a020c06f802e931f162c2aac5bd0aa9263612682689317019400949898a26122c4c3c52f0b5e171c2e9498582b2056c287498380520e5c18a4981874201b24bfc097079d25f61c983b08387009404281c3006125ee01281c7006125e62e4859492ef02a40bd801287e70e5c1ab43ed87e614141f6445b87260ec402e845c88b3116c034845892eb0f1c1e4850d04d225ce0bf801292e314bc2cf896f8bba17324b6c15d03d116b62e885ac92d714bc2b585bf0ba925a6286850512cf068413f49658a1a1414098827c92c710dc21149618bba176a4afc09b01f925761fd884692b70f041e1801292b310dc22683bb0841) (ReplayFast.packedGroup 6 0x1ed4143885a90af035c278471d81ae13c43dd871d06ba0b8c16b83df016a0a1c14286868e3b0bf438e8287091e132442b464f8522193a42bc2830e1513c652484f106b62bec1ae4835850e1eea38ec509164d13c617e84f115d6292407986c300be01ac0f1835f05c60ec458b457385722924292871c8a7b0e5c56f853d00d907ee28b85c10ba615cc2b5826503f600e452e4807874e201a376c86b0dda21842058834903b004c12c8a8e8f3f05c44c446ed90d61bb41df8861050e10543f68a190f3d1d3e40e84e70e9d1bb6376886a90030abc3a846ed8a2e21843768b2b163a0ba442b84370e9e0abc2e085af10ce29e420a880090cf219c25f8806963b21841ec8287076a1414286833f10ae113c1b385a50bc626f415a8b1d0f812cae43384e50e9d1bb6376835b06ba01ac00881eb14922ca614387c08ddb0bf4143828f05221bb41ef8b27092a123c594835f002206240dd8ae90f812ca617e806b00c20e3c361837d1492012c05a86528ddb0bf42788509078212541af806b0d862924376817912b52c9e17e83df09e2142c23b82e513360d7c0498069071e2c5c07e4b2594920ae44d28278964712f42474811888210dc40847ed87fe10543f64aab855e05c4555483d889e20f2590c03101cd1b860b8816f0dc1205640a843b086e206240ac8530882205258fc57309fb13f41324b1d8e3a0a8258dc52308fa143a58cc453089e2122368c6d110a610f436a46d1886e110c3684b0f8a1214145874b1780260b5c1be811307bd266e153899b05452c563c284370f15194614886508f730a1c3dc84370f652c4e27f830c9623094c5314b0f834612ea586c2b505492c2e28582a095571704186c5730b5e0994555830c960b0efc5824b0988ee05e42484b078a42143a582c3d905ae0c02555c2e9013e0f7a414c78f08861ab235fc8290d7e110436a48298892110c40c46c3955607aa360c6c1086e10f436146c19052110c3604b01888e2c02324c28b0c912c0e0a4811c955711dc5554b01887210fc3664aff85722b9e0d08ae695ef0abc57b4afd87a225ba0fac2af03e91e0e21c843f0f052bee035801103d52be607582a495ef05c456e4af588a214c20fac44503e9285650a84908ec710543b14af38a4609fa578c2b513992a5e52482b90e3914f602281190a7a046a38ec9a500a5164e14387a886db0a1c38e41f585e2137c28a85d50b822a842c985af06da07d454b484387f6102c4214aef8b5e2a5a576c24704c92bae12982b905452ba615c8ae78a46014a572c96b03f52b8e52f826495c3074c54a820c95bf0b741cb835895bb11bc26e8adb930e121a56cc38f07612b5e29084ba95ab256c1ec83db05ae2b4e057801295a30a1c14786ee959f146c22989cc907b114441e4acd84020b32565c2870f7d211620a840310892b26006800f03e201ac1af4ac7801a040a562c681050a1eda278c00b09e12b0e11d820c945f0f1c0094a0789ba281a2d1c09f148d14f60a380be89e703bc08c44f180ca0d7a213c53d09e213cc26985a3084d14f62e68a2f0b3e14f2502c97114092b060b2815709212afe291827a957b0a1c3d54abb88162ae620787fc956f022c1d84ab581d60a8a559c23b030608323eec3ff082a1f72558c3b906cd0c961e4850e80570c94015407980f21712557c23f04192ab62dc84d29557055c24a4aa98db2029441c4aa78a2214543bc46af85520ac435749c5803e27123afc6ab055a1d7a402c40908162012552c15d044e07c2551c40908160fdc3f84aa189ba11bc5174a9f88160fdc3c04a998812102c3b54a9789ba2a62545c3a5152d0436156810c86370ca418d4425886e10924efc1b913bd24f60998a8a821704cc49e4017802e042a52ac4dd14a9088604282208197007c065409b8266026a4b6c22712d9155e1ad8359077e0b5c1ef455586020f6229ec4fb084d14e607b8432835b10c428682a682e705c40fd40d781ee2a4a029c25304f50146006818c803b142c25b401584ea034c0d6808f002a014c061805500a2065c0b9801c80a700540d685570aaa14e429e819700a6035a54ec50d04fd270612682a2836f06dc4e04a9b874204d422e4a9985e22952436c0d910d92a5e19183348a97148c23884b0864b152c192402b8a9600ac442454b864e152a214c52504fd026e04d8428952b01ec0264a93877e10c2548c1331485043621e810c951f143c1408a8d88fa004a4d2c15d13492a2e1cc842b08b9184623f834b09a918360f082068c17184430683ff0c15184620583fb0c2124f621580fc807b01c401e433b80520fb403280631476117219ac33b065e0cd44a6433b92760cec49e410b821601c401f4a898a120f7a18dc3210635162e01485090a060fd209fc0d1024204fa2a5c339067a2532062c58b0b1215542a5800101890c6e18d887c950f11bc26e8486950b11c42484a838a12140c1f84a81899612e62388494896b12e428184b48b77002c2dd4a37877a28da53fc5190a6129f61a684d494f701241be4a7982e213942454a7580ca018c014845f14ea117253bc029077a0fc253ac3c507e121c606a887094e700a40138a7188e212da537c06500b60ec2536c2d106320c1a535c4eb08f212c2534c2d706ad14ee091853a885310a4081415f82be069a533c095049e02ea532c2d700250d161a289fe8b47)) (q (ReplayFast.packedGroup 6 0x1dfc28980f715d60a8c15a84f90f2a1f0c0b881fa89f303dc15381d505460ad421f877f0a261e5c15785a9130e2a842ef84f9067e14e429a4667887e144c33383d502e21e2256ec313097510364328839049a2914206868e95a70f1c23d8b0695730f1c528477f89ca13743a841fb81ee147412382af03f627340ea844b03591676143877e8a03144c280846f0ea2216415789708a03167415785ef0a021c8a2cec5c10baa16742d2844d0f6d14062ce85a087ab144c55c43b788de144c1db85010b5615bc52a83d504c9185e006861694970d2422d4a17877e13c233fc3b506191676123851f0b6914de07581168a2b113c21b82a1054e0ad407589cd09ef13dc4b144d1889e14542d484d10bbe292a268c44f086e16a42e685df0b3e167429b882309a20ad433f44e19656138426e874a92e325c4226498782e207ea43cc879133513c607b8a17086a13c433c4485930e1212562c43f086e1dc21b5c34306d52ae657785c09547144c57b4a998a262b72547c3ef07e20e7422e422f845e057a527c06108bd1f9620b87e48f570f1c4b946758f560a2c33a47c18f822142409c3c70a1d00e64098039149e20be55c882e949f105401c840b0fc526ae20488389027219401c88130fca105441c49a38b3e108a4aec5a90bbe14c249ec40b1579246e1cc83588a73112c29c41eb82ae07aa249c471092521861dc896290af045c08d807d009d20fe00882fe905711c452748238772246a208c4110ced2076205840f08261992409c4091015104620684110ffd1bce14786f29023096415048078f7a10243d14801887e10e442947f790a60ee4418476b8fee1dac3c784090ef11fde3fb876395321d8a3fbc767081e1dca3d3c7a7081e1e7233bc6870cd6102433b47dd93aa26e43d846798732117a1fcc3f915461f7433c476d88b60a820f1c00902ce078c03643f98eda25741fc47f5886e20aa3b6c8231062100c3ef4681862a12d21fcc7ff07f2212233cc82707fa1f92317c2870c5d162e228844f107d0d060e380e680731db42c58039077e035c07b843507320d0201cc0390b160bec17e835d0f2e19e44d985730d011f5620c86f7882a190233cc3af08b21e3433c86f68f4b1e9420a83fd0f011e963b5877b87fe1d922c5ca410b151db6126874f817209aa37bc76d0f0e1e4c3b483430ded19e6228844f0ef5162e01c8679077a26cc1ef80b90f2e162c340c6810c95162e58883bd07be02bc23b84751356262c031845d0b151a0614587588cf300e41f080b50172190c3cb466786861092321c6430c8e101c3be464388320ffc32144d382920474269804e8cc3116c151465d8c7e100439f464f88320ffc20a86608c2f03cc4cd45f78bee101c20d87e88bef199420186788bdf1d0c226873e89a701ec070445b84b2096c00941eb843e07aa01cc039077e03dc21a80d707320d041ec436f852219521a0c2fd05ae0d620fcc2870c9d00e6269803903f211644d983e308b6218429d834106de20842f787f7082e11aa2f7c51706861a2c212436f85f60ef43e0865d055e17dc238852106dd14ee30b868d082e202222dc03913f211620fcc45b134500e60fc82fd00720d063a784df09c21cca01cc1f910c2134c33380390682216a235c681136621021b7c85710390d0617e851706820abc3d24341884a0d0c17e88208073199c0fc82fd10c2134c408885905fa0ebc1748517020a113c40085cd12c2167c3ea880706de11ac4a98035007201c409c83410232047407580b5084613dc4e68531043a036c2f7853a8fab0bf440f466783f20bf443084d3075e185c33387c1882a1fd2333c44f0cba0abc399834312a60e9c397465d8a2e10941a183ff083210543ea89b30cb9185e20c84150fda26cc33341f983f2185c3dac86b09c21d4a30bc61703f2216a390c9b315891b0e14286808c2f07e443084d30c2e1a2e15787528c2f145c30b886b084a0d0c410467f83aa2be230bc37b07b20f84284850d0226267451341f990c2134c0fc867f0c2e1d3c26f88128c2f185c1bd467f850e0a4433f893d06f61d3c27087a48cff1a2c270872083f321840fc86c30cfe0ffc41f467f93660a4433f46c38d860abc59285b68f4b113c39983430e5e0ebc37bc3a712a51b0e22784370a2e272c15a8287051e1b0c21283430dee2b9c3d246c385220a1c345c7c10d1624f4329c0b516050e9629181a108e2132425941f989a621844d1837b074a07e430bc6170d8615ae14387b483f3194c0fc82af050e24f439041f9889e10dc01c85170ba6173423589cb084a0a1c2b5896102720ad449e8a7f059a133c11981f90e41194e1438291127a194c05a83e093af148c4eb486190c2214252ec2b900a526ae284847708ea2b4c1ef486190c226ac43246c395d6292408986c307be078c4ad49ab93560bf452e82af0e8d297652e8287102e1eec1a1843b15d6292407581d5084d2976270874693570a1c14889aa927b2bac52482b9022224f24d5c7bb0d0a292415c8149127b1b0c10f82cc90af096c287471d83461bb625b84b3073e0c52269c4d3073224f422e84f180ce04d44d544d384be134c06b875309e216de1438720884b10dc21244d38dda1c7442b80d709c20abc28b833f151e2974212c5cd0b3e174c2db844f084a0d9c07584fb09ee134c4e68afb83aa2c32547c43714bb) (ReplayFast.packedGroup 6 0x3bc07b82bb00da002c1ab82c706c9131e021823f04111306157879e8847148425942ef82e205bc37241f5897e130437a41e38b8609a206bc75302e21e5a039c9a30b9900e61dc83bb104d0026004807300722172051c0f715d501ce06b81e30146094c126850d00e6002401c84f10f722c520f1c1e301af035c4d980390146094c12680730012133a0f1c03901461384129824d0a1a01cc00484f101ae144421181e3099e02d40a484d1022e13e4075897081af002401c80a300e6094c12684c68147002406b80a3007207d421b885483eb2c940fa803901ae01cc00482ef1366133a177c1f50072035c27080a300e6002417744f98e3e0abc3ab41e38b3a1eba06bc1e30ae601cc004803901ae13e2263c40b098d13e63df84d1850e1e42267c4cf0ca21d5a267c2870c91131e2c9877485df20f4288842305de1e42211c7b3050e1e12177c2870e3e1ebc157842281af00e40048073148a035c145840b0ce5078e01c800903c601ca0fbc5251205078e42183ff1049035e20587a880e7002401c88688013035c004807310c90026039800904a620d206bc073001209343c640738012143406b807307b602d429d40738012035c03981e304a62ca20f1c009049a1e4c06bc00904a6091428680d703ee131c17781e309a10f460b882af15c629520f1c1e313660f42177c1f701ae002412682ef099d131e0fb80d70012094c122850d09a213e44d980f7086a0cfc52b844b07a211bc26e8171055e0c342dc85e1098d13e612682ee89a3002406b8253127a133e00480d7049a1d8a263ca0715f626f2177c9b30fa9078e23784dd03c610dc2b541f7898e002428684f101ae094c2db851305de10dc0fb44c7801209343d241e38a262aaa06bc1e301ae131c039800904a60914286875308de13742898171055e0c342e084370e41078e004824d0f2d035e26380730012093412c82450a1a035c07b843508aa078c04f8797099e17e456a44cf82e20abc13285750b62286c52a44c780e611bc0048253048a143428984f1099e1c8c39f87430a3e0eec2da85a1080217bc263863e899f144c0048245049a094c23780730a1a13c426784dd04b609640b882af061a170421b88150c321edc00982f707be02d436144cf8eb61e0428f8789077616d42d08401089a1934263c0eb016a276a0f1c3df02360dcc2ab4009898e00240f18b251069131e004886488d71484287842588f62a32211c3bb0baa2b3c2d282b5156a108a206c47d033612da051c0a3142d078e0f180090f19078e0f18009164a29143dd828b0d090f563be84030ecd0ede17b83de83c700240f1878e86db00440c541e38e9e01ca004c1e3001210dc1db83ff0832102c1b6844f07aa1cf431d89b30e6d0f5628c851309ca05c415789cd0b82175415a85af0b4a0a8c075842309f614a4243436d83c6102c20c83b7001210dc1ea83e1081a26cc2b9836c881b15cc31743e1882a0ffc39543d58a2607da0fdc09f03f50f46148862e876f078c0fa8419081610543d2864113661dda179c28b0c9507de2948af6801300242b981f70012028c2b581e283ef00242b981f50012028c0fb89b30c8a078c145875483ef00242b981e303ea00240fb80a305df1054143879a83ef028c20587708013078c0fa8009142e07da004c1e303ea00240fbc787164a15aa004c1e303ea185c07b82a313360a9c00482ef03ee03dc57585b683ef269415e82bb056a13c4284850503ee10fc07b8aeb15790bbe1ff8a9f0edd07de15784e501ee146428985a9139a177c2258533086613a429e84ba83c707d403981f703c60ef421b877f0a26113c3cb82f301d61d4c0b882af0b8217542d282ef12c50bce290887883c72c940fb843700e61dfc0fa851303c603ac3cb82f3109a1ec439f846f048e14740b882af0b8219fc4b741e3889e10dc3bf851305460ad43ee85df0bc216a43cb82af0ea21c8c39f846f0776078a179c437083a1dfc1dd850085df13ec58941fb85d20f820fbc07303ea07dc051878903f615cc3db41fb87c60a1423540a381ee26744cd82a7134a028a0fbc073142e216a0fac74f00e6102c0398b25148a19d2039c03910d220e43bf840d00e6218c3a4878f03ee0abc12987bd0a3a0914237851303ea20043fb896e83eb143430e80f7086a0cfc0fa8a4b103107de0398749081a1e3c157886308de1dfc41c851303ee20043fb85c103c62c943de41f78e9205c415788630efe144c07b8aeb05460a9c4ce899b0f7a0ad44d282470a3a07ec05183b7109101ce039875283c7091c28e85b4814703dc153816500220a8c15e8a57078a115421a81e313520d62039c839081a07dc1298245087e1dfc2898797055e05c429785cd0aee167c132809f01460bbc03988590d1a208c0a4853680e705c4289843f055e174c2d8852f0aee09941e8810508de0f544b7851d0f6e01cc21284cf09a10bbe0b882af0a2614bc2bb8265013e03dc4c3811703aa05241528657056a07ea0fbc839087e10343bf851309f207dc3ca8859055e113c2d485cd0bbe167c41180eb15d60a8c3e182b5137107de592846f0efe10fc28981050f2e0abc0b8852f0b9a174c33385770b3e16c403981d50a2a1edc123851d15fa0992039c1710a2610fc15785d30b62295417982ef0a5e15b457b817303ee01cc01f85430b0206cc26344f9887e))) (q (q (ReplayFast.packedGroup 6 0x111c22188309003004c4ad83b68feb20043fa8830907b0dd41bd80810095060e285850304f503760c1853e81ab035406e886c906b01dc4c84833868e2802416c373009d209e0aa8804818b120c2654005810a278a001c3810242034418f83e9018a000c00240c581a20c7c09083e9018916f61c083170b7920962398494895f02341d84383895212bc2874125824a0e0a25ac255161e2c6a183c1c9037a12d2062c0c5060d176618b85d883e3240c0f8406980d201741d8481d8ab216340ca4813931e031a406c3eb03291dfe042877e88cf06f416643838706119a403c12304261522402c28100251fe61d084ee8fef020c018467183722792021c0430239106e1ed89b11485104620884138826207420d84150ce11f9606e887080b30e04234831f0759001602c80c5000a0c1a349c43f08861a4a04cc09901f50c8e191831710fd1f861de8b068fbf061429f43358a0e142c25843298342074209ec4bd06520cd200ec5070039041e083813c8fbb0bf45448a268f37003c1e586d5886a1e6c21746c58d8a10fc36a4661829202d452340f9802603e4330460d83c21834105807f00991e2e23b817d144d1d160c082068e0f12ec4c184d48dd308c426b4669851619a2370c34709a905b6374878b02da1c5a0b5c6e10e8a05ac383458383c229222b4c5690b05121626e84848fab20cc402885e8f7f103c3df47c38ff220143f047bf882a20b2074c54501d11ef612481d705311ee623c84d6847b08f4106415f8976057c13b850e82bf08b40af47b7812a004a3d9c3bf07b61ec621a8a91085d1336266834306ba25023d7c1dd054d199617686648a7b14f400947ad87420e64500462f826618ba3d5c3bd0f5314941f847a7889e29fa3d2c3bd143109c604980970861086e138821b032d06d628281b48f4706840e644f7889e25842cf84f70a61172e2e584ee89871c3c40584c310d11e7e11884ee8f3b240c0f4479b826603ea3ccc385071622823cac00f0601085e0908216819f04840678217842e030a3c4c2711171089e247818c82bb057411381a68eff06f4018453f88e214fa30ac9ef0395183e302851f0851182629b8013015209aa302c47b062212da2fdc509086210d4172891a8beb068413c45f3828a156e16082cc8a7f132424841ed82920b320a0c0b5136605020f2c1e503b200220c4c189136e269a0b2c22700d9032e0f681e902ca135200bc0170a7e032a09cc47309ad043623c8a0c80cb186c012806501ca043430a84010be5043601280e507fe10642f64065800e019405f80c1004a1dda032c5fd00ca1dfc30485fb0c2a183c04f8027004a0a1c14885ff0bda09e452e80b501ce0ad430285f5027226f4086855b0bbd1e061ff861a80cb0194031845f0f02182630d83ff0c360ff43044781877e17ec30a87810bea26c43c44781877e17ec2188007020a1e0405d4789852217b23c3c33f09a917f62fe861f050e148c30047818f02018c01280070f0e0ae407d8149016a03823c3c02704f11e1612482a9052d1e0614385fe8bfb187c30d85fd07fe17ea18ec31d12851dfe30d8451089e183a3bbc14901cd17f630f85fd0a4a0a1c3004775804e1dc6285850304fd1d8e54484948eaf28340f08b0a8eab169c0c6474f80920dea360cb010d81153600f854c818b007c06245a98a2616a211bc23f046e01b239ec18104d1022e04589d28e7306044c6473790d6137c4104731889e26e2394c043155d0e8e1d18ad708b11c8e26b896d0975087e10f82428a7b147c29e472185fa123a04ec45b0026029c07983c901391c7e29181a10dd91b9623a82fb091d1b0e16a848e8d03142c281827c8cff10bc21a89ff026601b22cec523096d06ce2ce81b28cf30efc1e181028cef11dc0be84908ceb2b040f84673825a040a333c11d0cbf046404980be8cbb095c081451596321454429465786b2004a328c01301e61982327c3c705cd193629288128c9314ec08e464584962942320c65d0e910c962908324888b111441884411019111621f8445103118fe56381e88c5f04d4151461d8a3e185a30cc47505f2123a0d6c0f50359185e1e2890c8bf3108c340421f843e089426b45f782b206222f7c131020517860068188845308a40f8459d8f4e10542ce45d58b6a14f43d545178a2e2a9a2dcc679086916de1f683f88b6b092c4864359879a03d41ac85a1923610d21acc42f08620d6407a898a81e3115c07884308b3b1e643ce840b0f4515ae4b985370ad5164e291851f0a1d160616a85368ae7193c2fb456b815a09aa29ec525064914ee05680128a731cb420587288a6f093c12880128a3f095428f45338e621d2420487388a3f095c00944138826197c20c87de8827104c20586648a2b11444204411882219dc3f28830828311640a0845e8a032754420414181e2050408b44f98a4a0f2412b850e89e3256c00980af07b51386024837889a302cc13641b58a1a09ea0d9c8070f5906be0788434835706ac0da81b3035e21d204ac095012e143a267c043023106b61e68430801711cc0f084d709b60e6c26384cf0a0e06b400581e108e6136c26b839b098e133c28380490696082c22d8a73091a0ec41be400b83c211cc26d84d70736131c1ab800b02760a94077806d046e082408882cc82770aec09d41ad898e03dc0d682a514ea173a267c2a70542) (ReplayFast.packedGroup 6 0xbd2020c1c30082159c0dc8031004a00cc0aa87b70962126c0388523010e018402e87f70a8a083c2318055030e034455280750312031c28f835508c2015c10e82151251015e4a783e712a101560aa84630ace07cc02b80550962126c29180c904de06340ae824b137608242bf850f12be1184109894f127e0cac2a84213842a1224477892f125624cc195841f020d083e0e180410ace06e4012803302aa1edc258849b00e2148c2a280d100ea0624470821d119906260aa81b90f6e148c3fb803304ee223407140d184a6031e287853d101901c6012815503721edc018852313be092c2bf8033137601744b680710a1e257c1514041804a05540dc80330f6e12c424d804113be19c42a180710272083a038c1b902aa1edc4ef824b0ce2148c0c489a5111a287a020c025037200c401981550f6e12c4043804100e2015c02a80c904de0fa406385590b1a0654536830b063e2514167848d0c120632038c041004a06e4018803302aa1edc258821900aa148c064826f010e070c10a83e907d60c7c18c892d091a0572020c041042a087401281b9006200cc0aa87b7096208640f980570936148c064808703861fdc2a288c3118e0c2413b815f063e038c34c888d059e0b6403a8363053a01c2020c1c3119207cc02b8213037200c4012803302aa1edc258849b0a46021c03787f70a8a23ac44888cf063e09dc0af80e30d32223416782d911ca0d8c068804111b508663dc820f837200c424d81550f6e148c01980c9010e01840e1802505a60864460820f119120364ad83f88433070c10c8215117d0b4e02b805504de0fa406385590b1a0c2c0ca82cf05a60c7c28f857f06be255410c89248acf159c49a82191241159e1078215124515462b38091138622742a8893f114615044fd456791ea23c42b3889287d72074063412b82560fac409880c911b143c1718698909701e40018127927e0da44514079920a0da444c407589aa01d203bc9650afe24f201bc385003e00dc093809100f2153403b88fa8913122449d464590ba0ffc4254489803e24c44508947120e08541c381210911118e29283f11506143429e43e787ce118c3be8849051e1c0a2cdc95b07bd14f6326853c8acf0fa42b345638d32038a2a1c523049609f2085c10502150c264638469116108262a1860880eb2a94104407180e201d403b888680e303441d485990b3616242b1830900e22344445804111b915fe2878547879a0f2c0094227831a11c4113454385c619121b1c36311a622341b488e281a3150c2a385890afe0c241d484691169030e09080d10185227652180c280e323ec477889d08d201c22a5c3fb08161c0a258c52302aa152c258818d08f618221bfc381070a0dfc4a443ad870a0eb240ec38b1039290e1f4881c92ff0f5c4bf4a0d90820e6c5064a2f8f1e17543e846ad855a0aa43564a258902077c26b4a1983c208223ffc18104d917664b6819304f5159e2ec856713f509d623f8481023d09ce13a8272881f103c205872c8f6f00c402f81a68d3300943db466b85521a621f7c3c507dd01e61c280788487019c02e82428803092c2d3850f07ae17420aec155031a009c0ae824b0b4e201405885d087c70f8c2b987ff080219aa3f8c5730cf61fc420b88488097012c1bc473389ca138c3994a1789d20c8a503c48102cd1216289848493ff10f43f949fd877a28ac3d5811f05aa0f624f7c51f0026120453149e382ea004a4edc9a1018127563e884430d65274e22084490da521e621f86a88f231e541ef45fd8bfa29da3afc50707e11d763c88acb10d11ac63af82a905621ac2357c6af0d521abc156875c823f02ac0094071823e01c2406c3891019000e03b800280b301dc02c43238a362bd2190c32106451e6e1a4879a86b300341ac45d987021762302c52110f105962908604825b009c0b2410f821e04b233fc3c50cfd26fe12b827e904710e441149bd84aa2c6a228c2d505be0f7a083c7e708a21fca038c071020d26e60a282cc93630b5c1b983008c7f0a7402e805f0bde18fc0498042904f141454e4327904e0c9c18f831910f9209e413833306562202413c93b067221ea097c12f104d268e0d1816680e710f40768072890f121c52f85d492d70d2417c837a83fb14841f8403b856600ec224896b03f9266e2388b069087079c0b345d584920aa413245ad849617522b8c2b904a6289227ec4e502e216b42b884fd090d185e0c184b2813708c409a811901360b0c07b8a9a81370e844218119023a024c15c85ef1336173c292809b13fa185c13b86050c39026e29281190572026c24f83f0933708c409a81190742274422f80f70586149453a499185660ab4393458180521602469c36311a5263e1708314930f003405e4971815a10924b7c097145d119e233827892c705344df419d833a0afc13c493d812603f2096c093025a03f203ec07d0099246e00881e903de08ac308490d801a062a45cc3bd07821c7a43cc47b062212c243ac01301521d52438c24b085121b600780ba83630e640d8485f8b16214232ec2530cb92166147864a904f264c22f47e58a0a143413e47bd8a4609f20b9c027104d0236046897c81b7036c3f241098492137415881710f7a075c0b9810904c9215615984e700761124572484d814e291a421c13508bd21060f084da90630d3426d46c58d8a)) (q (ReplayFast.packedGroup 6 0x4fc1ed83d905ee047a253c47d0a1211ec08f83da83fb12b40fe446b877e16fa234c44710f10e1e00b846908d612fc3fe83ff0fdd08964c383868077139c01d42238162004a0d2c2bf034a0b342918223044a185a24dc5230496259a244c0af002511ae00b864508d312f41f1c1a1062f148c18b437f841e0dfa18cc9b7049a09a40bb8739064211a418e831908f202c405483e288d30c845834465878e0c721f1c24d04d226744db809301790eb61f183ad0d71118e1aa84d4820f041c22784530fd1116e0248118806b202c01a87a108b601bc334446184761854561445b90162aec3f1442b89d613b4036439789d629ac1cb8a00884b240c0f7441f92be03f449e8790880302d426943eb83aa20c21f4c241047201b21f3c3bd06390f96174898884e309c405d43e3887a11243eb43ad88761ad21d5c3ab0892110c3ec43ab8d76110435a40d381a6033443743a981de08da032c06502350076228801c871b2c1450741cf839e175c0e6438b8a1222e21c4c2b105661c4a003c0070b350e1e0038462870b001c2bf4381800e151a1bfc0070a7909d6003827486d3001c4fe4363800e27ba19dc00713c5047e003811e866b001c43a41b1800e06c2190c00712dd0c7e0038424863b001c2354319800e25c218bc0070c1d0c2e00389c68613001c40242f5800e2002169c0070b2503e600380f885a3001c50842cf800e1db211bc007046d022e003808a853b001c3044277800e195a139c0070ca10276003809c845f001c33f422b800e2992113c0070c39087600386488433001c2b54217800e16b209dc0070275085600384f08427001c29b420f800e147a104c0070b8507d6003845a83c7001c50a41b9800e294a0cac00714050626003854e82db001c2e7416b800e25da0afc00712e50576003897480db001c0364013800e004a09fc00712b504ae379876682530ad43c2412788f21c8a092c049041504860f08b0b1081042e2878109800e27b207fc00703c5031e1f187f080cb19cc08e406385ee0f6202dc29d01fd0166003853a804b09cc3c488bc800f001c01280590596036a02cc5f1000e0094014c2cb01cd001e5378006804f0b0c1664007800e009c19d8027000e019402c826a804f187c30d8007004e1054063861b083217aa013c00700c6016c0128065017202dc0a780db0be1001e30f860b0c3e186c003840b0c0d001e013800700520094193802b0b76035613480d18a1a1d7a003c025000e03043bb80be804f009407280d10052009c01280d50bca17ac0e881cb0b760c9a068c61f0526034430580d105121804147802710e21daa068c781021617b4068828f0eea04242f3410b818e019414480b70b4e17fa063c0c70675042601388270b6903461448603052617a2067c41d06ad031e05b85fc8187052c267409183ce0a9a047c5ab0b6615f42b685770211021e34f82b10e3101e615582ad0d4100fe01f8885063a253203bc4cb00eb142c283850d096e08bc19a4071899612da037c0b7135e016628683da80af1cec201872c80ab06ec25d404189aa136c115879c807f2a2c1908882806f05ac0b640358ed2008e14387a0803f219c4354017898607d440184c50e19000e4178864800300940aa81b900621edc019806100021294254800305aa147c29e83148007148c012822704960b843044001804a05540dc87b70066148c00084a709421fdc001822708c6063400b82810ac5005e28f86e507f1000e29180250496031a000c15503721edc018852300660324043806f00c201740e187f70a8a0094258849b0082015c23180010046005c18f83810006007c01b88c51166222401a8059024a165446b880708c2232c13b857e806f0c7c2de80550b12221c2cc84690759007e448805511b5000e1c0831f04de000c1f4812b032a16242cc801f07520eb403c401f88be225c02a8876802f118c064826f00c2017400b88b712020c64095845f1215005e23180c904de01bc030805d003e117c00b83e507121fa43098319138a235200fc26f08ca117c00bc8e712ae22941f4838b006a2712000c02502aa06e43db803108c6021c030805d0fee0004483801708ca117c4a54017837200c40438001129e1fdc4838025006605543db88df08c60324137806f00c2017400b838d070e252c4a384610856085c04888f2802f06e401880870002237c3fb8907024215144508035003e01040378070800300940dc8031006605543db84b10a8a148c24d8057008209bc043806f0fee005c44588951146227c00f812108d21e6419583ad0b3216542a985490002030a00bc017037215140aa87b7006600c429180250962126c02b808711a20cac1b4837d0fb5005e01a81b902aa1edc01981c30062148c01284b10936015c02080c904de01bc3fb801f002e242447f838506560da400c83ab0b8a00dc2cb812911da150447e803f04ee057c082807701c5005e00f8035037215140aa87b7006600c429180250962126c02b8041019209bc03787f7024211a400b8075109624fc4558019012a033c09f80910abe157447a85410a9220d401f837f0216254203ac1b9006201bc02084690242007c01a838500e315242ae813e802f048401a808f002e15341c2812680af05542468401031901562de80550b0e120c2a089e503e627ea02ac36900320c5c16885bd0ad2) (ReplayFast.packedGroup 6 0xf0a03ac3c30a42019c0bb855880df14842a4403f878600fc188847b04261f8201fc03f002a0f0c0378077099601d423d87e080ef28dc133856880df09a40fe8076807f03fc00ac3c3002a27c42d3803f0152092c29282e100de02561258593012902a612583bd07062bca01fc3c3002a092c2d389f1157200fc037c87101520554009403f844a00ae125847b14c5005600a803f075e0f0c015831100de02c42238185060a034e195803481630f0c0e281bf093e0f5c134406f88f61f84128824f0aa500ae00a803f075e01bc01587df060a165a015c3c30a420714015406f878611ec06887e0802b0f0c290801504d61434128824f067900561e1801508e201bc133817f064901be1e1826909e2019e06a83c28057151c1344015805600fc03781b7016209b41358251044601d419b826b075e005c01a8581065e034c1d388af123e0054442403f80ce00fc1d783c307ce09ac5188305006a084c188832687cf0f0c1f3826702ee0c8418e80a908210f9e1e1852104d2074c0e5850d094a0fc2033c06704d60e26128824f0a1a141c19e402b875e00aa19ec3c307e20c440094067807e0ebc1e1806701520cf4133831d02ba00ae265802b00690cf6134824f053a09a428683c3033f14842b14067882200fe1d783c300de0cf405889b7006a00fc4c98595059900fe136826b04260c4412881770ffe26dc03381bb12da067c302803f045625e2033c26b04a2142c28389b7077a01bc1eb8a3304560e241f382cd0082019c27743e789a6084a19ec0b104d60f0c1de822300ea16041ef422384da0f0c1de84cb091a0f7a058c0b1049e0f0c1118507077a158a058c0b107ce0f0a19bc6e502bd0cc6290831f097500ae01585c906570cac19e8331066e21f2197c32f10e50ce60bf8471064b0c942328012866711e43f0432b86720ccc1958884867321fc19c894289a7141c1eb83111536134a2d6c04507610cbe474832f11b10e9e1d386848b570d3c03643c387f201bc063c3c3018d0e9e1d3866e878715cc1e145a1904a08ac4f5421f9306127c50f40898112087a2cdc10909ad165e01f80348b17279413f436d86da0c0a2a8c2ad0aa1019e02f8067029d07ae0ff81ea882f0e442574405931a09b406f80858062009e02f805d010a009a13dc2e11316263a09ec2c704f500fe09e803e87870f0c20b83fd0cf50f0e3438405109103fe1e183d907b60bdc058821301fd06de0db89d904d2299c13645418b16165a23dc50b08f615022ccc3a71041165e423845310bd165603589ce8b2712a413f40039576000c3f144d985a213622c6c80f087a1af2224c4410876112436644a394a20bf618f82d282af28fc1b28a7b09c2055c16b822b04e606b456441678cee05f40ee84a302cd001e17e878b000d051e0c3858c8087051c021458d84d2142c128824f092a0be617c80128b1315144fa820c87f70fec3b783ff0ee5161e109826a8aff0efc2d08a928adb1b2421e883a8ad710f433e456988e21f8229eca81092d016602c84468a731f745138533815e0b420feca2703fa1f7227ec2af09f904c6155853c80b704c402d4359801e0d621dbc3c1076d0cd619a818c899b1074266441b8cf2106a207c40f0a65086610c8446881f14e420784150e69159e0e58a951585158e18883f089271324249423d808e08f21ebc5210a16158c1094235833e08d40e642ff8a1e0a041eb82fe8a8311f42a04563862212ea2afc3c50639154e111820904d90f1e18883c6878714341e183c101fd0a2614485528abb0aa414886308ab3151c2a4826a8aa72b443ac45518776114c039436f86de1a5c15586a28a9f0ffc36543fb88160fec3be405982f601622a6c44702ee01622a5c13507e90f1e1e383f08a930c841f845478a1a0fc2223c21304d10fb609a83ec80b3084c02c826a817b09a4135890d01790dbe15982ad0e210cb622386930df90c6e03581a685e70c6c14382f286370dbc3ac413d827a0c6c43d832d1101150e1de8063023e28aa2a0c22304d50e261de842f086a12fc22b809884bf0e2434d82af0d49021e043825f05661aaa223c447087e1a5229ec2b3055e1a8a278c311042512c617d8214812b025405e446988e229c416a86ec870f11a435384430ee50e1600982d10c990c8e17d853c84bf097c1578086842f11042ed832282c30e141c384bd1302058423982170a46068453882d50e3d123e1c0842e88eb0124559438582c20e1c25e852303420e94538839f0f3e09e21bfc6c302f1085e1c38161097a11c40d0816509f2085a0bcc1790025085e25e8b09002507f623a8477044505ce2a584b082c30e1c25e81610cee05cc372853c82e70fe41c384bd08e213c40b08387097a11c4247867703fa0be41bf416182c2092c0b9838708e2148c4f8817f070a20ac2a1828112fe169a0b9c38702c211c410b89f082c315040b085e1070e11c429185430bee0b4c0b988268a870e1c2388b228a830e1c2388a5a8a7b11c425b4003882a000a29dc2c104f1124628584908a6f057c23a821683c7125c17c81e2892317dc248451f81ca1fdc07144f18dca13661de82d283fb0bfc516816503fa1812269c3bd07e903c61e280f08197032c26c44c5898a0abc15486dc899f1fb43fd44c58dce0aac36d44c380ba293a25fc3bf0a1d12de09f82d289631be41ff86fc895b)))) (q (q (q (ReplayFast.packedGroup 6 0x106c08b40d1843e0196200857301a228ac17d806481f3000c014821f01f2081c1068a8508e2037454082fb038a013207cc21f033e03e20e0c3bf038108161df8205097d09463d5805315be1eca07cc21f0052000c59280f90a79093e1688193002506d629184c90342124c1278468827b082c23884950a460bec0da820f154a04f2127c523099206841d2823914e207f618984ee83df083c57941c5841e06d4552852300c2293425d87e1062906d60ee84b681f311c407c8193064504c61b78131056219aa0cfc4c90f45064e12a89a282c70c94009850d06220fd207cc193134a07bc0b18abe80cb02bc26c4053877a14945474029843e11cc029882505f6083c531857300ca282c4fa802880cb087c412805308e60bec1078a630ae6005450585f301f214fc29184b705a6067c17f800d096a07f40d18843036a13a40e28065056a084c10485110a322962109c449042503e653183bf01f2070620d807480fb0b1c13c40538a7e282c03e805313ea04e63bb841080a701f410f8825082220fc4d081ed04a20ae4029813880fb2094505801500fa27d407ec41113b6039203eca0b00fa03f4106804d132a07042db40fd80fa087c4128411134204e42f980fd15d501f6127820d152a01f40738410849f005410f8825082220fc4d089db049d03e615c8a4903ce03e208ec0bf023909463948825041a28f450f842b049b050c2ad4053941611cc029824d03d9093e505847300a6093c0a6803101c9093e166824d934e1682029c52304a60ae457580530a1e128421684d483d32164315413988e620fc09c84eb09da29a40f484da8497074c4d982318dee191a116c22505f608540ee8207058e0b3a112c4950a661d8a111c01505121bbc14386ea843f087c00a82870439087e3dd84150f4108763c684150ed1086610c82b1055e188210cc62d0566188a104c25f082a082434e82af0d51082615982088427163420183ac84130ac438b4205813201d20e9c3d5082a1dea0e2c1d309ce07120fec1df144a27ac275835683a71f6c20a8816838b1d1c20a872e8383127c1f98a1e827304e450f81e900d629a20c3c1870c8106fe23c8706836f1bec2058704833f087c265418b8a1213520c3c18708320ffc31b41878c72101c39d4185830a10641ff8626830b1c0c203862883031b5c221886282ff21ac26e886882f71b64221886482ef1a84221874882270e041a48435085e06bc089839306f101c6038882082d70d0c21341658ea212143a640b1821202c4009415f8212118c009415d89ea01e20aac4e30a5d03fe58287b281bf1894221868681ab11e426b896d0965034e21584d480b301643a940d193f2031a00fc01f091502f656c837a80cb215c032804f00ba040a05cc09510d102ce23f80b1923601da056c35513a102a63e187bf0fa902562718820803f295400f4089876e003c36a834f0aad01e62898ada801f003c03c40858f36004a03cc3550da901de1a584da80eb16e4218407185e220e202fc0ef00bd01be07885ab045d01a6165811880cf1ccc3a584e71035017e15e89c0804f009c31e405989ca21a2013c4e50d11005600a83c3004e27c41258525000209fa013c015004e01640198545029202cc08e4059802a0f0c2a68059005a13444bd800102c9016600a83c3139200bc02f805d048201a41664027802a0f0c02c87df0066019c3fb803102fe009a033c4050029016600a83c300ce0164019806f02f61fdc0188027804e0a741268ad280df15144ee820c80b300541e181810e7a08ec39c87ff0a0e142c12780df0d320b3402c8ae10e8a165411e81b906220fb2033c0150786019c037818b00621fdc127805d0112009a037c01500ce00041e181c700de09ac0b2821280df0f0c2908067078605dc190826700de0a7417083f080df005403383c30386037c166802f00be0174034c3190585019e00a898d04da037c0428269002a09b410985070a1a037c4c683c300b2019c0e682cd045a0b0c188854a80cf0164134801504260f0c3bf816480b309a400a826d0426037c4c683c3038207241eb82cd062208c41f682c2802b019c12583c3002a01a455c805880d3005403385a7015a0f0c4f8853700ce092c1e1852513e2162c24d8067802a019c10c83c302ba067a033c01500ce291413580b90821019e12785070a1a00541e1806707e200d42c0832b07220ec455b831101020872033c4cb002a0f0c2a6802b8a0e14342b14015802a27c4033818702f6284c1e185a70056092c55c8525066a0254112402b802a00ac1e14067802a092c4f883c30672092c4f8849b13ca2bca01fc07913221aca00ac06707860c442c383c300ce0c441898015007e01bc03a826706721584038806907622adc02f82cd058601dc044c521031624344c2899f0abe257a038c06f00e101de0b5841080eb0f0c188844680df01bc1338177064a126425481d080df074c25281ca802b019c00a841700de09b4135820504a216041bb82dd0412057c038c4cb01a501be033803f002a0f0c2908313062212bc0388447040a099c03781870ba20df2037c267040a0c4c257852100de243405e836d063e0c741bb83c5132e022407340718786148401f87df006a0e2413485d1038a0caa037c26702ba11c428740678786148403a806700ee09ac037817f02b60554038407781a2) (ReplayFast.packedGroup 6 0x5144b48a8e81cb0fe4292819d07de258c22a845700d901be002801d090601f407280e905722bac037827903320004256800281d3120c00e807d000a03942898131027a03a40e9413d87c21b4c3a087250aa21cea074c16102e203a44c4810f83f6041a074c0e90ada1b4c20189fe81d3110c21b83ff0d8d039657f8a3b015629040e087b30a760664115406f81ce043c072400580de007400284e5031e0a3c371400580de052400e81610a4e01340b9857101c6027c00280e90ed600de241828f098a041c01b817108161b7a083c513045903a6074828f04a103a60db843708721bf2002c14901c6027c3bb852501e20fbc2258455000a0ad429a85df0ed613f42074005859a001413c406f81d205241fc852500ce06743bb80e312c6119c05383210582004c0378a8e81d30074060c0b5080212b451d800d016a052408b82f5033214ec5748102810b1394260406784aa019a03ec07d0a8609540d1842880fb0ef44d98525027a000a023c3bf04da094c251401d802a00740dd801d010a0f8c2b9401d810a03a4023801d029201f4060823f164103062b88149034a148c2f98729040e01b41cb8aa5062d01f600e8085090601f4083818c80fb0074241821d00a2148c042818d063e1c72023c01d010a03a40f481cd0006011c11f8b21028a0b1411b87e506261ea2023c5f3041a081c0238545062e039409680c1068a01f20e6c01d0906021407481e900a2030428f410783460c5a074c01d038901360a48653016a03a200ec0850342007418b83f8803b08ec0428329034200b43d181690a4626fc57f81cd0be605841c5829d04260074358804d0382041c54c401d816a00741ec41cd833205d40e641e9862e068c1b4401d8676007418440c5904e0f62042c085018906ee0f4829305221baa056c32d051e0e1a042c1bb010a02b420941f182da05d402a416d83421182056c1bb01370ef40d0852515e6158c1074055877a2bfc0d085250bea2bcc3b882c104ae083c4cc8163062202244e88054810b120c57f81a1047614940ce85f304f210a44df89690ee20954056809b147e081c04281f10442058a04dc33b02c60c4402a89d102da1e6c0a58047013502b6241823b0be60a7418281a1085209543b889690a4a26fc0ce8aff055a02b4394820700da07c43d68162815b0cec0b1831100aa193c05687f8855b08ec2f9829d034210a412a87710a4a26fc0ce80150006071c19d80c102c60384188814d0362193a126c963049a0fc214ec19d0f56258c126c31300d906ee2b981bb047609340f682bf0572148c0d0829d0e52081c109882703e10a760a48340808702d4021428980c607ba11ec479096d06ee0dd8572842710ac0df41bb87f206ec0d08523137e2bfc11d85f304da084c00a85130a4e013426e8279056a1ac408385411399084e0df842b047a01dc19d41bb87f2000c0dd8523137e2bfc11d85f301f6148c00a81610512084c2fd82048427000c0b481d30426013454c86af0562153a144c523047617cc0df8963085509c62b0837483df06840f7426d877e1e6c17e407780ee0bdc1a5820306f5045611d810915861ca410382e7022a0d442ad81b9059909ae12a819904fd09a6024865f148d099e215883284bf0d2c00942518f062b143b9408b8092022c333424f80c60852116c5c1163e01e2065c06b068e08b4065423381e6029c08b422d868e0e541ba422581e20d141f440d3820604644d489b101a5022e0a5814304760d940ed806d068e1d3c270808b0c220c0a07ec0fd1431088e30884d703ce004a0b9c173051e0fea110c45d13a21b8210ec01103190826263813a83ef07dc13941f981da208a0fbc1e7059d06d65128542831f139438c40658f4e01941b34107820e10dc21e86d2820f214422186ce811f023c54340ff8b8e063a033c199085100d623c82d28007000c01a89f1005300ec014828f043900ee384828f0f1900d600182228053105437a4003805200ec001806707fe10543f580350f4a1eac0d08aff073a14ec07f845c80cf00a442e803b8a52041c20a803b0476019c01a4107807608ec08381b5000600a414387fd0f76100c57f85f303ee211a083c1b5007608ec0fc80678342159a01dc015041206d40148003007610541ff83ab00ce144401a81a115fe14ec083872b03ef03fc02941078b8216bc0b88a7900f20ba427d8a4100a61adc3f3810700e61f1a01dc8170052019c28889d30b8216bc0da86d303ee00a403380030e8e14440b88a790076215417482ed0466075452080350be629243f980530f9215443f441f7852218e43328a78836b005410e4193852219b2007c3bf001d061623e819280ef11fc03b40638782018a02ac055099504f600a85be80e70ab4039413986c2133202dc63f00b504861388a3a81fb078409082a50eae0e6c1d440f987362b5a068c22b091d01f629283c9151d01962748786809b211426740318c860a3c0c240298052087c068804d00ca08ec11f853d006204e417d813d04020854006824e80cb0344026821f00ca04e4110807c809b0344014821f002a03e411d823f0a7a0134018813d01f903e601480d1043e06d401480150006034410f824301f207160e9828f0dea105438440f984a211c458840d1843e000c07c80d1040e08b411282fb042a07142b983bd03ed07162f980b50292)) (q (ReplayFast.packedGroup 6 0x17d2007c28901c6003c00e8483004e107c5754027801e00740008027018e0ef429280bb090600bc0b6805507c500be23c8525005e010454d83f31469009e0018001000a007406383bd0a4a06841998027012a0b340a7808303a2072c25e816913320f941ef400f803a0efc57f800f006900760028003090600742fa82b9057e0b0403282c90a46068423c89bf04fe040c2868255041e065408b80b101a601dc187811480cb000c00080050bea0b0400e8523034211e44df827f04aa0ebc063816308ba0e6454d839d074500be23c804107e6049a013c47904820fa42158adc803b0efc00e8035137a0edc0328112803b17d428980950b9a15f416082b50146148c0d0827f048a026c00a802700ae03ac274801d052e1f3c10b87ca800b00040018005005e1b143fa8445011e03c41a280af00da0afc05240af802a26a40a5804501ea0472052c1a1044a0d14166818302960ec405289e902220de2052c349044d023e3fa81a10bea0b04033805783421dc429184bb1306029402b40678f3e0e841cd8057904e10ba017c003015e00140478001002a000c241805701be00bc03381f107c5019e2928003105206041df8483152e1094235817713aa05c403381d7114e033445d402f8242130c097802f01b5023e001808e811729042e382d504ed01d6292801508d60d640d08075039600bc526833080eb0684078824104720b1c1f4822f030603e2002c001000601d424180150fea1114362808b014602cc181800480eb000c0008074817709540cc89851206281a057c865086e216a052c39d08bd023e4328441104101d6241809b00e9022601a806588f20c441a5806480eb0684291847904fe095428689bf002a0f641ed823d017608ac03182d5102a0e3425d81af09d6117a032c2f705cd011e1a5874e808705c4047403f85621b62010c6ad0ec20ac4359401b80361c6c155876080370abc1548726800300040ce852512d2068429d824c800300041fc40058b22032c2d683b28003001400180c9035209bc14a85790b0a000400d8289004100b60ee8a48804308ec2f980ab035209bc29181a115fe010c18f8205075e02b4060401b800a000c0008021003602ac57f8043008e0c7c368803f034200b406240538342005419480a5039500b600a82e905ee0194018401b8002001400180ab0a46068457f8043063e14ec102801a8043001400080030042120c02c851301562bfc0218075008e00fc059883d0da214542e6820f006a0cfc4b0859f13ae0ed421082b50a02214a010c001000a000c02180af00370ebc0568052800b00b400180c9035209bc14a85790b0a15ec2b28001000a08ec0448a2b076e07cc0d4826f0a4606844df80470676004c22c851502a20084454801b121d02262f981a904de0ebc056852303422bfc14e89bf01f60224060c4590a2a247449b8211032d02261df80890afd0016001802d00020304515848302fe144c29181a115fe26fc01f80470da214542e985b101a205a400f82e90009034629181a1137e0edc10780130bb20612060c003015a0ebc51d805280970efc50e834d098625f4025402d9456148c0d0853b037e10ac0a6802d01c1014e06481a904de0a542bc858503422bfc29d80530a2a116448e821b02a6008449c892702a2269a057c52303422bfc23c853b040902b643285991015029625e81691532041c3c9407585ee07ba033c46f02e214ac1df87b113aa0cfc12481d7061a2ab2032c4bd0e3d010e03387ab0622047a018c485090601940b240058a260f7c1c584bd02ba0012013c3bf00e9000624180b50182010c0a4823b0cc2045c2ad81ed05720afc33c806d07be1e542e383010bde0b6c22880d1074203840af8229040e25ec000859c803b1f443c78249052d00162868af113ad000e00a801d000a063c00e8003000a120c1488026800b00140018412800b000c05680a5000a000c00e829104320394057816102e2021408382e9013e0f7451985050a1a09fc0d0803081cb03942b586d2814b000c00e80a501d2000c00e8291015f18e420a8632814b001405780a5049502be001801d02c20a441578171015e043c04240af82c2039433e843b0326018c2b98a2b013e02bc1b18683164a11bc243865a81cb105421b866280df094c15c87bc800b000c0dd8a3b0006001401bc86d03dd001652082e91476000c00e81610146015c0378187000a00dc07280e98c5a106438b40e585221574242863a80df028c51d809f14820ba4001816100de02b611880a588321e32037c29102e229e404285b30aee175432d84410cb10196042879280af0efc4de824e806f02bc29280a3077e0d8c08483550081001600282910e2e110438a40058c72110431a4003802a0074037800309ca103a001c057000a01bc056801d02c205cc2b8813100061dac28985cd0b3e16a42ef828f006e06dc1308a99131201e41e9846d09f61bfc03286fc800700740b985710262149429380ad0906064400181610a260fbc225895d1396174c27482b50b621a0453e876b051e00dc07286df014a1a42072c28f006e29e455183d30dfd01f60b8810680df0074241805700fa071202bc01d00de1394207806f09ca0074241807d07c2015a071c1a10a7501be037876b003a001403780e507f2038c04f857102621b040b0810702e2103a071c52501c6) (ReplayFast.packedGroup 6 0x2d600f88208167007c40c40b1803e1b62057c01f10c902a600f87d2814f007c41c40a5803e21aa051c01f0ea502860d6808e81370bdc10a40999526023a04ac2eb0045024e1938022806b005401a4091828613ca047c7c110b5023600f80d6811709640484089848626e2042c01500a5020e12383d080af0b7417284ba807700ec02b868e808f014c023802880fb144c0aa4079941a0784104407784be0dd203ac9b30083007c020868e80e727841064071802607d43d7406f82fe1cdc00187b480cf14841e3405b80b61e52032c3fd0045016e00684ad13cd015e14380150c9500a600a8028809b10ec026404b84b2012a02ac43913e5014e00f879680a313ac419404d89be0daa025c47d02cd00a6014870e808f000414187c4801f150c0074043840e0774009404180760a1414580150f2d00fe215810c80770054000803b05e61d6a01dc03f052200ea01fc0010ca900f60ec82bb054900ee00087c4803f000410f401983620624270400380060064246874f14f60e3c55b80490032291c22d8093004225ac001848d0e9e116c53d838f095e0d941d8805b059900660a3800308ea28fc29c82cb04d2162407340038c3200640018a470126116a001c00305960d92001c01f0296186433b803b007a01ac01f835f0006104201fc3b109c100f633a82c904e500ee0a3803b007a291c22d8093007e049441281df05f100fe2468047004100f6165814b028628fc1b2848d03b61d3c1858a7a807711cc02486190e42007c33382cb0296050c1b2842b04ce04b42fc401f8292007a01ac0010eb9009611c80250eee07240de803500760e842e583e90a4214140d7845880771ddc18380358386072411c8241011a009411d839d029201b40a0813300d2045c02780a703c609c2012c14907320fa4099813500d208ec120882d002a050400080350eee07240e18497004a02a420781710ed500de10f87c4804b00940d94035837a039a018c41d08b100b60a5806c805704d40dc4023804600543b440239016000401140278776114c4fb402182fa004a003c13b0545000e024896b000e1e2c2444001802a0004001401f8c32213400c40018002007c12a81a315e5007e23884f9064a00ac009401d907e001200cc6770025001623b817d0929000e0028003003204ac00c800500060ffc378828f0ec9000e001800180020014401401990160016002801900760064000800310b9006620a800590ca001401b8019006226aa00cc3fd109d00163878003000221a2001c4c908e20e940d0859d073e000c29d83e8800706842388523099226fc2ce837f033d000600a80030002120c00b400380061e5c00f8005020a07cc02080c90002000c0a4801d04a615c452482b9014611640ee81ed0a2a07fc1008273004e244447c889b024600f429180190502244a00ec041003e001401081490002000c241801d0a5a02540bf870f10ca20e43e98049148e05bc1248119013e024c13280eb021215bc2cf857d10460a641f5885a803b010400f8005004205240008003005a11143fa804b0092291c0b7809f003a10fc3e88a2f090e15d423785b1006a218a00ec7cd003a121c2ba846f0b6220dc01ac48b05d21642016c041003e001401080030292000438787d302de0aa44c481070b4601c2010c149136a198401a813f005a008201ac0b50002000c24183df0996171c05683af0eaa22bc13089168043259433c4005803e00040018483006a008404a817f0e1e219436c88391552160c0b787d30baa15bc2cf857d07ee213c29281f910b60d341e28435000a03ac094402180de000c01a86c5000200843878aa902de041a01ac003003e0104000803502f600fa01ac4830a5a02540bf870f0b0605bc02183bf0f3600d2021c7d304921b64432885b01da113c021856f04ca027c51584cb08b2246447b80510201010e2cf84f7089a13a40da884e807f000c021803f0a26041c03c8989013e13ec174806f146628e428a805480870004001802782de1c3a00fc0030f2e007c013800300020bbc24180590086219421f883880971c2c21f87008087041c4c483d31071007e001879700de0004020804d0096000c00d8001003e0bbc021801b090601640c884cb00a5010e4ea818100861b62025c00100820134001801b0002120c0c8804b003d01563e986d900e6216a025c2ef0906132c241805900a61b4435f83bf0112012a029c07d010a027c1748a391466116428a8918803f0bbc24180590a2605dc0838989013e0ba45198a39003d01060208003006d010600080030e1d00de3cb828d0d1d00c61de89bd06d100be05e83ae80030054001879700020aa40018aff0fa5009e001868a803f1d0c35087270aa21cfa00ec7790baa1f32002ca29143a04cc04c827c800300140008410801f21b41db4005801e00140008003003a0a24241817f018e007c00a823b02da05a41f184bd038e2a6402987930d1a028436b401f818e068400f83bd002a00dc1ef401f802a120c17480ff006212f40e7401d803a148c135824e803b038c0078003000a120c0bf85130b8216bc000801d018e007c11d816d07c605a40e384bd1532014c06c868c803f068429185f504fe1dc412a82570cba0b2408c8163132a013a00ec48302fe0074045807507c605b425e81691532007c40f82ed101100760d0805700ce))) (q (q (ReplayFast.packedGroup 5 0x79415382a50a161ba2008c00300120014045800b023209cc0fa8013054e0284119802b007601ec06d400b828600b2002c0cb01ae037a001c003019a00440058003019a00f4061800502760e6404c83f88017000c06682a30a1a0072001c02f0062029400580b3005e02bc0018aeb006d000e05a8343089e000c01a846f0a26147401384ff048a0d9c15185a5056a178c398400b805e002c00c403183c22884152850b00f100be0578003006a144c000801500a600bc052846f0062012401c81dd10220b1c0394039800600d428980eb00020054029802f014a11bc018824f0067113c01b80a70a3a091c1dc89ad10c100c60528437089e00dc28e8247004f02d41a189f7004e0ee405d8075014d00be07781e1098e00fa00ec03d0186037c04781b10732046409d8acd054900160638005011d0066024801508b6046c01e80c300d20524164801902ae01cc151802f04b6026c05f400b83c201241b282c701f9000e00180cd01e2002c1cc801181be032c06480708017033401e80c300da001c09d80910a1a142c12d8259054a080c06f822b0929001606880d300d9000e00180ad0006002c0528039000a00c403a800b0006112c05280b5014e025402a8a090099001600580a50006001403a801d000203741d780ad017a02d41a1895301ca038c019806b0022069c02b40338736039200ec0050a0a012c06240058006002c00e85030a0e0294056806f000a0c9401980b5012a029a037c0ad014a0ba4290803280730d0c05a4033816600e200ec003003a000c1d780dd001603d45248aeb0572094c41580f3145a01bc24681eb070a09ec0f68033012501be1298003015a0ebc2388a2300a6002c052806f09720bfc06080b481eb000c056800b014a03dc17480f5016903de05683af01ba029405a80a7068602544a080f70636039201cc0b500720d0c026858f0b3e02f421040f7868604e44a080e50736015a07ac343009a163c2cf80af1562029a060c34303aa03ac14f828101c622b41a180c104c62452078c0cd01c2028404782e300e1038606680e081db167c4b08479015e02ec076833f142e1352076c0af12b202ea059c437087602ca011c409004503a620e83ce81cf107422e40e5883a0d6a071c41d06b9023e218808e81c310cc04740df886a023a06cc353011d035e1aa808e81a7115404740d188ae023a066c0f7011d032e1e5808e81930f3404740c7878a023a013c51b004d031625883d8818310ec0b540478162110c057400f8022003a00fc01f008d01be00f806e8037007c00d40ad803e02b205cc01f0171016600f80588073007c01c40bd803e2c6205dc01f109d) (ReplayFast.packedGroup 4 0x2624199825d0c1a0232004c025000f28ac0208007015627e417d8021000e27e424680b7077a02ac17d81790922266a003c0150a7e007a002c003006a02340298aed006d000e00d80870006002400c803509ca144c0028085055e002c05780ed086e1732002c0411366000c0048005003200d42728513001a11fc0538007010a03ac157801d067e136c14f8ad2801b26cc00880030012001404e800d0902004a002c0cd000a022c04e4025877a155200ec4391409004e00981e70b36136c1cd80ce8033000c0514011800e02bc0018009000203cc0758085002a145c005844f014e00dc01988230a3a11b42d285e30a6213a4111400b819a0042003c0030012001c030800b00a2223a005c1490081001e0018009003200440058119003a0dc4003804500f6033c16e82d70125001e045882d009e001c12d8076803b000c00480190016045c08c8011003a039c02e805f057a18bc02781f704b6018c05f8089004a0b3200ec0030012006400581170232022c008801d010201fc03d8027005204fc190809701d20b6416f80928053000c00485dd053600a411980408053042c08484d5093a12ac0d581d10051009e00180090032002c08c801d00fe0b3200ec00300120064005806d027604da008c0030012006400880d901c2037c1d0818a8033)) (q (ReplayFast.packedGroup 3 0x66c2068013046a07f4211400d802a014c03a8047000e00d400184bd000208ec01b80b50162091c158807d0aee09940b48ae08017027c5154003808227e40058003001e05d4174801500ea011c0b48007006a12b4008800d1311003e1de83db0016001c00a821d023e056c0ac87e08017001c0058015008227e402d82e91366003c0238a2b006a000c2a18013014a121435881f503ba0a8416380428027077c13a820b06e6136a001c007002a01044d9804713f20ba401a800300b202344c4400b808227e400a89b3002200340054011800e02e2006c053056202c2005c9b3008e0ba40038035090a02943ca85c70002) (q (ReplayFast.packedGroup 2 0x401180a680030ef450d8001006e005400580070006148425e8001001a029419980091456018c04f81f501aa13a400280a90a3a15bc15b8a60801b003400580a2801b005400380351456027c04180528013019c004400b800e000c00b80030a4212f41de80410016003451583d900c612b425380ab0676) (ReplayFast.packedGroup 0 0x5780650176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16339 : (runProg 6 (evenMask 217) (s16339,get4 s16339 0) p16339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h56 h63 h64 h66 h69 h75 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16339 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5694 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1105,(R u44 Z2249 44),(R (R Z4358 u56 56) u120 120)⟩,⟨⟨(R u71 Z364 71),Z6864,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1392 u75 75) u92 92),(R u121 Z2551 121),(R Z4881 u124 124)⟩,⟨⟨(R Z650 u69 69),Z7463,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1761 u66 66) u100 100),(R (R u57 Z2948 57) u61 61),(R Z5155 u124 124)⟩,⟨Z901,(R u7 Z1984 7),Z3620,(R Z5388 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),(R Z2316 u61 61),Z4734⟩,⟨⟨Z452,Z7017,Z452,Z452⟩,(R (R Z1495 u94 94) u125 125),(R u115 Z2646 115),(R Z4935 u124 124)⟩,⟨⟨(R u7 Z710 7),Z7636,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1824,(R u121 (R u115 Z3058 115) 121),(R (R Z5219 u56 56) u120 120)⟩,⟨(R u115 Z952 115),(R u71 Z2023 71),Z3737,(R (R (R Z5451 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z270,(R Z5794 u124 124),Z270,Z270⟩,(R u96 Z1225 96),(R u62 Z2362 62),(R Z4787 u100 100)⟩,⟨⟨(R Z491 u66 66),(R Z7237 u75 75),(R Z491 u66 66),(R Z491 u66 66)⟩,(R u96 Z1585 96),Z2681,Z5013⟩,⟨⟨Z785,Z7803,Z785,Z785⟩,Z1873,Z3373,(R Z5285 u112 112)⟩,⟨Z1006,(R u121 Z2117 121),Z3833,(R (R Z5503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1302 28),(R Z2453 u127 127),(R Z4840 u100 100)⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z7277 u75 75),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,(R u65 Z1701 65),(R u62 Z2781 62),(R Z5066 u112 112)⟩,⟨(R u65 Z853 65),Z1924,Z3471,(R Z5338 u124 124)⟩,⟨Z1058,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3883,(R Z5666 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5703 u100 100) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1126 u94 94) u118 118),(R u44 Z2253 44),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z6909 u75 75),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1403 28),Z2585,(R (R Z4891 u56 56) u120 120)⟩,⟨⟨Z657,Z7473,Z657,Z657⟩,(R Z1788 u51 51),(R u121 Z2961 121),(R (R (R Z5175 u56 56) u112 112) u120 120)⟩,⟨(R Z911 u66 66),(R u7 Z1995 7),Z3645,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5761 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2334,(R Z4761 u112 112)⟩,⟨⟨Z469,Z7104,Z469,Z469⟩,(R u62 Z1507 62),(R u115 Z2655 115),(R Z4945 u112 112)⟩,⟨⟨(R u7 Z722 7),Z7698,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1828,(R u44 (R u28 Z3091 28) 44),(R Z5248 u100 100)⟩,⟨Z970,Z2052,Z3763,Z5467⟩⟩,⟨⟨⟨Z293,(R (R Z5800 u112 112) u124 124),Z293,Z293⟩,(R u57 Z1242 57),(R u62 Z2368 62),Z4793⟩,⟨⟨Z546,(R Z7247 u75 75),Z546,Z546⟩,(R u128 (R u96 Z1642 96) 128),(R u115 Z2696 115),(R Z5022 u112 112)⟩,⟨⟨(R u96 Z796 96),Z7822,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1902,Z3382,(R (R Z5296 u112 112) u124 124)⟩,⟨Z1015,(R u121 Z2125 121),Z3866,(R (R Z5525 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u44 Z2472 44),(R (R (R Z4846 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z7285 u75 75),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1712,Z2825,(R Z5081 u112 112)⟩,⟨Z864,Z1937,Z3505,(R (R (R Z5360 u56 56) u100 100) u120 120)⟩,⟨(R Z1070 u69 69),(R u44 Z2198 44),Z3990,(R (R Z5673 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5728,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),(R u44 Z2257 44),(R Z4594 u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z6916 u75 75),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1410 28),(R (R Z2608 u118 118) u122 122),Z4904⟩,⟨⟨Z680,Z7536,Z680,Z680⟩,(R u115 Z1805 115),(R u62 (R u57 Z2966 57) 62),Z5194⟩,⟨(R Z916 u66 66),(R u71 Z2010 71),Z3675,(R (R Z5405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z5772 u112 112) u124 124),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u71 Z1175 71),(R (R Z2344 u110 110) u125 125),Z4770⟩,⟨⟨Z476,(R Z7191 u75 75),Z476,Z476⟩,(R u62 Z1519 62),(R u115 Z2660 115),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),Z7713,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u44 Z1832 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5256 u100 100) u124 124)⟩,⟨(R u28 Z987 28),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3780,(R Z5479 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1271 121),(R u63 Z2407 63),Z4807⟩,⟨⟨(R u44 Z553 44),(R Z7265 u75 75),(R u44 Z553 44),(R u44 Z553 44)⟩,(R u1 Z1663 1),(R Z2741 u61 61),(R Z5034 u124 124)⟩,⟨⟨Z811,Z7831,Z811,Z811⟩,Z1909,Z3424,(R Z5308 u124 124)⟩,⟨(R Z1021 u92 92),Z2145,Z3875,(R (R Z5570 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6749 u75 75),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u28 Z1346 28),(R u121 (R u115 Z2535 115) 121),(R Z4861 u112 112)⟩,⟨⟨Z629,Z7376,Z629,Z629⟩,Z1729,(R u57 Z2935 57),(R Z5129 u100 100)⟩,⟨Z882,Z1954,Z3564,Z5374⟩,⟨(R Z1075 u69 69),(R (R Z2239 u75 75) u108 108),(R (R Z4038 u56 56) u120 120),(R (R Z5678 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5736 u112 112) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1145 7),(R u44 Z2261 44),(R Z4642 u124 124)⟩,⟨⟨(R u65 Z430 65),Z6945,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1472 u61 61),(R u115 Z2642 115),Z4923⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7564,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u44 Z1820 44),(R u63 (R u57 Z3019 57) 63),(R (R Z5205 u56 56) u120 120)⟩,⟨Z945,(R u71 Z2018 71),Z3691,(R Z5444 u100 100)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5786 u56 56) u120 120) u124 124),Z247,Z247⟩,(R u96 Z1213 96),(R u62 Z2354 62),(R Z4777 u112 112)⟩,⟨⟨Z485,(R Z7202 u75 75),Z485,Z485⟩,(R u96 Z1580 96),(R u115 Z2664 115),(R Z4994 u100 100)⟩,⟨⟨Z758,Z7788,Z758,Z758⟩,(R u44 Z1836 44),Z3326,(R Z5275 u124 124)⟩,⟨Z999,(R u57 Z2089 57),Z3805,(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5833 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1279 121),(R (R Z2448 u112 112) u127 127),Z4815⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z7270 u75 75),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,(R u65 Z1694 65),(R (R Z2769 u118 118) u125 125),(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨(R u65 Z845 65),(R Z1920 u69 69),Z3430,(R (R Z5324 u56 56) u120 120)⟩,⟨Z1051,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3879,(R (R Z5656 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6837,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1388 u75 75) u92 92),(R u121 (R u115 Z2544 115) 121),(R Z4869 u112 112)⟩,⟨⟨Z644,Z7408,Z644,Z644⟩,Z1744,(R u57 Z2941 57),Z5148⟩,⟨Z894,(R (R Z1974 u110 110) u118 118),Z3581,(R Z5380 u124 124)⟩,⟨Z1100,(R u44 Z2244 44),(R Z4246 u124 124),(R (R Z5687 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1108,(R u44 Z2250 44),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z365 71),Z6867,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1396 28),Z2560,(R Z4885 u112 112)⟩,⟨⟨(R Z651 u69 69),Z7465,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1762 u66 66) u100 100),(R u121 Z2955 121),(R Z5158 u112 112)⟩,⟨Z903,(R u7 Z1986 7),Z3632,(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5754 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),(R Z2318 u61 61),Z4735⟩,⟨⟨Z456,Z7021,Z456,Z456⟩,(R (R Z1496 u94 94) u125 125),(R u115 Z2648 115),Z4938⟩,⟨⟨(R u7 Z713 7),Z7672,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1825,(R u121 (R u115 Z3059 115) 121),(R Z5220 u124 124)⟩,⟨(R u115 Z958 115),Z2024,Z3738,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨Z287,(R Z5796 u112 112),Z287,Z287⟩,(R Z1231 u120 120),(R u62 Z2364 62),Z4790⟩,⟨⟨Z514,(R Z7239 u75 75),Z514,Z514⟩,(R Z1605 u127 127),Z2682,(R Z5014 u112 112)⟩,⟨⟨(R u96 Z787 96),Z7810,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1879,Z3375,(R Z5290 u124 124)⟩,⟨Z1008,(R u121 Z2119 121),Z3837,(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5848 u112 112) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1305,(R u44 Z2459 44),(R Z4841 u100 100)⟩,⟨⟨(R (R (R Z595 u75 75) u92 92) u108 108),(R Z7278 u75 75),(R (R (R Z595 u75 75) u92 92) u108 108),(R (R (R Z595 u75 75) u92 92) u108 108)⟩,(R u65 Z1703 65),(R u62 Z2789 62),(R (R Z5070 u56 56) u120 120)⟩,⟨(R u65 Z854 65),Z1925,Z3472,(R Z5353 u100 100)⟩,⟨Z1060,Z2189,Z3885,(R (R (R Z5669 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1127 u94 94) u118 118),(R u44 Z2254 44),Z4554⟩,⟨⟨(R u71 Z369 71),(R Z6910 u75 75),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1404 28),Z2586,(R (R Z4898 u56 56) u120 120)⟩,⟨⟨Z663,Z7480,Z663,Z663⟩,(R Z1790 u51 51),(R u121 Z2962 121),(R (R Z5176 u112 112) u124 124)⟩,⟨(R Z913 u66 66),(R u7 Z1996 7),Z3647,(R Z5397 u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5766 u124 124),Z162,Z162⟩,(R u71 Z1171 71),Z2336,(R (R Z4765 u56 56) u120 120)⟩,⟨⟨Z470,Z7157,Z470,Z470⟩,(R u62 Z1509 62),(R u115 Z2657 115),(R (R Z4949 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),Z7705,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u44 Z1829 44),(R u62 Z3191 62),(R Z5249 u100 100)⟩,⟨(R u28 Z975 28),(R Z2053 u56 56),Z3775,(R (R Z5470 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5804 u56 56) u120 120),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u121 Z1265 121),Z2401,(R (R Z4796 u56 56) u120 120)⟩,⟨⟨Z547,(R Z7257 u75 75),Z547,Z547⟩,(R u128 (R u96 Z1652 96) 128),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z5026 u56 56) u120 120)⟩,⟨⟨(R u96 Z798 96),Z7824,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1903,Z3385,(R (R Z5300 u56 56) u120 120)⟩,⟨(R Z1017 u92 92),(R u121 Z2126 121),Z3868,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2478 u64 64),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨Z599,(R Z7286 u75 75),Z599,Z599⟩,Z1723,(R u115 Z2863 115),(R (R Z5085 u56 56) u120 120)⟩,⟨Z875,Z1945,Z3531,(R (R Z5361 u100 100) u124 124)⟩,⟨(R Z1072 u69 69),Z2207,(R Z4002 u100 100),(R Z5674 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5729 u56 56) u120 120),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1137 7),(R u44 Z2258 44),(R Z4595 u112 112)⟩,⟨⟨(R u65 Z418 65),Z6931,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 Z1414 28),(R Z2610 u122 122),Z4911⟩,⟨⟨Z683,Z7543,Z683,Z683⟩,(R u115 Z1808 115),(R u62 (R u57 Z2970 57) 62),(R Z5196 u100 100)⟩,⟨Z938,(R u71 Z2012 71),Z3677,(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z5777 u124 124),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1182,(R (R Z2345 u110 110) u125 125),(R Z4772 u100 100)⟩,⟨⟨Z478,(R Z7194 u75 75),Z478,Z478⟩,(R u62 Z1520 62),(R u115 Z2661 115),(R Z4977 u124 124)⟩,⟨⟨(R u71 Z746 71),Z7715,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u44 Z1833 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5265 u56 56) u120 120)⟩,⟨(R u28 Z988 28),(R (R (R Z2082 u100 100) u112 112) u120 120),Z3783,Z5482⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5821 u112 112) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1274 121),(R u63 Z2413 63),Z4809⟩,⟨⟨(R u28 Z554 28),(R Z7266 u75 75),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u1 Z1672 1),(R Z2744 u61 61),(R (R (R Z5039 u56 56) u112 112) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7834,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1911,Z3425,(R (R (R Z5310 u56 56) u120 120) u124 124)⟩,⟨(R Z1022 u92 92),(R u44 Z2151 44),Z3876,(R (R (R Z5584 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6762 u75 75),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u28 Z1347 28),(R u121 Z2538 121),Z4862⟩,⟨⟨Z631,Z7378,Z631,Z631⟩,Z1732,(R u57 Z2936 57),(R (R Z5131 u100 100) u112 112)⟩,⟨Z885,Z1957,Z3566,(R Z5375 u112 112)⟩,⟨Z1076,(R (R Z2240 u75 75) u108 108),(R Z4042 u124 124),(R (R Z5680 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5740 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),(R u44 Z2262 44),(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z431 65),Z6956,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1484,(R u115 Z2643 115),(R Z4925 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7586,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1821,(R u63 (R u57 Z3030 57) 63),(R Z5206 u124 124)⟩,⟨(R u115 Z947 115),(R u71 Z2019 71),Z3692,(R Z5446 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5789 u112 112),Z267,Z267⟩,(R u96 Z1219 96),(R u62 Z2356 62),Z4780⟩,⟨⟨(R Z487 u66 66),(R Z7203 u75 75),(R Z487 u66 66),(R Z487 u66 66)⟩,(R u96 Z1581 96),(R u115 Z2665 115),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R Z779 u32 32),Z7798,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1837,Z3351,(R Z5278 u112 112)⟩,⟨Z1000,(R u57 Z2095 57),Z3806,(R (R (R Z5491 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1280 121),(R (R Z2450 u112 112) u127 127),(R Z4819 u112 112)⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R Z7271 u75 75),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,(R u65 Z1695 65),(R (R Z2770 u118 118) u125 125),Z5057⟩,⟨(R u65 Z847 65),(R Z1921 u69 69),Z3452,(R Z5325 u124 124)⟩,⟨Z1053,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3880,(R (R (R Z5660 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6856,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1389 u92 92),(R u121 (R u115 Z2547 115) 121),(R Z4874 u124 124)⟩,⟨⟨(R Z646 u69 69),Z7437,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1746,(R u57 Z2945 57),Z5149⟩,⟨Z895,(R (R Z1975 u110 110) u118 118),Z3582,Z5382⟩,⟨Z1101,(R u44 Z2245 44),Z4278,(R (R Z5689 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5696 u100 100) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1114,(R u44 Z2251 44),Z4386⟩,⟨⟨(R u71 Z366 71),Z6876,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1397 28),Z2581,(R (R (R Z4886 u56 56) u112 112) u120 120)⟩,⟨⟨Z652,Z7467,Z652,Z652⟩,(R (R Z1764 u66 66) u100 100),(R u121 Z2956 121),(R Z5165 u112 112)⟩,⟨Z905,(R u7 Z1987 7),Z3642,Z5391⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5755,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R Z2319 u61 61),(R Z4749 u124 124)⟩,⟨⟨Z459,Z7028,Z459,Z459⟩,(R (R Z1497 u94 94) u125 125),(R u115 Z2649 115),(R Z4940 u100 100)⟩,⟨⟨(R u7 Z714 7),Z7673,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u44 Z1826 44),(R u121 Z3060 121),(R Z5228 u112 112)⟩,⟨(R u115 Z961 115),Z2030,Z3739,(R (R Z5461 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,(R Z5798 u112 112),Z288,Z288⟩,Z1235,(R u62 Z2365 62),Z4791⟩,⟨⟨Z515,(R Z7240 u75 75),Z515,Z515⟩,(R u96 Z1640 96),Z2686,(R Z5019 u124 124)⟩,⟨⟨(R u96 Z790 96),Z7811,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1899,Z3376,(R Z5292 u112 112)⟩,⟨Z1009,(R u121 Z2121 121),Z3854,(R (R (R Z5506 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1313,(R u44 Z2461 44),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R (R (R Z596 u75 75) u92 92) u108 108),(R Z7282 u75 75),(R (R (R Z596 u75 75) u92 92) u108 108),(R (R (R Z596 u75 75) u92 92) u108 108)⟩,(R u65 Z1704 65),(R u62 Z2790 62),(R Z5071 u124 124)⟩,⟨(R u65 Z856 65),Z1928,Z3489,(R Z5354 u100 100)⟩,⟨Z1064,(R u44 Z2194 44),Z3978,(R (R Z5670 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5715 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1128 u94 94) u118 118),(R u44 Z2255 44),(R Z4562 u112 112)⟩,⟨⟨(R u71 Z370 71),(R Z6911 u75 75),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1408 28),Z2602,(R Z4899 u124 124)⟩,⟨⟨Z675,Z7492,Z675,Z675⟩,(R Z1791 u51 51),(R u121 Z2963 121),(R (R Z5180 u56 56) u120 120)⟩,⟨(R Z914 u66 66),(R u7 Z1997 7),Z3651,(R (R (R Z5400 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z184,(R Z5768 u112 112),Z184,Z184⟩,(R u71 Z1172 71),Z2339,Z4768⟩,⟨⟨Z472,Z7158,Z472,Z472⟩,(R u62 Z1510 62),(R u115 Z2658 115),(R Z4950 u124 124)⟩,⟨⟨(R u71 Z733 71),Z7707,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1830,(R u62 Z3192 62),(R (R Z5251 u100 100) u112 112)⟩,⟨(R u28 Z978 28),(R Z2055 u56 56),Z3776,(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5812 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u121 Z1268 121),Z2402,(R Z4797 u124 124)⟩,⟨⟨(R u28 Z549 28),(R Z7258 u75 75),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2719,(R Z5029 u112 112)⟩,⟨⟨(R u96 Z801 96),Z7825,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1905,Z3386,(R Z5301 u124 124)⟩,⟨(R Z1018 u92 92),(R u121 Z2128 121),Z3873,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z6731 u75 75),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2507,(R Z4852 u112 112)⟩,⟨⟨Z609,Z7300,Z609,Z609⟩,Z1724,(R u115 Z2864 115),Z5098⟩,⟨Z877,Z1949,Z3534,(R (R Z5370 u56 56) u120 120)⟩,⟨(R Z1073 u69 69),(R (R Z2237 u75 75) u108 108),Z4014,(R Z5676 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5730 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1139 7),(R u44 Z2259 44),(R Z4614 u124 124)⟩,⟨⟨(R u65 Z421 65),Z6939,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R u28 Z1419 28) u32 32),(R (R Z2611 u118 118) u122 122),(R Z4914 u112 112)⟩,⟨⟨Z689,Z7552,Z689,Z689⟩,(R Z1813 u100 100),(R u62 (R u57 Z2971 57) 62),Z5197⟩,⟨(R Z941 u51 51),(R u71 Z2013 71),Z3689,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5783 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1209,(R (R Z2346 u110 110) u125 125),Z4773⟩,⟨⟨Z479,(R Z7195 u75 75),Z479,Z479⟩,Z1553,(R u115 Z2662 115),(R Z4991 u100 100)⟩,⟨⟨(R u71 Z751 71),Z7717,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1834,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5270 u112 112)⟩,⟨(R u28 Z990 28),Z2083,Z3795,(R (R Z5485 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5825 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1276 121),Z2438,(R (R Z4810 u56 56) u120 120)⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z7267 u75 75),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,(R u65 Z1689 65),(R (R Z2766 u118 118) u125 125),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u65 Z840 65),Z7836,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1914,Z3427,Z5319⟩,⟨Z1023,Z2154,Z3877,(R Z5654 u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6807,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u28 Z1349 28),(R u121 Z2541 121),(R (R Z4865 u56 56) u120 120)⟩,⟨⟨Z632,Z7382,Z632,Z632⟩,Z1735,(R u57 Z2939 57),(R (R (R Z5135 u56 56) u100 100) u120 120)⟩,⟨Z891,(R (R Z1971 u110 110) u118 118),Z3568,Z5376⟩,⟨Z1082,(R Z2241 u75 75),Z4086,(R (R (R Z5684 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5747 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),Z2295,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R Z436 u75 75),Z6985,(R Z436 u75 75),(R Z436 u75 75)⟩,Z1487,(R u115 Z2644 115),(R Z4930 u112 112)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7624,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1822,(R u63 (R u57 Z3031 57) 63),Z5212⟩,⟨Z948,(R u71 Z2021 71),Z3696,(R (R Z5447 u100 100) u112 112)⟩⟩,⟨⟨⟨Z268,Z5790,Z268,Z268⟩,Z1220,(R u62 Z2358 62),(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R Z488 u66 66),(R Z7206 u75 75),(R Z488 u66 66),(R Z488 u66 66)⟩,(R u96 Z1582 96),Z2666,Z5003⟩,⟨⟨Z780,Z7801,Z780,Z780⟩,(R u44 Z1838 44),Z3355,Z5281⟩,⟨Z1002,(R u121 Z2112 121),Z3823,(R (R Z5492 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1282,(R (R Z2451 u112 112) u127 127),(R Z4838 u100 100)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R Z7272 u75 75),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,(R u65 Z1698 65),(R u62 Z2777 62),Z5059⟩,⟨(R u65 Z849 65),(R Z1922 u69 69),Z3469,(R Z5333 u112 112)⟩,⟨Z1054,(R (R Z2186 u108 108) u122 122),Z3881,(R Z5663 u100 100)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6858,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1390 u75 75) u92 92),(R u121 (R u115 Z2548 115) 121),(R Z4876 u112 112)⟩,⟨⟨(R Z647 u69 69),Z7454,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1755,(R u57 Z2946 57),(R Z5150 u112 112)⟩,⟨Z897,(R (R Z1976 u110 110) u118 118),Z3589,(R Z5383 u112 112)⟩,⟨Z1102,(R u44 Z2247 44),(R (R Z4302 u56 56) u120 120),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1124 u94 94) u118 118),(R u44 Z2252 44),(R Z4474 u100 100)⟩,⟨⟨(R u71 Z367 71),(R Z6902 u75 75),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1398 28),Z2582,(R (R Z4887 u112 112) u124 124)⟩,⟨⟨Z654,Z7469,Z654,Z654⟩,Z1787,(R u121 Z2957 121),(R Z5172 u112 112)⟩,⟨Z908,(R u7 Z1993 7),Z3644,(R (R Z5394 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5759 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),(R Z2320 u61 61),Z4759⟩,⟨⟨Z467,Z7083,Z467,Z467⟩,(R (R Z1498 u94 94) u125 125),(R u115 Z2652 115),Z4942⟩,⟨⟨(R u7 Z716 7),Z7679,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u44 Z1827 44),(R u44 (R u28 Z3081 28) 44),(R Z5233 u124 124)⟩,⟨Z964,Z2041,Z3759,(R Z5466 u112 112)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5799 u56 56) u112 112) u120 120),Z289,Z289⟩,(R u57 Z1239 57),(R u62 Z2367 62),(R Z4792 u112 112)⟩,⟨⟨Z518,(R Z7243 u75 75),Z518,Z518⟩,(R u128 (R u96 Z1641 96) 128),(R (R Z2691 u51 51) u56 56),Z5021⟩,⟨⟨Z795,Z7818,Z795,Z795⟩,Z1900,Z3380,(R (R (R Z5295 u56 56) u112 112) u120 120)⟩,⟨Z1012,(R u121 Z2123 121),Z3861,(R Z5523 u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5857 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1322,Z2463,(R Z4845 u100 100)⟩,⟨⟨(R (R (R Z597 u75 75) u92 92) u108 108),(R Z7284 u75 75),(R (R (R Z597 u75 75) u92 92) u108 108),(R (R (R Z597 u75 75) u92 92) u108 108)⟩,Z1706,(R u62 Z2792 62),Z5074⟩,⟨Z859,Z1931,Z3498,(R (R Z5356 u100 100) u112 112)⟩,⟨Z1067,(R u44 Z2196 44),Z3986,(R Z5672 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5717,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),(R u44 Z2256 44),Z4590⟩,⟨⟨(R u1 Z389 1),(R Z6912 u75 75),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1409 28),(R (R Z2607 u118 118) u122 122),(R (R (R Z4901 u56 56) u120 120) u124 124)⟩,⟨⟨Z679,Z7498,Z679,Z679⟩,(R u115 Z1803 115),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5190 u56 56) u120 120) u124 124)⟩,⟨(R Z915 u66 66),(R u71 Z2007 71),Z3671,(R (R Z5401 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R (R Z5771 u56 56) u112 112) u120 120),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u71 Z1174 71),(R (R Z2342 u110 110) u125 125),Z4769⟩,⟨⟨Z473,Z7165,Z473,Z473⟩,(R u62 Z1518 62),(R u115 Z2659 115),(R Z4972 u112 112)⟩,⟨⟨(R u71 Z740 71),Z7712,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1831,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨(R u28 Z979 28),(R (R (R Z2077 u100 100) u112 112) u120 120),Z3778,Z5475⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z5814 u56 56) u120 120) u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u121 Z1270 121),(R u63 Z2404 63),(R Z4806 u112 112)⟩,⟨⟨(R u28 Z552 28),(R Z7264 u75 75),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1659,Z2735,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R Z806 u112 112),Z7826,(R Z806 u112 112),(R Z806 u112 112)⟩,Z1908,Z3422,(R (R Z5307 u56 56) u120 120)⟩,⟨(R Z1020 u92 92),Z2131,Z3874,(R Z5557 u124 124)⟩⟩,⟨⟨⟨Z334,Z6746,Z334,Z334⟩,Z1341,(R u57 Z2512 57),(R (R Z4856 u56 56) u120 120)⟩,⟨⟨Z628,Z7346,Z628,Z628⟩,Z1726,(R (R Z2875 u120 120) u127 127),(R (R Z5099 u56 56) u120 120)⟩,⟨Z879,Z1950,Z3563,Z5373⟩,⟨(R Z1074 u69 69),(R (R Z2238 u75 75) u108 108),Z4033,(R (R (R Z5677 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1141 7),(R u44 Z2260 44),(R (R Z4638 u56 56) u120 120)⟩,⟨⟨(R u65 Z422 65),Z6943,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1470 u61 61),(R (R Z2612 u118 118) u122 122),Z4921⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7559,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1819,(R u62 (R u57 Z2972 57) 62),(R Z5201 u112 112)⟩,⟨(R Z942 u51 51),(R u71 Z2016 71),Z3690,(R (R (R Z5415 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5784 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u96 Z1210 96),(R u62 Z2351 62),Z4775⟩,⟨⟨Z482,(R Z7197 u75 75),Z482,Z482⟩,(R u63 Z1566 63),(R u115 Z2663 115),(R Z4993 u100 100)⟩,⟨⟨(R Z754 u75 75),Z7724,(R Z754 u75 75),(R Z754 u75 75)⟩,(R u44 Z1835 44),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5273⟩,⟨Z997,(R u57 Z2086 57),Z3801,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5832 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1277 121),Z2440,(R Z4811 u124 124)⟩,⟨⟨(R u28 Z560 28),(R Z7269 u75 75),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u65 Z1692 65),(R (R Z2767 u118 118) u125 125),(R Z5052 u124 124)⟩,⟨⟨(R u65 Z843 65),Z7847,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1919 u69 69),Z3428,Z5321⟩,⟨Z1032,Z2171,Z3878,(R Z5655 u100 100)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6816,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1378,(R u121 Z2542 121),(R Z4866 u124 124)⟩,⟨⟨Z635,Z7395,Z635,Z635⟩,Z1743,(R u57 Z2940 57),(R (R Z5145 u56 56) u120 120)⟩,⟨Z892,(R Z1973 u118 118),Z3570,(R (R Z5379 u56 56) u120 120)⟩,⟨Z1098,(R u44 Z2243 44),(R (R Z4242 u56 56) u120 120),(R (R Z5685 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5748 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),Z2310,(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨Z440,Z7009,Z440,Z440⟩,Z1490,(R u115 Z2645 115),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u7 Z707 7),Z7625,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u44 Z1823 44),(R u57 Z3034 57),Z5216⟩,⟨(R u115 Z950 115),(R u71 Z2022 71),Z3733,(R Z5450 u100 100)⟩⟩,⟨⟨⟨Z269,(R (R Z5793 u56 56) u120 120),Z269,Z269⟩,(R u96 Z1222 96),(R u62 Z2360 62),(R Z4782 u124 124)⟩,⟨⟨(R Z490 u66 66),(R Z7227 u75 75),(R Z490 u66 66),(R Z490 u66 66)⟩,(R u96 Z1584 96),Z2680,(R Z5010 u124 124)⟩,⟨⟨(R Z783 u32 32),Z7802,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1871,Z3372,(R Z5283 u124 124)⟩,⟨Z1003,(R u121 Z2115 121),Z3830,(R (R Z5496 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5841 u112 112) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1288,(R (R Z2452 u112 112) u127 127),(R Z4839 u100 100)⟩,⟨⟨Z583,(R Z7273 u75 75),Z583,Z583⟩,(R u65 Z1700 65),(R u62 Z2780 62),Z5063⟩,⟨(R u65 Z851 65),(R Z1923 u69 69),Z3470,(R (R Z5337 u56 56) u120 120)⟩,⟨Z1056,(R (R Z2187 u110 110) u122 122),Z3882,(R (R Z5665 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6861,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1391 u75 75) u92 92),(R u121 Z2550 121),(R (R Z4880 u56 56) u120 120)⟩,⟨⟨(R Z649 u69 69),Z7461,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1760 u66 66) u100 100),(R u57 Z2947 57),Z5153⟩,⟨Z899,(R u7 Z1981 7),Z3613,Z5384⟩,⟨Z1103,(R u44 Z2248 44),Z4334,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16339 ok16339)
