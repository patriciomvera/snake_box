import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 15369281699) (lf 1116994972370796602) (lf 15369281699) (lf 15369281699)) (node (lf 35737953509409) (lf 1008918480139583564) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181475939) (lf 7010501420816051503126) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 3178841) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 9150539909450900865052) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 1103483074781839396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908965) (lf 8191264180520473935898) (lf 1908965) (lf 1908965))) (node (node (lf 10403111059) (lf 123155503644679) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1116991671687970868) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 7453376393276635529224) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 7453376409769309945894) (lf 2007221) (lf 2007221))) (node (node (lf 88521223397517) (lf 1026932871938015243) (lf 88521223397517) (lf 88521223397517)) (node (lf 35737953558581) (lf 1116994970222854202) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248956297302) (lf 8560117989505461846028) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326217))) (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 963886878691082324) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161600707) (lf 1117021363871088746) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 765694407407386646) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 630578722004631560) (lf 58829979623499) (lf 58829979623499)) (node (lf 129758144512170) (lf 8560172043696106668064) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 10256777044238822162438) (lf 981879285827190828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 8634058110177997701172) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 882782497342128140) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 909820588586516522) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 1035947767908483083) (lf 2080595991) (lf 2080595991)) (node (lf 16711622809) (lf 9150639005135377612858) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867162) (lf 909809593067159572) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277077))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 774704902110019612) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182403) (lf 8412697198885266473044) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 738675008666370074) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 3539307) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 9150503889449974857772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173398212802) (lf 8191029983444245594120) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1648378493627318318) (lf 7453313358275015016484) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 101165808427158) (lf 100064618348598) (lf 101165808427158) (lf 101165808427158)) (node (lf 1499191) (lf 981884780365217846) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 6125012663782550487052) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 7453340390867895566392) (lf 2007261) (lf 2007261))) (node (node (lf 88521223381137) (lf 1117021358502264843) (lf 88521223381137) (lf 88521223381137)) (node (lf 855787295844221098) (lf 1053954470104891456) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909938767) (lf 90165859352596) (lf 52232909938767) (lf 52232909938767)) (lf 3440925))) (node (node (node (lf 1368199) (lf 3440973) (lf 1368199) (lf 1368199)) (node (lf 15637815433) (lf 954848888547180572) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167501956) (lf 9150593986731289870426) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 8560054946807259938842) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 8043600170231632674868) (lf 11879702699) (lf 11879702699)) (node (lf 990904631520952460) (lf 6789149491433807593480) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 6789167522324991524902) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 119855827861568) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 8486466144289054965814) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 6789149493632830849036) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 909831585716060222) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 98966247571508) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148511) (lf 1026940568519524416) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018385) (lf 999910174259494932) (lf 53332690018385) (lf 53332690018385)) (lf 3260711)))) (node (node (node (node (lf 548869) (lf 3375413) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 117657945423936) (lf 11611185285) (lf 11611185285)) (node (lf 4765294659) (lf 963886881912307796) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 6494001593950499291158) (lf 7181459523) (lf 7181459523))) (node (node (lf 42334217674757) (lf 3342681) (lf 42334217674757) (lf 42334217674757)) (node (lf 102816082649251) (lf 9150593952646429409308) (lf 102816082649251) (lf 102816082649251)) (node (lf 128106595147973) (lf 1103492970789290026) (lf 128106595147973) (lf 128106595147973)) (node (lf 2040041) (lf 6272631663363885400096) (lf 2040041) (lf 2040041))) (node (node (lf 14161240211) (lf 837755296490422283) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1026930678283665460) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076940) (lf 909801898902110216) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8121147447) (lf 8560199068592405823526) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638221) (lf 1117004865827602443) (lf 103914654638221) (lf 103914654638221)) (node (lf 1405158271937331252) (lf 1008916280176803898) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1558297154224275530) (lf 909804095912099852) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260685))) (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 1117009266021957716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 792716003158392854) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 918828892453732493) (lf 3457381) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1351104630041640972) (lf 954857684640202796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385855918090) (lf 792708304429285384) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941739) (lf 909815093041643552) (lf 1941739) (lf 1941739))) (node (node (lf 118209782161559) (lf 1116987274648551468) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638579221) (lf 9150611980239078457396) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 76971719688204) (lf 14295916691) (lf 14295916691)) (node (lf 8121147449) (lf 909820590599782442) (lf 8121147449) (lf 8121147449))) (node (node (lf 6375596055) (lf 1026943867054456843) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 119860189937728) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 738675003700232212) (lf 14832853205) (lf 14832853205)) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 9150359765465805717532) (lf 15637815463) (lf 15637815463)) (node (lf 125908377215173) (lf 8634103163766457532500) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 7231871359099246788634) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 8043744281021662281772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 6272586614173472079880) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 7305793448880598712356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 1053942375476887606) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154714497220) (lf 7453178237092054122508) (lf 134154714497220) (lf 134154714497220)) (node (lf 1810621) (lf 909828285167910968) (lf 1810621) (lf 1810621))) (node (node (lf 88521156264080) (lf 963856092365504540) (lf 88521156264080) (lf 88521156264080)) (node (lf 855786745484361882) (lf 1008922871206674496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913148743045081579550) (lf 909820588183601172) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178785))) (node (node (node (lf 1188959098322862084) (lf 3178833) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044931881714614408) (lf 1053928081825726492) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027664488512300269574) (lf 9150612004428334268512) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 197920146923622) (lf 792718202181648410) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 9150404814656219037748) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 7231889363602151653384) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 792724799251415078) (lf 2007251) (lf 2007251))) (node (node (lf 119859250954395) (lf 123151745286155) (lf 119859250954395) (lf 119859250954395)) (node (lf 100617327796375) (lf 8412724203990356328502) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 7231889365801174908940) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 909835983762571334) (lf 3260675) (lf 3260675))) (node (node (lf 15235080355) (lf 963869286505037876) (lf 15235080355) (lf 15235080355)) (node (lf 11732417495893667069982) (lf 1026943867054456896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 122052099637268) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)))) (node (node (node (node (lf 286731) (lf 3506485) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 126454038577216) (lf 15369281669) (lf 15369281669)) (node (lf 5570650179) (lf 1008923977697722454) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 747680006884605974) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199746654370) (lf 9150620974244193681436) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 127556839325892) (lf 134703731048522) (lf 127556839325892) (lf 127556839325892)) (node (lf 61030076801067) (lf 7453232291282698944544) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10182836931262867980292) (lf 1116978477548142603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 9150503893848021368884) (lf 3959873587) (lf 3959873587)) (node (lf 1513262256791076880) (lf 693631310173995020) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2040055) (lf 792726998274670634) (lf 2040055) (lf 2040055))) (node (node (lf 990895282853224602) (lf 1053958868151468043) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416639157) (lf 1117002671233892410) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287405265141786) (lf 909804097925365772) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211535))) (node (node (node (lf 873787397950718084) (lf 3211583) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 1117010365533585494) (lf 15503515811) (lf 15503515811)) (node (lf 55530505150469) (lf 8634085144969901506636) (lf 55530505150469) (lf 55530505150469)) (node (lf 9003074085041039229124) (lf 7453340372176197894166) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 1026915279751872556) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509478091) (lf 5682272789415183171592) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941733) (lf 747687704002871332) (lf 1941733) (lf 1941733))) (node (node (lf 963870386017198214) (lf 98960341893131) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1387137825643986964) (lf 7527109351664846848054) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 6124994649384040972300) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 7453367408067613327408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 35736342749213) (lf 1117015860944044043) (lf 35736342749213) (lf 35736342749213)) (node (lf 105016045559987) (lf 128656283091008) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305037) (lf 882790193923571732) (lf 15101305037) (lf 15101305037)) (lf 3326231))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 9150395794262824747036) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289221) (lf 9150639019429028773972) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 747682207921127450) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 693629114774667272) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1933488) (lf 882795694300626980) (lf 1933488) (lf 1933488))) (node (node (lf 32437673615379) (lf 1026922976333217803) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730989123407855654) (lf 1117002670965456950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587207) (lf 7453205258689818394636) (lf 48934106587207) (lf 48934106587207)) (node (lf 2015422) (lf 1044936275599753272) (lf 2015422) (lf 2015422))) (node (node (lf 123156108083344) (lf 810742501127651372) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685058221) (lf 1117009263874179136) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 96762392346644) (lf 123710025162959) (lf 123710025162959)) (lf 3293473))) (node (node (node (lf 13490004101) (lf 3293521) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 1117002669220626460) (lf 1400875) (lf 1400875)) (node (lf 118210990497987) (lf 9150639028225121796196) (lf 118210990497987) (lf 118210990497987)) (node (lf 16712016103) (lf 7453313352777456877594) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879587985) (lf 126452897726475) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 918833285130879028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 7453277314084833198088) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7453313359374526644262) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 136347495432199) (lf 18143888236565) (lf 18143888236565)) (node (lf 135801968320663) (lf 9150620988537844842550) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 765688908372852748) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3350935)) (node (node (lf 1351717) (lf 1116991673835913268) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1035953265466703936) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 6493947550754970746902) (lf 123710025212065) (lf 123710025212065)) (lf 3326251)))) (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 117661167190102) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624713411) (lf 1117012567778066522) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7231889371298733047830) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 3244383) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064422562) (lf 9150395803058917769260) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 127556839325832) (lf 6272523563778688778248) (lf 127556839325832) (lf 127556839325832)) (node (lf 1630361895557480490) (lf 7305739403486046912544) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1237015) (lf 94562295316491) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 9150539922645040398388) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 765688905285664780) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7453340383171314171946) (lf 2023655) (lf 2023655))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 9150548933142830039098) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 747680004065902612) (lf 122610245066907) (lf 122610245066907)) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1117015863091724384) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953940565911115702276) (lf 9150621000632472748108) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003074085041038983332) (lf 7453205266386399789082) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 385035) (lf 3391851) (lf 385035) (lf 385035)) (node (lf 103915728511117) (lf 918844286689706028) (lf 103915728511117) (lf 103915728511117)) (node (lf 981897982156300482) (lf 6493929528659879837704) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906676909) (lf 765702101975515172) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094462601) (lf 981883680853491723) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098981675520925874) (lf 109963377115190) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972369429) (lf 7453160222693544607756) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437688) (lf 8191264192615101841456) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10625756950164884652048) (lf 1053968763756265483) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911276715) (lf 981896874993221696) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 909815090625380372) (lf 14832738461) (lf 14832738461)) (lf 3277083))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 15637880997) (lf 9150404801462079504412) (lf 15637880997) (lf 15637880997)) (node (lf 7822338331541218279556) (lf 9150593984532266614870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1044962122311188646) (lf 7305676349792728727578) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 819754092523339828) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 6493992579054663139336) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 8191264186018032074788) (lf 974931) (lf 974931))) (node (node (lf 85232590957988797898440714) (lf 116557292929088) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101717107957927) (lf 8634031089679745056822) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 7453223273088327909388) (lf 48934106488855) (lf 48934106488855)) (node (lf 991329) (lf 7453376422963449479230) (lf 991329) (lf 991329))) (node (node (lf 2886000675) (lf 1008900884732313644) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 1035945568885194816) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 909834881834975252) (lf 14967070927) (lf 14967070927)) (lf 3309861))) (node (node (node (lf 13490135177) (lf 3424597) (lf 13490135177) (lf 13490135177)) (node (lf 90067113590792198824411146) (lf 8265096193911231774748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 1103475376589717516) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016103) (lf 882790196742488090) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812111379) (lf 102264782405643) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381414416) (lf 1008905279020466228) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7449731147) (lf 8560117987306438590472) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 8560118003799113007142) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1279039888305635348) (lf 123158724870151) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076626847213796245654) (lf 963872580610555962) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 7453277316283856453644) (lf 66526963769431) (lf 66526963769431)) (lf 3211529)) (node (node (lf 10773348923200854310916) (lf 1116992773347541046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356228129) (lf 1117019159478976576) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101313184) (lf 6125057705276382412822) (lf 15101313184) (lf 15101313184)) (lf 3506477))))) (node (node (node (node (node (lf 90117) (lf 3260721) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 13423018048) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362543153) (lf 1035940077903855692) (lf 4362543153) (lf 4362543153)) (node (lf 7181492323) (lf 7231862349700968775702) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 3211609) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 8265105201110486532124) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486466154191170060422) (lf 1103489671851704356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 8560199061995336056858) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013723795) (lf 123155503644683) (lf 12013723795) (lf 12013723795)) (node (lf 1450157) (lf 918844287226576948) (lf 1450157) (lf 1450157)) (node (lf 14966972619) (lf 909801896888844296) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 909818389563260966) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638235) (lf 1053954470104891403) (lf 103914654638235) (lf 103914654638235)) (node (lf 66524279136309) (lf 954873084648259642) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956297300) (lf 7453340366678639755276) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3178765))) (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1008922874964869204) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 7896161338824648720460) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 7231916392896497319958) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774704907479523460) (lf 3375461) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055082509) (lf 837764092986343468) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979639883) (lf 675614712372822024) (lf 58829979639883) (lf 58829979639883)) (node (lf 129758144315562) (lf 7453376406470775062560) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 10256777044239291965446) (lf 1008900880973791243) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 9150566944242804670516) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 891789696731086860) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 909820589123387434) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112411) (lf 1053962168632688730) (lf 4228112411) (lf 4228112411)) (node (lf 1116994424628740248) (lf 112163608428608) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 999920078253801626) (lf 82468740972564) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293461))) (node (node (node (lf 2483200005) (lf 3195205) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 900814493943431196) (lf 15637733541) (lf 15637733541)) (node (lf 117111747322053) (lf 9150566961834990714964) (lf 117111747322053) (lf 117111747322053)) (node (lf 65427989127207) (lf 6272640667264605274138) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 81605370723245044590002182) (lf 3162479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 7896161321232462676012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 675614718278418440) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 828752497295687716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101165338640520) (lf 100059853537291) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772796967) (lf 1008906378532094006) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531272257522401300) (lf 6272586616372495335436) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007229) (lf 7453376419664914595896) (lf 2007229) (lf 2007229))) (node (node (lf 123705863938201) (lf 774704908015599644) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844221082) (lf 1117004865827602496) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 828753594659684372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490077))) (node (node (node (lf 1630343) (lf 3457357) (lf 1630343) (lf 1630343)) (node (lf 15637880969) (lf 963856087936139292) (lf 15637880969) (lf 15637880969)) (node (lf 1630279) (lf 9150612001129799385178) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 765696606430642202) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 8264961099116549947444) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 7453232278088559411208) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1666396739890462770) (lf 7453250308979743342630) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073868947) (lf 119852807749643) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802102669479) (lf 9150548930943806783542) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 7453232280287582666764) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 8560199085085080240196) (lf 3195139) (lf 3195139))) (node (node (lf 15235063971) (lf 109963243618356) (lf 15235063971) (lf 15235063971)) (node (lf 96111964126363120197550110) (lf 1035947767908483136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338137) (lf 111058056986644) (lf 6510338137) (lf 6510338137)) (lf 3309863)))) (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 15369347237) (lf 119856968712256) (lf 15369347237) (lf 15369347237)) (node (lf 5033730115) (lf 981901280421822548) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 6789149499130388987926) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361715875) (lf 8634103132980131954716) (lf 129204361715875) (lf 129204361715875)) (node (lf 110514274869385) (lf 1103492971191943216) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908937) (lf 7453223284083444187168) (lf 1908937) (lf 1908937))) (node (node (lf 945853788618670227) (lf 85766202163211) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3691421747) (lf 1117002670831239220) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 1044909887320621064) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 909818391576526886) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682637) (lf 981901273039798283) (lf 121506840682637) (lf 121506840682637)) (node (lf 1405189058262908980) (lf 1026930678686318650) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1558297154224275482) (lf 909804096448970764) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293453))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 1008923974476496982) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412128323) (lf 8265105227498765598796) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727093284) (lf 8560081966206000955414) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 918828892453707908) (lf 3506533) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351106279510409228) (lf 963864884029161516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385788735498) (lf 909801896485748744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 6789149506826970382372) (lf 15906726117) (lf 15906726117))) (node (node (lf 118209782145171) (lf 1116987273641295883) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 8634112153373526245428) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 999876089398591500) (lf 14698602707) (lf 14698602707)) (node (lf 8121032793) (lf 1044928579018358826) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375858207) (lf 1035951066443415563) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629418) (lf 123158724870208) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 747682203089190932) (lf 14832853197) (lf 14832853197)) (lf 3227927))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 810733699129049116) (lf 12416508041) (lf 12416508041)) (node (lf 117111478853765) (lf 9150611997831264501844) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 7453232287984164061210) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 3309935) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 9150548925446248644652) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 6493947543058389352456) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709681) (lf 7453367401470543560740) (lf 15906709681) (lf 15906709681))) (node (node (lf 17044376608787) (lf 1116992772206690358) (lf 17044376608787) (lf 17044376608787)) (node (lf 30239992635415) (lf 1116992771199598646) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 693631313797922828) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134156258083004) (lf 909828285704781880) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1008894837687255184) (lf 1008892088639291420) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12685107381) (lf 1026937269984591936) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195735) (lf 93463857414164) (lf 123710025195735) (lf 123710025195735)) (lf 3211553))) (node (node (node (lf 1188959098322862084) (lf 3211601) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044936279761125512) (lf 1116978477548437532) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736546106338197510) (lf 9150621011627589025888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 197920146923620) (lf 792718202718519322) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 837768491032854580) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 7453250292487068925960) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7010591501604692099110) (lf 2007219) (lf 2007219))) (node (node (lf 981886983818403986) (lf 125351036977163) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642742935) (lf 8634085132875273601078) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 7305676342096147333132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 1044946171204403274) (lf 3293443) (lf 3293443))) (node (node (lf 12013887651) (lf 1008905282778824756) (lf 12013887651) (lf 12013887651)) (node (lf 11732412989545260630046) (lf 1035951066443415616) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338081) (lf 127550328864788) (lf 6510338081) (lf 6510338081)) (lf 3244331)))) (node (node (node (node (lf 548875) (lf 3522869) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 128653061865536) (lf 99517413499013) (lf 99517413499013)) (node (lf 6644392003) (lf 1026938376207237206) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 747680007421476886) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000834017453136398098442) (lf 3490139) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053937981860438178) (lf 9150638988642703196188) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 110514207752328) (lf 630578715964833800) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076604459) (lf 747685504442744864) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182981046450943836164) (lf 810742494416699403) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 7896161325630509187124) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791060496) (lf 720652908340871180) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16712130791) (lf 7453313361573549899818) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414157133615939724) (lf 1117009263874179083) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 101717107974297) (lf 9150503897146556252218) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610379350219) (lf 1044912086343942156) (lf 122610379350219) (lf 122610379350219)) (lf 3244303))) (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1117012564556841050) (lf 12282355879) (lf 12282355879)) (node (lf 11953868503918561476612) (lf 9150593979034708475980) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041039229092) (lf 909809593470238742) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 130304007577771) (lf 1035922479140831276) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410282221763) (lf 6051207670890045292552) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 6789167521225479897124) (lf 1941709) (lf 1941709))) (node (node (lf 963870385950048390) (lf 109963242799115) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1387139475112755220) (lf 8486340043499488362550) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569875) (lf 6272568601973985820684) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 7453376415266868084784) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 53328528793629) (lf 1035953265466703883) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559979) (lf 136352864600128) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 909811792090447892) (lf 15101304989) (lf 15101304989)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 819740898383806492) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311429) (lf 9150566962934502342742) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 6494019610548032061466) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 3391859) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 9150611975841031946284) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 693629115311538184) (lf 121509793849541) (lf 121509793849541)) (node (lf 1900720) (lf 7453376408669798318116) (lf 1900720) (lf 1900720))) (node (node (lf 50031738740763) (lf 1116994970222805003) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855638) (lf 8633995060882726027318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721031) (lf 6272631652368769122316) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510599358) (lf 101162452451384) (lf 16510599358) (lf 16510599358))) (node (node (lf 1335331) (lf 94568201060396) (lf 1335331) (lf 1335331)) (node (lf 12685058205) (lf 981902372551442496) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 96764405612564) (lf 15101321431) (lf 15101321431)) (lf 3326241))) (node (node (node (lf 10268844169) (lf 3342673) (lf 10268844169) (lf 10268844169)) (node (lf 32438747504683) (lf 8633995046589074866204) (lf 32438747504683) (lf 32438747504683)) (node (lf 127007083520195) (lf 9150639029324633423974) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257865) (lf 7453340374375221149722) (lf 15638257865) (lf 15638257865))) (node (node (lf 792721505079361672) (lf 85772107743243) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369121227842879504) (lf 954862082686713908) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449747535) (lf 792708306576998408) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 828753596270444582) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 136348502523968) (lf 18143888236557) (lf 18143888236557)) (node (lf 7010591510958326464662) (lf 9150639002936354357302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 8191120057635816423436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3547567)) (node (node (lf 55528894275619) (lf 100065759199286) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819292335) (lf 1053967664244621376) (lf 12819292335) (lf 12819292335)) (node (lf 15101313244) (lf 7453178242589612261398) (lf 15101313244) (lf 15101313244)) (lf 3375405)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 123158725328992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 1117015866312949856) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7453250300183650320406) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 3277151) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 819749694476828716) (lf 1417261) (lf 1417261)) (node (lf 127556839309448) (lf 6493884492663606050824) (lf 127556839309448) (lf 127556839309448)) (node (lf 130307900334283) (lf 7453313356075991760928) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 30238650327059) (lf 109962705862667) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550856883) (lf 8043744285419708792884) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 792710503452540940) (lf 5704933443) (lf 5704933443)) (node (lf 2023639) (lf 7453367404769078444074) (lf 2023639) (lf 2023639))) (node (node (lf 2214846487) (lf 1117010363385823243) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 9150593969139103825978) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 765694402843820052) (lf 122610245001371) (lf 122610245001371)) (lf 3178773))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1117018062114979940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853827) (lf 9150639015030982262860) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 6272631660065350516762) (lf 1892455) (lf 1892455))) (node (node (lf 647179) (lf 3441003) (lf 647179) (lf 647179)) (node (lf 130304007577741) (lf 954873083708735532) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053955576194228418) (lf 7231799291609604079624) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906480301) (lf 8191120070829955956772) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715631349897) (lf 1026919677798285323) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296319140) (lf 918834384642506806) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972254741) (lf 675616915288408076) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933496) (lf 8560199074089963962416) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 87046201075363972919820304) (lf 1117019160485757030) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911276699) (lf 1008918473160097856) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 87966836064276) (lf 1826911) (lf 1826911)) (lf 3293467))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 15637717129) (lf 837755296893321244) (lf 15637717129) (lf 15637717129)) (node (lf 8412634141899923931268) (lf 9150611998930776129622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 7453250302382673575962) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731785) (lf 3539315) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 7527091336166825705524) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 7453223270889304653832) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 8560199067492894195748) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 116553870213131) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 9150539923744552026166) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 738667310608580620) (lf 52232641372183) (lf 52232641372183)) (node (lf 991297) (lf 909831583702794302) (lf 991297) (lf 991297))) (node (node (lf 6644097059) (lf 1053936881006100524) (lf 6644097059) (lf 6644097059)) (node (lf 35738356244535) (lf 1053959967663112256) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967038159) (lf 1044942872669356052) (lf 14967038159) (lf 14967038159)) (lf 3162407))) (node (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486173379) (lf 134703730999316) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 7453376403172240179226) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812127763) (lf 10201071623) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1026919677798383668) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 828737105609293832) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 828753598283710502) (lf 2040053) (lf 2040053))) (node (node (lf 1279039888305635340) (lf 123158724870155) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653869361651826838) (lf 981886979388473402) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 792710505600253964) (lf 66526963769429) (lf 66526963769429)) (lf 3227913)) (node (node (lf 10773348927598900822020) (lf 102264782454842) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356162593) (lf 1117021358502264896) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101296800) (lf 6272631657866327261206) (lf 15101296800) (lf 15101296800)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 112160387203136) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362477601) (lf 1053954476413370444) (lf 4362477601) (lf 4362477601)) (node (lf 6913024067) (lf 7453223278585886048278) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 3227993) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 9150548916650155622428) (lf 129204227498147) (lf 129204227498147)) (node (lf 8486466157489772093574) (lf 1103483074916057126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241481) (lf 909811794506760218) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161207443) (lf 125354526933003) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 954873084245606452) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 909801897425715208) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 909818390100131878) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186381) (lf 1117004865827602439) (lf 103914386186381) (lf 103914386186381)) (node (lf 66524816023607) (lf 963880283903017018) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 7453376395475658784780) (lf 1794139) (lf 1794139)) (lf 3195149))) (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1026937273474383956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 7305703369191469744150) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 918820095555379332) (lf 3391845) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351106279510458404) (lf 109962706026540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99739700883462732043010058) (lf 693629111150739464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062978719843958954) (lf 909815091028377632) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 84023517546408279781031942) (lf 1035922479140667403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 9150593965840568942644) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698586323) (lf 909804095509004300) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 8191264189316566958122) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 1053962166686400523) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 116561655005248) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 1044917583901540372) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326229))) (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 7822194192156302082076) (lf 12416589991) (lf 12416589991)) (node (lf 125907840344261) (lf 8412724220483030745172) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 6494001596149522546714) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 3211631) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 8634031084182186917932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 6051225685288554807304) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493627121710) (lf 8560118002699601379364) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 828750302635278472) (lf 981884780365135883) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 34638441930791) (lf 1026920777310011446) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 6493947545257412608012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941725) (lf 891813887195267128) (lf 1941725) (lf 1941725))) (node (node (lf 123705863938193) (lf 85772108038172) (lf 123705863938193) (lf 123705863938193)) (node (lf 855787295844155546) (lf 963886874261880896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 909818389160312852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 1008892084880932892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47834057990211) (lf 9150621008329054142554) (lf 47834057990211) (lf 47834057990211)) (node (lf 197919140266084) (lf 7231916395095520575514) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5436219409) (lf 3506553) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 8412535051706494795828) (lf 12819243183) (lf 12819243183)) (node (lf 1062970472097464460) (lf 747672310303211528) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023669) (lf 6789194543922755797030) (lf 2023669) (lf 2023669))) (node (node (lf 102265051635858) (lf 123151745286151) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015642841255) (lf 8634058111277509328950) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 6494019602851450667020) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 1044942873072304196) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 918833290231250996) (lf 11476983971) (lf 11476983971)) (node (lf 11732417495893935570974) (lf 1053962166686400576) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332690018337) (lf 5906235412) (lf 53332690018337) (lf 53332690018337)) (lf 3326247)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 12148056197) (lf 123155503644736) (lf 12148056197) (lf 12148056197)) (node (lf 5570601027) (lf 1008922878186094676) (lf 5570601027) (lf 5570601027)) (node (lf 15772459235) (lf 7231871356900223533078) (lf 15772459235) (lf 15772459235))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 9150611967044938924060) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147913) (lf 1103492971728814136) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 738678305724858400) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801122323) (lf 981870486713761803) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 8043699249423435006004) (lf 3959857203) (lf 3959857203)) (node (lf 1513254010252525584) (lf 74774173319176) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 7986798647) (lf 6789194546121779052586) (lf 7986798647) (lf 7986798647))) (node (node (lf 846764701413228684) (lf 1008922871206674443) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1405189058732695606) (lf 1035937877941076026) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1558297154224209946) (lf 8191264172823892541452) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326221))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1026938372986011734) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021443) (lf 9150548943038434689100) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 792716005171658774) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 3539301) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 981879282807078956) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 74772159561736) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 7010510435711887654948) (lf 15906726093) (lf 15906726093))) (node (node (lf 819738705199775878) (lf 819754091852234763) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387139475112869924) (lf 9150620987438333214772) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134467) (lf 1044912086343385100) (lf 14430134467) (lf 14430134467)) (node (lf 8121032761) (lf 7453313364872084783152) (lf 8121032761) (lf 8121032761))) (node (node (lf 86441664369572614550798358) (lf 1053965465221333003) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1414164371814629402) (lf 125357748158528) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 765696601867108372) (lf 14832853149) (lf 14832853149)) (lf 3277079))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 15637880999) (lf 7822230220953321111580) (lf 15637880999) (lf 15637880999)) (node (lf 125907571875973) (lf 8634112170965712289876) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805324288199) (lf 747682205907861530) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 3342703) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 8634058105779951190060) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 7231817306008113594376) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1933544) (lf 882795692287361060) (lf 1933544) (lf 1933544))) (node (node (lf 32437673631771) (lf 102258876825611) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 918844287360794678) (lf 34638307581975) (lf 34638307581975)) (node (lf 134155184283844) (lf 693631315811188748) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577716415) (lf 8191264197013148352568) (lf 16577716415) (lf 16577716415))) (node (node (lf 123156108116120) (lf 1026906487148806172) (lf 123156108116120) (lf 123156108116120)) (node (lf 12685107373) (lf 1035944469373550656) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 93465870680084) (lf 123710025195727) (lf 123710025195727)) (lf 3244321))) (node (node (node (lf 145136138895364) (lf 3244369) (lf 145136138895364) (lf 145136138895364)) (node (lf 1044936280432230536) (lf 954873082634993692) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504854511622) (lf 9150639026026098540640) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15638257893) (lf 792718204194914330) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 855780697969082534) (lf 9150422829054728552500) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5436465227) (lf 765686708812726280) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7231952430489609371686) (lf 2023651) (lf 2023651))) (node (node (lf 119859250946194) (lf 126450682822667) (lf 119859250946194) (lf 119859250946194)) (node (lf 135802505322663) (lf 9150593966940080570422) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 7453250294686092181516) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3318163) (lf 1044946171607187530) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 1026919681288339508) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309487) (lf 1053965465221333056) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510288977) (lf 6125012669280108625942) (lf 6510288977) (lf 6510288977)) (lf 3260715)))) (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 136349643374656) (lf 125906229502117) (lf 125906229502117)) (node (lf 97322144410151951708749891) (lf 1117010368754810966) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 747680008897871894) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017453136196747268) (lf 3539291) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1053944579064430763) (lf 810742495222071340) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1044945627757707400) (lf 5534653800828964536328) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1630363545429098570) (lf 7453250305681208459296) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10182981059645083369476) (lf 837764092583575563) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550840499) (lf 8043735278220454035508) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 738667307118788620) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 828755795830571050) (lf 16712130775) (lf 16712130775))) (node (node (lf 990895282651873420) (lf 1035945568885194763) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416639129) (lf 8412670162993851039802) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350171) (lf 693636807732150292) (lf 122610379350171) (lf 122610379350171)) (lf 3260687))) (node (node (node (lf 872488965) (lf 3277119) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 1026943870544150624) (lf 15503581351) (lf 15503581351)) (node (lf 11953940561512599404548) (lf 9150611993433217990732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003056068993060733092) (lf 909809594007109654) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647185) (lf 3342697) (lf 647185) (lf 647185)) (node (lf 103915460059301) (lf 1053936877918748716) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206375243971) (lf 6124994647185017716744) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941677) (lf 7231889378995314442276) (lf 1941677) (lf 1941677))) (node (node (lf 88520954929289) (lf 918833285130780683) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740197) (lf 8633913996089433210934) (lf 101716973740197) (lf 101716973740197)) (node (lf 8043744303020015894674) (lf 6493929530858903093260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437736) (lf 909823887121399856) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 53330676293661) (lf 1053967664244621323) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559963) (lf 954875276826345536) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 84667764260884) (lf 14832804045) (lf 14832804045)) (lf 3195163))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 7822239228152575868956) (lf 15637815461) (lf 15637815461)) (node (lf 125908377182341) (lf 8412724221582542372950) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108013067185963206) (lf 6789167515727921758234) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 9150620983040286703660) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 693629116787933192) (lf 130305886871749) (lf 130305886871749)) (node (lf 15839592624) (lf 909817290051633188) (lf 15839592624) (lf 15839592624))) (node (node (lf 85231410240267290920763402) (lf 13422297095) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104703966975552176150) (lf 9150503894947532996662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232775720983) (lf 6789140486433576091660) (lf 52232775720983) (lf 52232775720983)) (node (lf 1818814) (lf 1044936276002537528) (lf 1818814) (lf 1818814))) (node (node (lf 2617548835) (lf 954857689203769388) (lf 2617548835) (lf 2617548835)) (node (lf 12684992669) (lf 1008923970718318656) (lf 12684992669) (lf 12684992669)) (node (lf 15101321423) (lf 909828284765110292) (lf 15101321423) (lf 15101321423)) (lf 3195173))) (node (node (node (lf 110511187435657) (lf 3375445) (lf 110511187435657) (lf 110511187435657)) (node (lf 58826892337187) (lf 9150503880653881835548) (lf 58826892337187) (lf 58826892337187)) (node (lf 118211393167559) (lf 1103492968507588616) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908967) (lf 7453367395972985421850) (lf 1908967) (lf 1908967))) (node (node (lf 1204243) (lf 94568200896523) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 963869282075672628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 792708308590264328) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 828753596807315494) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 136347495432203) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925158) (lf 109963645550650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 8560054939110678544396) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 55528894341157) (lf 109963377836086) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015844192430) (lf 1117018059967332416) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709958095008) (lf 693636811356061718) (lf 123709958095008) (lf 123709958095008)) (lf 3440941)))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 136352864862328) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 1117018065336205412) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 765694405394120726) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 7896026213243641315372) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 7453115184498247565320) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 8560118000500578123808) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256632915856606773254) (lf 918828887084204043) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 8265105214304626065460) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 828739301008375820) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 8560172049193664806954) (lf 2023607) (lf 2023607))) (node (node (lf 4228128799) (lf 1008926169741606923) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 9150611983537613340730) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 792716001010696212) (lf 120410684874907) (lf 120410684874907)) (lf 3195157))) (node (node (node (lf 1409392645) (lf 3424579) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 1117019161626607718) (lf 11879637157) (lf 11879637157)) (node (lf 125907571876035) (lf 8412679184486756958292) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273482279) (lf 6493992588950267789338) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 1008916279237279788) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398221003) (lf 7453160220494521352200) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61030076833871) (lf 7453277329477995986980) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 828750302635278472) (lf 1053941275965161483) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675319574692) (lf 954863182198341686) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1531272257522516036) (lf 675616917301673996) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905574121656) (lf 909823889134665776) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10625756967207516225552) (lf 1117019159478976523) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911211163) (lf 1026932871938015296) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 882795691481792532) (lf 53332690034775) (lf 53332690034775)) (lf 3326235))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 109961632284700) (lf 12416589961) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 9150621006130030886998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108013067185733798) (lf 765696604417376282) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 7822239241346715402292) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 738665111048454152) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 909817292064899108) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 117656804573248) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091751) (lf 8043744286519220420662) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 8560027917512914272268) (lf 122609976631495) (lf 122609976631495)) (node (lf 794689) (lf 8191264200311683235902) (lf 794689) (lf 794689))) (node (node (lf 11208532131) (lf 1116987275789402156) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211759) (lf 1117010363385823296) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708973774) (lf 111056043720724) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211559))) (node (node (node (lf 106507) (lf 3490133) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 8486457122796149047324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 127008023109831) (lf 1103492969447112726) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 909811792493494298) (lf 16712016101) (lf 16712016101))) (node (node (lf 5570224147) (lf 10201071627) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 1035926877187342388) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 7453340364479616499720) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7453340380972290916390) (lf 2007269) (lf 2007269))) (node (node (lf 1279038238836817932) (lf 125357748158475) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653868811560468630) (lf 1008908577555349562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054346977364) (lf 792710507613519884) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3260681)) (node (node (lf 11611185315) (lf 963872585039921210) (lf 11611185315) (lf 11611185315)) (node (lf 4362592305) (lf 954875284611039308) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 6493992586751244533782) (lf 1859683) (lf 1859683)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 116558433779776) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 1117004871196672076) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 738672808166719510) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217707533) (lf 3277145) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 9150566931048665137180) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486466157489704943750) (lf 1103492970520854566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016073) (lf 84669777969178) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013756563) (lf 136349643374599) (lf 12013756563) (lf 12013756563)) (node (lf 1450129) (lf 1008916279774150708) (lf 1450129) (lf 1450129)) (node (lf 53331750412365) (lf 8191264170624869285896) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147479) (lf 8191264187117543702566) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 1117004866834595916) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524816023605) (lf 981894682412531770) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909840411) (lf 891789699415851020) (lf 52232909840411) (lf 52232909840411)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1053958871238656084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 8634031101774372962380) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 7453277321781414592534) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 918828891648401540) (lf 3424613) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351106279510458380) (lf 918828887084367916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291179273090748661770) (lf 765686706262409224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207784521898) (lf 8191264183819008819232) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 100615582834835) (lf 1053936877918584843) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 8634103146174271488052) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 76971182817292) (lf 14295916739) (lf 14295916739)) (node (lf 8121147481) (lf 8560199070791429079082) (lf 8121147481) (lf 8121147481))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 117661166649408) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 82470754238484) (lf 15101305051) (lf 15101305051)) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 8633850931400998748188) (lf 11879637129) (lf 11879637129)) (node (lf 112713432342661) (lf 9150593983432754987092) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808365607) (lf 6789149501329412243482) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433745) (lf 3244399) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 9150539918246993887276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 6125012661583527231496) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648378493358686254) (lf 7453340379872779288612) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 101165808427144) (lf 1008906378532012043) (lf 101165808427144) (lf 101165808427144)) (node (lf 34638441930775) (lf 1035927976698970166) (lf 34638441930775) (lf 34638441930775)) (node (lf 134155184283858) (lf 7305604284502109274124) (lf 134155184283858) (lf 134155184283858)) (node (lf 1941693) (lf 891813888671662136) (lf 1941693) (lf 1941693))) (node (node (lf 123705863905425) (lf 954848893110747164) (lf 123705863905425) (lf 123705863905425)) (node (lf 846779546229620890) (lf 981901273039798336) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393488019486) (lf 792726996127137812) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490079))) (node (node (node (lf 1188959098322862084) (lf 3539277) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044936280432230564) (lf 1026906483658850332) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 56630151012419) (lf 9150639022727563657306) (lf 56630151012419) (lf 56630151012419)) (node (lf 1621361843598311524) (lf 7453277323980437848090) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9731940489) (lf 3539321) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8486322028001467220020) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 6494019600652427411464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 7453277330577507614758) (lf 2007267) (lf 2007267))) (node (node (lf 119857237680274) (lf 123154362794048) (lf 119857237680274) (lf 119857237680274)) (node (lf 105015642841239) (lf 9150566945342316298294) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 6789167508031340363788) (lf 135804653068439) (lf 135804653068439)) (node (lf 3252619) (lf 8560199086184591867974) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 954862087250280500) (lf 12013854883) (lf 12013854883)) (node (lf 11732417495893935505438) (lf 1117012562409111616) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510338129) (lf 7382630420) (lf 6510338129) (lf 6510338129)) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 125354526933056) (lf 15369412773) (lf 15369412773)) (node (lf 5033746499) (lf 1117009269243183188) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 7453232285785140805654) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 8634112140179386712092) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595131529) (lf 1103492972131467326) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 6789149504627947126816) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 1008892084880637963) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 8633995059783214399540) (lf 3557187619) (lf 3557187619)) (node (lf 12396644407632502292496) (lf 675616911396077580) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 7453277332776530870314) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084556) (lf 1035944469373550603) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1405189058732695604) (lf 1053952276450590778) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1558295504352788506) (lf 8560199054298754662412) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162383))) (node (node (node (lf 1597603) (lf 3162431) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 1035945572240769110) (lf 12282290339) (lf 12282290339)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 7453313350578433622038) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 139271) (lf 3178857) (lf 139271) (lf 139271)) (node (lf 103915728511147) (lf 1008900880973955116) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410416455883) (lf 74774172827656) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 7453232293481722200100) (lf 15906726061) (lf 15906726061))) (node (node (lf 963853893275631750) (lf 98965106720820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1387139475112869908) (lf 9150639001836842729524) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 76973196083212) (lf 14430134419) (lf 14430134419)) (node (lf 8120901689) (lf 7453340386469849055280) (lf 8120901689) (lf 8120901689))) (node (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 1414162721943142426) (lf 126457259802688) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 792718200033984532) (lf 15101305045) (lf 15101305045)) (lf 3293463))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 8633886960198017777692) (lf 15637733513) (lf 15637733513)) (node (lf 125908377247941) (lf 9150621005030519259220) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 747682206444732442) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113261375783046) (lf 3482023) (lf 113261375783046) (lf 113261375783046)) (node (lf 3288719399) (lf 9150566939844758159404) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104460) (lf 7453178234893030866952) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15839592624) (lf 8191237164420267802660) (lf 15839592624) (lf 15839592624))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 50031738724379) (lf 50031738724379)) (node (lf 65424633159703) (lf 954873084379824182) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 6272613637970259607564) (lf 1761367) (lf 1761367)) (node (lf 2015454) (lf 8560199078488010473528) (lf 2015454) (lf 2015454))) (node (node (lf 123156108116112) (lf 1116978479696379932) (lf 123156108116112) (lf 123156108116112)) (node (lf 12685107357) (lf 1053958868151468096) (lf 12685107357) (lf 12685107357)) (node (lf 15101321435) (lf 909823886718533652) (lf 15101321435) (lf 15101321435)) (lf 3277089))) (node (node (node (lf 145136608681990) (lf 3260753) (lf 145136608681990) (lf 145136608681990)) (node (lf 1044936280432214152) (lf 1008916278163537948) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257893) (lf 7231952423892539605018) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456905) (lf 3383707) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 109963242897460) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 7231916385199915925512) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7305739406784581795878) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 128651921014848) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 9150611981338590085174) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 765688907835981836) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326211)) (node (node (lf 8338730055520019054755) (lf 1053941279052611636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 1117015860944044096) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 6272586621870053474326) (lf 53332287299617) (lf 53332287299617)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 116561655562324) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277955) (lf 1008926176720978010) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 6494019608349008805910) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321394720901) (lf 3162463) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944578930204834) (lf 8633886968994110799916) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1044945627757707400) (lf 5682227753418909384712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1630363545429098538) (lf 7453277327278972731424) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980840616371454885892) (lf 94567060209708) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148170915) (lf 8265096207105371308084) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 747674506507747340) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 8560118005998136262698) (lf 16712130743) (lf 16712130743))) (node (node (lf 990895282853224588) (lf 1053959967663112203) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622839) (lf 9150539925943575281722) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 738672804676943892) (lf 122610245066955) (lf 122610245066955)) (lf 3293455))) (node (node (node (lf 1409359877) (lf 3309887) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 1035951069798908000) (lf 15503646887) (lf 15503646887)) (node (lf 11953940565910645915652) (lf 8634112166567665778764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 6272613645666841002010) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 253963) (lf 3359083) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 1116987273641459756) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 6272568599774962565128) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 7453250307880231714852) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715631349911) (lf 954862082686615563) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424759972) (lf 9150422830154240180278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7305586270103599759372) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 909823887658270768) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625612834976808796176) (lf 1117018059967332363) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103916399583387) (lf 963882476215304256) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 84669777526804) (lf 14832803997) (lf 14832803997)) (lf 3244315))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 8633895967397272535068) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172896167502018) (lf 8486511197877514797142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108013067185963174) (lf 7231889373497756303386) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 9150638997438796218412) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 7453205256490795139080) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 909817290588504100) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 13422878784) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 7896161326730020814902) (lf 105015777091763) (lf 105015777091763)) (node (lf 65426915254343) (lf 7231862344203410636812) (lf 65426915254343) (lf 65426915254343)) (node (lf 16510599358) (lf 7453367415764194721854) (lf 16510599358) (lf 16510599358))) (node (node (lf 2885984291) (lf 963864888458526764) (lf 2885984291) (lf 2885984291)) (node (lf 851282596235411612) (lf 1026938369496236096) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14967070935) (lf 909831583300042772) (lf 14967070935) (lf 14967070935)) (lf 3227941))) (node (node (node (lf 13490069641) (lf 3391829) (lf 13490069641) (lf 13490069641)) (node (lf 58827831877675) (lf 7896161312436369653788) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486189767) (lf 134699569807372) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 8560172040397571784730) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 100065759117323) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 981883680853590068) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6375989323) (lf 7453313342881852227592) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 8191183122324250886182) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 112163608428551) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 954865381221597242) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 765688909849247756) (lf 66526426882133) (lf 66526426882133)) (lf 3178761)) (node (node (lf 10773132750418740527108) (lf 1053942378564239414) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356228145) (lf 1053968763756265536) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958095008) (lf 693636813369327638) (lf 123709958095008) (lf 123709958095008)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 1117004867975446604) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 1117019164847833190) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 765694405930991638) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 8264961094718503436332) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 630578719991365640) (lf 50033081294923) (lf 50033081294923)) (node (lf 129758144512202) (lf 7453340377673756033056) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 10256777031044682629126) (lf 954857684640038923) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 9150548929844295155764) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 855760899175251980) (lf 6107586627) (lf 6107586627)) (node (lf 16577781975) (lf 7453376411968333201450) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612447) (lf 1026940568519524363) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 9150620990736868098106) (lf 136901614280857) (lf 136901614280857)) (node (lf 999920078253867210) (lf 882787994900283412) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227925))) (node (node (node (lf 2483134469) (lf 3457347) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 1117021360649863274) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311491) (lf 9150548947436481200212) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 7453223280784909303834) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 3506539) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 1117002670294368300) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173263995074) (lf 675614716265152520) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1648378493627318350) (lf 7010591500505180471332) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 87971199107208) (lf 1116991671687872523) (lf 87971199107208) (lf 87971199107208)) (node (lf 1098981675520925860) (lf 963870381587300406) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1531272257522515988) (lf 6051225687487578062860) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 96764405874736) (lf 2007277) (lf 2007277))) (node (node (lf 10625756967207516209168) (lf 1117021359509012586) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 102816351084699) (lf 1035940071326974016) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 909817289648668692) (lf 53332690034719) (lf 53332690034719)) (lf 3375389))) (node (node (node (lf 1237127) (lf 3375437) (lf 1237127) (lf 1237127)) (node (lf 15637881009) (lf 918820090991345692) (lf 15637881009) (lf 15637881009)) (node (lf 8412670172895966150788) (lf 9150639020528540401750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 765696604954247194) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5435957257) (lf 3375481) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 7896026217641687826484) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097464516) (lf 6494001586253917896712) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 1044925280483475492) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 117653516058635) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 8265105215404137693238) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 6272640659568023879692) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 8560199081786545356862) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 819754098428919860) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 1008926169741606976) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 111056580591636) (lf 1843297) (lf 1843297)) (lf 3227943))) (node (node (node (lf 221195) (lf 3539285) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 8634031075386093895708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7896134315035445444742) (lf 1103492969715548186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241481) (lf 909811793030365210) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570256915) (lf 116558433779723) (lf 5570256915) (lf 5570256915)) (node (lf 1450159) (lf 1053941275965259828) (lf 1450159) (lf 1450159)) (node (lf 7449862223) (lf 7453367386077380771848) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7453367402570055188518) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305586188) (lf 136352864723064) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1515577) (lf 1026922976333267002) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510676) (lf 7453313345080875483148) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3293449)) (node (node (lf 12148056227) (lf 1008908581313708090) (lf 12148056227) (lf 12148056227)) (node (lf 4362592289) (lf 981896882375311436) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 6789140491931134230550) (lf 6913040483) (lf 6913040483)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p38218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x389c65e8e1b1a7203741d381d9053e418c13f510f81ba404a886c1a10692404a885cf0f07ee3c4a884c3f707f23a5a883d1071c1e0d1c7785107869a0d14717485d90722172882c8e90f65440e016845ea20301841b0812ca1ff00bc22f50fd88f215c280fd01f04fd3fbe7f780c2a1f7016411350f981ca13c406147958f2a030a87bc1d5044943d617f80ce8f4323243d050f387f606da878c68b0da943be1a69000a1db212c3bb50eb82de0722874c00700cd40ee81d80c2a1cf0b54800485991d62162872c2e1019d438e02a80c30f1e23a43bb806b000e23b2870c305019d40f6061903d023d437e03082e3019d437603790dba0de06f286cc055001201aa86bc0f10bf543561a69012a1a709fc00a8154a18b431426050d1806a0242867d06d0fd5433606e84f50ecd432e2768055081e11aa863c77b11ba200486350c990d21432863c3fd05ed431601480ce8f331e6406150c380aa047a860c3db036d42fe2f48f88a17b41b4436476780aa1d9a802c78f01853fbe7f782f691db401411348d391da234c37150b380aa42ca85dc3a707c542e68368800a16f036c85ac05500dd42ce01c8066a1630b3c80950af87f60bda856c5e90a21404e02a9045113a1f8c1128015000e404a822c0550efe1ebc822503ba07608aa41ac8c91069405e0619017037942ae81f87b6a15322743f74837834601fc41b50a791ba211242ac83910a920de1f18155106e22743dd50a58f22030a810c0c3204205527c4c0c30a223e243c750a3a0de06da850c05501a60234034909fa0da1e1a84ec0fb0239426e28e85bd0b1509e60408278904b23b4412509991921fb284bc87310721e3284ac27b21270234848c7ef113a1e2a847ca690eb62a4a846c0eb056e416a3b6c76d10e52236476888ca1171e5c061487791da21da844c30d065d421e18683ac9f731f9c7dc82f0a10b076482bd0572001420e46e87df20014206186832ca0ff1e744758778a0fb0cac0fb507b81ce40ca83cc05f06be04b283bc13b20eb03b40e45065861a419280fc0c3203e1fa2839c8e90fcd41c646e87dea0df1f34836c8dd0ef541ae02c9060a0d3015c061903d0249419e3fe82f6a0cb0cb40f483ac904723bc41150638fd241041795061806e019a3c2c8eb0f093fee7fd82f2a0bf1e3c3f380c302a609fa82ec62720131b8c80488a2a0b7013c0515059810201640ec904920af09ec3ee905591d61fa281dd03b0fbd414e02c9048a0a3030c047878f11d21e0a819c04901451dc602481948edb030c3b887988ec31f6c3f187610eda1ddc4299032909f1e4c061476781861e3c3c987610ece1ddc4279033a06601aa827c8dd109d41363ed9048a0971f8c44e8852a0930764113504780ae0374061878f0f261d843b387770f564116033800502393ff607284f31ff9410e04682f10f0a410647587fea07340e4061503f91ba1eaa81ec7ab207723743c950398f2a40de7d6811ca06b1db44025033801211aa818c8e90f4d40be02b8039205b036c815c0671037030c40d8776a05323243dc500fa01e1f6a813c1a10239409647487daa04723ac3da484b91d2212a810c7b5203f23ac3c8501d8f9206e280cc081059a10040709018a03701642008225036e1f6c47487c8a03306dc061901790361f2280ac7ad11921f82809c11d00ce40463d3900f91d21dda806c7cb201723ac3ce500991de2342803c76d0fc522e647688b8a00b1f8c061876d0f2d400e1748294a00307641124fff820205b27fec2f11ff7030c7f7c7fd103723a43c745458dfe110c2da85448ee71dcc40d41e99fde208a0f3c1e703d21be27fcc14f02f1202e476880a9fef1c0418983389feb3e8c018439f879e0e7a40ac8ef10290e7e37d8315073e0ce27f9c1c103213fc637f85230b6e151a7f7c8ef10113fb628c853e9fb71bec3888fda91ab2354371487991c621e27f5c88b11de1efa7f4c7110ea11cde37d86890e6d1dd63ba888b0b113f9e2c583ad112622844154fe58d121b327f1c53d0b123f8643a8fdf91de222a7eac6fb1fa93f7637d8fdb8d121cd27ecc6fb0d0e1cd27ebc6e3111e238c46a4fd58ce21cd27e9cfcf0df13f463e0880d91c620327e7c02b005a18727e6c5b9013607140c94fcb85d20a427e4c2e70525148628c85210866006c42088e90ebd3f1e35685ab096e137a7e2c5170a793f0e1e183c703be3f061748292856b077c15a82909f7f15942ae810a9f0f107c7c34fbd8a02107c2604fbb85e61f6c7dcc8e90ff93ede1e683c69f6b03247d84fb391d220ba7d8c5dd1f4e15c27d7c009000a0004277855908d2047c4288fad91921eb27d5c4810c9b192c32686f89f530f2c18a83369f4f1c6c2ee4fa5819600c27d1c1e103c61be22b6c71f0ada018c28084809f43018c280847e9f3f140c2604f9d81da3e6e09a81c89f3316c42724f978dda1bcc2b74f958e3631627c9c4ed0a1d3e4607681350395225e47488969f1f16c42744f8d956e0f345c04f8b8df61cf239cc6fb0e221ce27c4c8e910d13e1e28084b88ae715cc377856c84331c041078638840b086410280309f0b16e43a54f8383ca0a42452c8ed11493e062d8874a9eff1bdc3778395046e0de27bec4a10b1d3dee08481669ef3149c29480309eef0c441ed83aa9eeb0794173823a9ee716f47b8c51d0b113dbe5d385791755) (ReplayFast.packedGroup 6 0xa7c89cc27b0fd223ac3ff8226a26b076404082d1074e09fc89c87eb11ba1f7c02c82d1226a400414f913f868a35fa899d13302e605c4692513983b244e414f829d2277095c6ac513985a202041d3827f0fd223ac3ff82271aa2035c8998081074e09fc3f7889d0f164454002808c844f0b4411351339aa205d46dc508383b2016416891391c72067407083fb226639c41a29082a1df1f7c46e90eea267076404082d104ae38fc14e913304f544e60ec808100b20b441d3827f0fd623743ef9139222a03d407c913b1baa44f61a29000a277017c09c812ca273039c0b79033053644ca89bce9b02e2375289ac7e911d61ffc3f588dd0fbe01641689001068a3a6c113c0e1044d44ce3f488eb0ffe44cc07280e11d4944ce16882f2a26309ec3f7889d0f1643ac046512f82de3e72894c29f053a3562740c05f026a04b407a813103b20b447ce816f222a44a40d58e810aca39ec8978e71068a0fdc4f9512f84ae098c71f8e83053a191482c512980b20b448948e71068a0fdc800912d8fbe237441983e8a2530764040805904ae098c71f8e83053a416413d86450fd239ec47585650f223a0487c8e7ca22b02040d183a7222a05523dcc2d11dc6392c04081a3074e1ee474880e12126358c14f817304fa1fbc44e878b0f7644a2849c3fb01c20e9c0d182d101ce424c14d903302de434e0db87b581021f3c3e588c911d61fb43da90d2a1270b441d380e107f602047dc827ca08341043f447b98102017c09a812d0056007c07a81031b8a1ee46b180d7053e00f40ba8845a12609f23dcc05f026a03b403d8f9d07d703b40408c8702de06240aa87b70f72237446488450fda09fc13e8019000e075c14d8eaf014e095c26183390436187c22284351dfd01a603483eb1dfa3cbc78c90379c6240dc739512b853a095c7635127859e446281bc0fb034201fc81b8f410f5a415e0728f5aa06f0b3c02c8349200240dc3f047ad83b20b3c12b8ec7053a44621f5c7ad1cce3b9c7878e2700fe068c1d382db03b20d3413f87e911d620c41f547ada22e449c82b87aca23f035c02c81d505463eec112505785a202040ec90571be634e41d3827f0fd223ac3ff911ea25302340028154a23f0a7c06b82f2a0af0d340ec808100b20b4488f8d49053e415a88fc34d03b2020402c82d1074e447a893c2d11dc6392c7078d630102068c1d380fb053e09f43f7889d0f760554892c1751b89445e17a90850f5b396c3d68e1aa2270394790481d8d76137a3d6c34d20be1e9c3d688e9119220743f0805905a243dc789910b071a08940ea8eb704b63c8c3988f26a1ef016412b90f71d6d42168428df3069a069c16890e8a107420c877c08101ce1f343f581b704f605bc14d9032a1d3016480087e3113a1ebc08e80f71b6542160ec808100b20b441d3827f0fd61fa43f788dd11d622743ef87ff0f76421407290ef1c6542161d381a300b20b44800834d2226039c819829b05e5417e0d18059069a427217ace4b05ea222e0728f0285eb383c07d81a31dc60e9c04082d105ea05bc0aa87b911921fb413f81d71d5e095c8838ef107ee20da17ac0e705a240cc82d829b20c5089e1fd82f480d342140348efd1e5e39cc78c8cfd1c62222c1138dd680df0374037422781f6068406e81d900fe0b3c02c803720d61ddc474875f0f4e1f6c82f801b023e089c275840708ce153c7ac80632099222e06e888b1d3e43a40b88dd6a09b016403784870eee18ec474904ca22343e427885e90f1e23a4434850ea1d303ec0d0807f00b2055c87487b6911703ec0d080dd03b201fc1678059111609ec3f590e991ba1dec037488b81d2037403f829b053a3b1c6eb804f20d6028c3bb816f11d21ecc0ab43e780fe445a034d08522223b9c7718ce31c96383c1688081074e068c07d90e902b605540348e9107f6222c3f488eb10620f9a445c0dd00aa0204168827f000e019c2e0c77b11ba2004857406982de037402a808105a202140d780e920b61fac46e877b0f56170408f851d0b12222c47787bf00d200dc0bf45c18fd223ac3c887eb11ba1eac2e0505b810209fc13e81d70536416c75750e981ba01541d3808105a21edc3dc88dd11921dec3f690e8a237015403350458346037402a83a705a242743d388e90eee01540409045113a1fbc874d0e904fd444616d9111069a37cc7138cbd1c3601fc1d381d904fe1fac46e877b223544861fd83e6a23703748358da0a22701fc0b7815501f23682888c2db2222333c7338df301ba069c809511185b6016403f912103460b6c8898f0ea10b446c84291111dce3b8c6718e4b1ac60b4404083a700aa037401a829f04fa44763f588dd0ef601a22e0c0dd00aa0b4406185c1023d44461a691111be5421688d9085223601fc0d1911d1dce3b8c6718e0f1ac60b441d38055053e09f43f588dd0f56427288ec1a300fe016416d911d19e23c3c7138d79074e076407d80d3006a09fc3f587e911ba23ac3b287ab0fbe1e4400d8125045a030c20384670a9e18ec2758f332247018c243511d85b6016403f911d22430e9c0ec911f84fe420c3f5511d85b6068c889d1131c35446e77e8f2f1ce63c6467e8d83059e01fc0ec80dd053e4466831827aa10b392c7338d491cb6016416d807d053e421288bc15b222b426413f5113a21e33aa84cd0990f71444603f82db069a)) (q (ReplayFast.packedGroup 6 0x1f9e02480e7059a02046439033014a073c35d85b120c609ec0eb8eaf0fb70af43a5418f9dce0b34040818e8f1f012407381a100ae3b9c77182cd010242ec0b787db0536029c26187df01861e3c47488690a1a3c0a3efcf0b09e63c0a3edc2cd010204b400381d71d5e095c778818f0f771e7446e880105e51e7607d81a100ae1e7c3d58111070242720c7c1a100ae3c2c7fe8f02825b0b34035c081223101a6034806b1dfa3cbc7398f19059e01fc0ec818f1d3e03840968d83053e05cc13d87ef113a1e2c0468035007e33f476382571e8210043bd412d9e5e063c74f8e73025a33f439e8dd68ef73ee413d473d83321014417412d9e5e063c74f80e11ce60664167812d02723d046eb8401228d04b60c7805f025a00ac02480e71d3e3c64797873d05360a748959033014e3b1c7a085b908020644509874707a61a94306821a8e7b39cc07081d900fe449a0c7cf1903b239cc03f8f2f059e375c0c78d8301ae0a7c01e81752129063e7398dd701f23c640ec807f1e5e0b3c02c80e9031e33f406e80370e7a04dc8358f410eee1de43bd88e911d623743ed87e70f3a2004800827b05360a74763804f0f5b028c0b7879782220e0417b473d9bae39cc0c78cfd1e5e03a478c805f025a00ac00f90bb02de062c0c4803701ba03e40ec807f059e323c83587770ef223a447587e70f3a09ec088829b053a0c9c0538ec70b833a0410d418f80fe3c6479781352176062482b805f009203a409a807b0f72040c0158c8f0f5a0ce43d68f41009203a4647818f05360a740538ec70436096c35b84450c621bb4306873b13de27dc1c18a3e831f0764167805904f61fac3f488dd11d61f7c3ff900105e20e141c089f10d1a1cf2035c069031e17040358e671dce3c3c6bc807f03460b6c1d381d904fe1fac3f788dd113a1f7c3dd913d0f2e3cb48ad884580be04dc096406b85a201ac4228e4b1a92396c71c807d053e076489c48458346211402c906119d635b474a80dd006a0fec0b98067a146019a830c07f05a20e9c0ec912104fe1fa447587ff1b72349414f8226908b01fc1688ee319c63a446b183a701ba05cc01a829f108901ae0358dc91dc633ac06e82d1218e41aa035c2d1010201ac6d98e4b199e352401b81d901ba0a7c884827a80d70204168805f03460e9c8a881d904fe1fac46e806b025a04dc8a6406b85a202041d381d904fe1fac46e877b00b203d488a915d01ba4184692803500d545766558175193945460408d631b8a0a7c07c817504fa42640aa45c180d217047338ee71e1e01fc0d183a705b6076413f87eb0fde237444e87df0f7644f4796915122b73a5c6e7915980fe03e40b88154a2a3017c09b812d01ea41222e0c18f00d2170472d8ee319d6068c02c80dd22a23a541fd8f231e4243762f790dca2af1864018515580be04b2401c2d10f9e232440190ae905f03740b890a320d50fa63bb88e9105e0fa28a9c6ad0e9545460748ee300be372406e8059034601fc168906b0eee23a43c780c309d60bb4067514f8ef62374418c80105ed1fde40787b3919e1fda2e0c18f0f66453c4188ccf1c7236cc06e82d10b8241aa418c83122430b4404081d9074e09fc3f588dd0ef6016407c911502e2335c06e906090630b4404081d9074e09fc3f488eb1062068c8908db8a29f0b446718e4b1d2203740d183a707f637143f1c17121a51ece04082d1031e01a43d981d90fc604dc8a688dd0fd609fc1d38ccf1b6639c488e900f22794536168877b0fbe44f467b911d1ba944f602c913ca23b037483547e383b203a404082d100be04b4098802b003e03d4081904918fe333c6d980dd006e42ec0c491090fc609ec738833905360a741a280a71c7e27dc10d86ad0c1a1a923f1d0bb0316333c01b80dd03b20164074808105a2442413f827b053a38fc0e8911d07b640043f1889d0efe01aa88ec259223a2ec48a5c6a90da9447624c85650be5442602c911ca17703a40e4504981d243ac88a47b381d20204168818f19c6392c02a80dd03460e9c6e2803701f2019c3bb88e90f661f9c0aa816f20b53a0635b874a839703a405280a303961e4635d82bd1f01063e034818f1cce1e4477347b980be04d4096479780fe03d40aa81751b9d1e4678782db00fe07641d3827f0fd223ac41887910fd623743ef81a30f2e3a5c3dc8f2d068a442485d47b980b2017c09c826320923cec3228f331e6a038c06184f11e721594098479780be04d47ce812d02de03d488a418f80d21ee47408e5b0f2e452a0c6c18f0e9206328a5ce9507f6038472d81a305a245266e4914782e245160db91438f9e232440182f6a26b13c479050f9814e410e2dc8191100b1d1c36a4797834601fc644805905a2017c09a8131025a040c6e487971ada035c01e8175100a3c4c885834520860a8c75b825b1e4e43e411586451e3e15a4791873b0e6227e287cc1a305a244b2402c0ed1912095c13181c9226a0f4c19e479780be04d4098805905a23e740c4914303aa3adc12b825b1e26442c79383451e42039417b8801100a237444e87df0f2e08ac87c8645228a3c928a1c05f026a04b4081813100b20b448a18f13068a08943f1889d0f2e3c8407290f901863c9427791458aca3c7a8a1cc8904ae098c19e9134a2831acc05351358746420e38a87349d030b4404081d91d02420c89a8d491c72) (q (ReplayFast.packedGroup 6 0xfa61fe834107d14006307803087d300d406b82cf03460fa488d4fb981ae3c6416790011d6e095c8858fb91e25400606b82cf007e075415182250fba1e14897808c9ffb3c641b98e1b0682068c7fe8ceb01ae42c27fec2cf04ae447c75b437b85ea076416787e300d20d041bd8d49053e09ec3f590710fcd0dee0ec82cf06f609fc13d83a7053e360a3f1c2f500d20d0479787e305ea01a47fe8e5b1e3233ac0d180dd20023a541fd8f231e0e3c82800c0dd1e32068c16783412002401409b910b1b920fa488e500599120d046e4900503aa3adc02781cb02de00dc07c80dd1e32068c03f82cf010a016488e87770ef21dfc88288a1201640d40aa81570226044428c901b0fe6202484083f705520bc280dcfdf226a1622802c2cf044a401c3bf911d1b91400678c81a30682404c70d4ffd85ea1f8c03483411ffa33f43f390070efe01ba7fec1d9059e0d043f387dd200e41543bf827f074e01bc6674f758e460dd23f1c2f500d20d0479787e305ea01a41a08f751d2a3c640708e5b03320fec16791489eeb0b3c0ec8f751ce638e41fd819d01c243bc3f34ff381f223727bac1d9059e1f9c3ee905504fe09ec1d3829b053a3a7c83d8ec7033205bc16782571eea3d023f1c2f500d20d043f18f2f9e5e399c78782d7074e0764419c27f06f71fac838822486e70dcc378837a8fc7012407382f500d20d0416787e31cb63c6488b8f9d026a06240c591131066442c0e890f70bbe1f9481288730ffa3c8417985130536130c0534fd5a09611aa419c0e7009204d403d82cf10663c4c7d58fb984b63c9c17b8801103e0e347914fab9e26372475b8267067e0cac2478f230a9a3c6c7d4c53b13cd20ce0d182cf225a43da3f1c2f5059e01a41a081d90fc604d43f387dd0fc24154410827f04f60a7441983a71c7e095c12d8e711d060fdc1c68e7e9067012407381d9059e1f9c3ee905504f60a6c05384c30fca21cc82b81d10bbe144c7ad438d8e620e323f1c2f5210a40da17ace4b1dfa3b8c77383a705ae0bd46b1829f01ae418c13e42f59c963bf477182d7074e3b9c034834105ea338c06e88331d220fec3f18dc49067392c8228e0f01ba068c16b83a71f5204dc7788dc507ee00dc1f1911b20da20ca7d4cdc5217600dc72580f901ba068c1d3816f106f05541f5c7b706b741b488d42f59c963bf40d18ee305ae0e9c77380690682039c17a909300923a4409a8f9d00f605bc6e280f9209220dc0e983f707d60d6c778406f80aa01ba7d0c0e522211f8e0cc87e29eeb038480d4f0780aa43723bdc2cd0ef523b602c88ec9d03016481d45218a3e1482477c0631f5523ae072850c91d3020c866476180b61d82471c19b205d15b62b6856e91bb0b5c88a48db81be142a46cc4f12159235e16890ae91ab01f485048d19ede2eca467c19b2185233603e90d091970b5482c406d80aa01b20aac07f02a9089602c8224812301f4048409580fa025213dc08104f5055e03f815682b701fc0ad446b80b611aa046c07d0119129e04184a688d3016c234446f80b611ba236c05b08d908a602c8228845b0164116422b80b208aa092c0570249047e02b811e8243015c090412380ae048a08ec0570239129604184a48953020c254408f80fa023a049c07d012509fe040827e8957020c255427d810209f20acc07f02b1232637d9082918704dc88048bd91c623523b7c8e30edd20664718818914f238c453476591ba1d92458c8dd1161221646e8884903f237440f47d791ba1f5a3cfc8dd0f3d228647490048ebf23a43af485791d2230a41dc8e910ad20b641d882c902720ec40947fb90761fea3e2c83b0f8906b645081ac91272284449487d914221f2432c8a110c91f0e45087c2882b233c20a48b7919e22f2431c8cf10c522a646788a88f8f23bc3e348b591de22da41cc839119922ce41c88b4913f20e444f488990722222439c83910e5212641c8848913b2274465489b913a22ca3ecc89d0fb1221e464889a908723244434821919220823e7c8c90f9d1d8e4758762907f23ac42147d591d61f52371c8db0dc520f646c86e2905f235c37147c791a21b8a20ac83f08291dbe41e8414835b1f1c0d6401b8ede006a3b5c76b00351da63b4801a8ecb1d9400d47638ec6006a3afc75f0035019e06d805500cd1fbe1d381a305ae0f8a3f4c0550332037401b817100cd1f9e02c90e68f7703ec02b90268f5716dc7f947a783324562319c6fd0c650cee380833a867b1c0419e423b80c208ea39ac6fb0e69151e37f85468903018c240413180be04c2099c05f026501ee02e807a825f017c09746318dfa18c231cc6fd0c7118d637e86348c6f1bf431b454d8dfe15322a4c6ff0a91152e37f854a86731c0419c433f8e020cfa19bc701066d1cee37d873a8907018c241448580c6121223fc06308fd1e763898fd48f271c047d4478f883e3e82243c0611ee9030e0348e4b0f1e3c1409d8ef101ce068402b8ee71dc60b34040818f053640cc0b7818b0386121c3ce88dd0f261f7c061479d80ba03ec0d080570f561e7408f80450a9e15542ac8eff1e0e3c0424584170a0a11fa243cf0500ba392c07d81a100ae3b8c1668487023e1e9c4749066890f153c2aa85591e0e3c0428285dd0b4a1d343798531090e11fc33d8656831f04ec7788ee7059a02040c787e702de418c13d80070f75) (ReplayFast.packedGroup 6 0xdc088875f02264204302912c8f5b36846f181a1114213cc6ee47919e5e03740ec82cd0f223b048808e051dae3d3c6df829b01f2447401b87770ef21df43bf90252016210c81a822506821eb400f805102663b2c2a7853b022a0e0c2bf47ad81d21eb23c8cf2f01d203740ec8059059a02041bf813722723d3c6df8e0502de0a6c07c911d006e068405187770ebe22840118051206240942758ecb023e414c204854f0c76448c76941cb81d21e448a0804f057a072c646829b0146062c85190070efe447489e8c7b2091428e02780e9191a0a6c051818b02de029c15e8791214544f606e911d223600ec6ec50a383b20b34112834122020374032806f0ef21dfc80590352146368489ac0f9006e1e5a851d15521461adc26f862f04d932360ec82cd04f61fac836913c8397013c79781d900b20b340408c8d039637540b79134a2831e4403282648f2303a40ec82cd06fe07440e485b302de062489c8791227a1ddc812822506821d2c38086fb074544f60748791039206240e885b3223a31ec3a5513983b2016416680811e9e0a746df913581f2447401b87770ef24094839875f20160894829827f0c0a0444089870d075244be840912d8a36406e3e388089e9f03740ec82cd215a09ec6df87eb20da44727a1d1171da9324614f80d70259289e7a786451e85276e1af901a858b0b1407280d71b120b140728ea501ca340c07280d113b60a6c14e8ed520f6062c0c4879119221d2a4edc0e50186276c12b8a27026a44b2888d12f22024442897cc8d0e95289e12b81d9059a09ec3f59071044a0d0407280d10392062c513912d9e924404719512b8e361d3a513c2bd04ae324440149db81ca276c09a813b1e92440470287ff1b41276e02480e501a2289c83b8263031244ac4ed80a70d5a1b52895c6b50585289e6ee8ed50ffe3d22162c0c303b2289c1629119a2523542162c1d9059a446464e829f04f642a43c58c9d22ba0b14655511981da446412b912b20eb41d412d81d10b6620140ca512b83b204d48939129853e04b2893cd7f220234e2890c1d113b616cc0ca87470d4544660ec912902590b1601e808c85830b143a382c0944f030c0ec8a2719ae039c024812d05360a7483d80a71d1616e40c887472211445e0ec902f859a0a740354a278186289c8175115814e442e0c590ee857b013c07482bd21cf0624051502f81d2433414d829d19b6013c0518189031640ba868c4f31a1140be63a902e944f03a4061804921a20a6c83d80a70312062c8738a27026a442c88086b32221442e14d907b009203a4053818903163234877c6b30e95289e061829d009203a414d80a720f606240c590e721de442c513511198fa1d2a885c0e90f22442612d86d4a14700ac08183390435289e024807b04ce428c2478ed70a9a137c29d86ad144d43be8778dbea2030d2487bc7e7202a1eea877cc7b205d439e02480e90536029c261829d059a095c09d82631db607442ef8ed50a2621b4838905321bb190476e50d1818643360ec812ca147012403d825b091e3b2a445c3a507e9030e0618e911116428c67150c3a0da42d2851d0a31b8942c63bb90b4a15f105c22e50ad83ae00e40c750a3833205c401b90a1880a019a445c0c31115427601f81d7212b0234849d09104f5222e4458e90a10b41ec0b791449117222c6e25083853605bc83d506181020a740eb877a911703840cc82cd02e2222c77884012289222e16682571d5e0a7444540c381864182835c34106be1eec70750619ac6035c14f82cd1b8a05d401e9056a0b313cc7855057811a412e3c5903505e54116808911aa06702341ad87869117075c03542f58312062c3a540c3818601a417a8ef11b8a1ffc75790331116013c07c80e9059a020481d8ce3006e446c3bc900b1e0a41140c580a50b62073a822c0e9190e41140b78189022614ec77f9049857e1d2a20ec41d08361be215fc04f057e13740535045809e03a464380a30fb70afc3ed503b8682017409a8e0f00ae06843dd8fad0f2a13ac1f980cea06f062c7dc503385ea3bc46e287ff1d5e321c02781cb03160624817c0e91f731d2c3c8c04f057e450217ac34106be383c6e282f519c6037401b8403a23640443dd40c38186338c7dc8f2f1b8a3abc02780dd01d2321c07c803722361de43bf900b206a1e440b781890316044c782853b1dfe100c14d80a709ba1d2a813c4f30a19100e77882cd08060bc23c8c04f01d2321c3c84fb98186338c06e80691e5e3714757804f06fe03a464383d9204e04dc7078fb902de1e4605180a50f22073a813c37f01d20f640e481d102de3ee4707901b82623ff638d8ff38ba61d3a7dcc03701f2068488d87770ef240c4805811d023e0444185870f065a0d4440a88089e5f03741668039053a075c0c7c27b06b61faa061cc871b8a0bd4778818f0312062c3ff8eaf1006383c44580c2900701243dc802b02060ce42e082bf0e95170607485c1014d1ffe166829d0fc7010c1bd418f9b8a41ec85d829b026a383c445818e86f7075c195827b03ee1f5c3f542f5859a095c757829d03ae09ec82a87ff11160bca034c06906820bd41bd8f2e87d305d47f9437b8fc60fa41bd8f191ada3a5472d817301ae068c1fd8803036d0fa603482f506f6396c3f18d6d1ffa0d047dc8f191ada0fa46755005903644727bacf75025d)))) (q (q (ReplayFast.packedGroup 6 0x95c75b82a320ad44260ec82cf2212445c64e803d1955445e07081af2266445c894803d227544a607091291a49445e14e909d00863492884c1d901c20b3c84a8c9d222e44ea84ac0e102e60a7c84a4797818607e43cb8e5b1a9207646484797818607e403481cb1ada3a543cb8ceb006a035c167911b0ef21dfc3c2900b1136442470d835f026e21146e4802b003e03d40ba8111011a0c9c14d82a307463adc12c872504363c9c30f866aa21300d488d877700fe01640d0902f91423d367a68f2093b7145c80d479781ae0b3c12b90771d6e05bc151803f20ad030e72580c31dc507e603481f90f2e3b9c7338f0f19e240bc74b8f3513b6373a864c5ef0371276e01b819900fe276a817ce671e1e232c7138dcf006e40ba851c11f1f5a1da2817c07f03423cd44edc0df05aa016488d8777203a22823cbc1f900d21e5c7718ceb13b63722802c8a12161276e79080dd1cb601fc167805913b63a540cc911d0eee3d3445049db81ba396c03f82cf00b23d344658e1b03424012465c0e9026e276c0e848198076446a3cbc819119607e403487972262333a3cbc819119601a48988796a03300bc22d4819919607e41bf806907b2206481790c91196076416681f906fe01a41ec81cb199e38e479781371c7e36cc6f990a3009e00dc88e80f705361ddc3bc80a320e6402c0b79018a05f232c0fc837f00d20f648178819999e36cc0ec82cd006e447479787770ef238fc81290732016013c112905304f609fc386829b20ca0c4405183ad02de209c088881901ee0d4a817d02f2193232c1bf87972192013c88450c9a1920dfc12c91099e5e44e40b88dbea1f31bec3a550c9835e428c14d90f9014540be46581d9059a07e41bf806907b2072c6678e3903a207240b78db313b600dc6f980f71e5e44743bb877920e6402c80cc27f20ca04427ddc2cf0c823eec87d48cb8186392a0fcc1f91dce399c7878f3500b20b5403f901d119604ec74b8dcf1e6e0664071901891974074733807f1e1e0b540ec82631e76232c74b819901c63d0c47648cb81ce01241318f3b1e1e0b540e885df1e86232c829829b0fca029c43984c30a1240762798f3c9e87190479e41f980d23d0c7718e5b1e420164167807f01ca3d340fc813b1d2a37247918199203305c42f7863d914240720fcc0e51cb601fc16780590092039c03d826304ae3c9c75b81f90536028c05384c30c7a3a540cc8f4d1f4322848644f4d89e63ca231ec16f03aa039472d807f059e01640e885df13b637242898e1b01f2010c436886b10e206843b29071204640d40aa822521f6055c17b83110e1a18f428f8f770faf20b437141f983aa0b3c17988010fae41c487d86451e3e122c78d80470c4607e27a1cf431c9639f40ec80e504ae40bc71f4f4380ca1e5a3d6c1cb0f5a030a513c53b02251eb60ec80e1035e01240cc8059059a02048a6829b053a028c053816f0b72130c0c8874709be3d0c47690190c763d247608fa104b63d34513850509161eb27a1d1091e8545263988bfa9e8707648a6829d01c245247a1514d81c204b2897d08b200e42a4897479780d2030c3cb81caa29313cc76e514780c6033a8a0c89d0d891e5e0cc81d9059a1e5c0738cab02e203e481383a5018e0fd41a0835f21ee32f289ac0c7059a27dc3e4504386820fd23cbc1d9059a1e5c13d829d2085446608987a10ed1410e14d81af2086336c02780a3014e16e40c8874704b21b52352c6a50c1a186c10d5043835e012483d80a704c6410a3cbc2cd00b20384040819920aa42943cb90dda1a2340a3cbc1d9059a1fac838905301c2098c12b812d053a437476d42c5882e448a0e5c0c303b20b1406e81cb22320b1406180690f2e44c606380dd059a42c44fbc1d92269063e14f8035031d1e5e0e582c501ba030c0ec8059059a02044fb913121460a7c69291271afe03e401b911d0eee1de43bf906d204a41cc3af900b206a0894829827f1b1203e416680812282213c0a68796a28318ec20384eb08ce13c46c28d8d227b1594891513181ba076402c82cd010204dc851829f1a4a34e46c580f9006e44740d08777114240c4812875f09d6047c82984070a9e156431d91231b0927de0e582c5018607648988d2513ee0d043f390070efe44724fbc2c5039627da898c0dd059a020414f8035226127de061913d03a207242d981950e8e0f541e99121053e35fc3518a1313ee0e044f7513d86fe07440e4816f0b6644e40ca83d307461c44866c2590e69072e0e582c501ba030c0ec82cd00d2433406390b50eee44d68129073225f089413f912d8682222a866cf2f1d16013c851829b014e130c75280dd216a1e044398ed31d51428e06e90cca133153c824c63b2245409e0aa909904fd3d3e1d281549daf16d43a541cb858a072c0614ecb9f46086a3d6c41709011e4686187ea8397037463d81cb0f5a1e440278f2f01d203740ec82cd044a414c3868ecb00de1ddc3bc877f0f0241cc805903510e609ec14d80a3014e05bc89a84c31bc63774769c0dd204d3b2e0ec8059059a02046ea80f9223a00dc3bb87790ebe41cc805860504f609fc14d83a9014605bc646c111225e044a3d6c791009e03741bf81370f5a31ee803877f21691eb679780e901ba076402c82cd01020894829870d00de1ddc3bc9073201609ec13f829b0752028c0b787ad01f2) (ReplayFast.packedGroup 6 0x3ce40ed876a9e6301fc0d28f3109fe3cf2798c8a10eee3cc2799c2d520a6401c3bf8f319b9e3a5e01b911a9917409482941b383661e5e06f8f348367076416a90b50eee1de481290732016414c13f8dcf006e01647a18f3b03661dae3cb8f32836703e403f84891e6e3cd4798901d0a7622840a6811280d3030c0348e971e1e01ac0d980e31e69170631d848083673cb47738e672202389c74b819900fe373c79b817103b20b5402c85c11e661dac0d988a111da1f2431d81b903b6179479c45c183b20b542e088ed0f2f192479e476b891a3ea2333c3410fcd170627e8f3c82971e143e540698186052c03487971af106b6150837a80d3052c05a80c31e1e01ac7968ee71cce4404713813500d2076416a8c8b009242ec0d68dcf02de06240c5834106de0d9c07c83390fce1f743f2900b20aa2154401827b1d7a0a6c12d85c11e7600ac7d18f43025e15842a7846d1e65052e0618f0f00d63cb47738e672202389c09a80ed03b201fc16a8f4d1af23ee403d8fab034a3ce40a5825b1e7640bc1a087e70fba1f94803878520164154459827f029a05446e78059007a1dac089808f080e14dc261842b1e62122c22f8f371e66187c39886450ccd40be79d81351e5a3b9c09885670aca3d0c79b873b0cba1cc451e414b9dce076403f82d500b23af4133803f05424274246848f04f6052c7998f31215210243b54fb98096373c75e817521393eae0ec807f05aa373c0ba909d1d7a096c7d4cf3b1e8606cc4764f4d81863c3c0358f2d1dce399c8808e27026a01a40ec807f05aa016464580492176373c0b78189031603e40d6834106de0d9c3f383390fba401c805905504f60a6c0d9908b034a3ce44018ebd0b8200ac7d1855f025d200e0218221865604420d9d01d1e6906b609a8049191642ec0c581891b9e03b403d8f2d0f72200c0818ebd04ce0cec195848f1e6e15347d48f308187030c03581ad03663a5472d8f13059e10040708059033201fc6e48171036e40bc3e441bf86921eea0d9c1ad222606b406182cf1cb601ac78981b319d6443470d8069191206fc05f81a51e4a3ca46e48037223a1ddc3bc902510ae0884115863b0c923c7c2828565224600b42118421026632461b783670df1088672d80f900fe0b3c36480590c76088432487631e3e101c3ffc50522791dee16786410d85190e20a882e83b714142b28484839701fc02c8033009e014488d8dc91d6e3c6c3bc80f903aa0cac80587d50ec6045421681fa837f0b3c03f80591b92447481787768367030c03581ad1cb606cc0df81a503423c9470d8e5b1e2635b409a82cf1b92076c07c8175007a096c79386430682072c11587dd0fca409480588b30ffa044417b83870cd1190e79381351e2632243dc8131020a040c2b386f91e461cec0e58731147e184c51e434386560234088879f0f0d06fe0d681b31ada030c0358f131cb601a41ec8343026a386c0df8dc8868706b40d980ed20ea076a0fcc6411e51076e72d8d6d1b9205d40768eb705820a8c89089c2837f00f40ba80f9059e0d243dd911f0f521ebc75b900b2046401c12d81110226055c0aa822504563c9c19485190756076c32187d6836703b4061806b035a396c64482cf009206cc0df81a11c3604d485d807b0312062c7dc8faa837f01fc02c81bf044a08ac0ea8eb704b6072e79486411e4d06fe8038f4d211506ce644804901da3c4c1a083491c3604d485d807b0312062c4018faa835b030c0ec8c91018601ac0e58e711a92076404081ad035e038420090610ef638fc14d804f03f202fc1a18ccf1cfa06fc0b781b30156130c39ed0b5217a142a0dfce7f0bde06fc83790b4868702043bd829b20f6418471f804f01ce029c2dc8e7103221d1c1e986a504b63a0c73f8f8b229107e6070840103f2333c73e8f071cfd07e60ec80e1010210043bd829b059e42120d6c1cb1a9238e4061806b1ce201a439e8ccf1e5e38fc02781f9017e02c407481d9059e0f646d9911d0eee1e04812907310e61f9c13d827f06920d0c14d83ad014e20ac26181ad1cfa39fc2f0850a8e7b07e40748e7118fe36cc3ff8e3f057a1cf405f82cf06921f9c3d6c7e510721b1474241f983f2039473e41f99b660204167805903f2333c88e877711423a142798e7c83f339c46d987ff1c7e0af40748c7f03f21cf66f98135206e42ea0fcc2cf069243a20e5c0c300d6072c0fc8199035e44cc3d68d7e83f3072c061806b00d207e439e90569bbf41bc0dc47e98a0a11fa39ec19901c21cf420087e91bba3c1c6ef473d8e7a375282bccf701c210048308cdb009e0764040877b053606643d6816f0146340c68285ef226a06f23d6c40101c20b3c8a241f981ce1eb4035c1f900d63b9c7338f0f1af2415c8989094a27344140ab51319af23b9c16a8e671d2e05cc06a909d04ae3af284ec2a12139415e7878e671af2415c84accf11b9e0dfc0ba80f9006a034c0ec807f05aa016488d87770ef24094839875f20161f9c829827b04fe1c3430282a10752323282bcf0f05aa35e412b90771d7a05bc150909d0f2f036479a406b83f2030c3cb905701c2396c0ec82cf1a920a7c0355057a0ae42546b6803502e606648505129861a0eaa84ac2cf03b244a401a9094a2531cf46925109880a3c1a82bc0e1221235b4675817304ae415c01f8eb6a22f132c0475057859e)) (q (ReplayFast.packedGroup 6 0x33c27585d50fbe069476c4ea985aa3a9c84e842d1e753a9e0ba8da1220237526c6c2e506be0fd21a1c3431b193a8e0cc87b49bc31aa43514d8d80ba0b9406784eb05aa1ed40cc81a51d4e14147548f311d451ed602e82e5019e13ac3ef434380ba0b941a1813503a21ed406784eb0baa1f7c0d28d8c8f6b04d40e885df1f3a05bc129805d05ca0b540ec81891196033c27589f70f3621a43ef81a50fc60d043f387dd20aa175413f8de102a23b6440187b48fc70fd43dc8103078d1f7e16a81d90102016489747b585ca033c27585111e910d0e17282d5068605bc2168d3918fa0af412e8da11c0a38bc333c0f90a0f200c4fb879a885b0b9416a81d9034203ec81383a507170fd41a090f686870b9416a9077068634e47178da1211a41ec702829b0fc50d0e16a81d900b20684893805d01023c0a061c06b05aa0764040805900d2030c07780eb01e2333c67e8cd7193a3b8c68183a702e61ed4813827f085a06e400290550f064294283808e818701ac03480c31ce6333c12e8db31ce20d1412982611c7e1f9c741832b0fc220841c587311cfd030e03582d500d2030c3338c8b0fbe33f466b83a707fe0d0a3efc2d5213a3bf416a909d04a6097474587df1d813cee1298e0499170214899466783b23ce43338cfd07d232aa333c2d5213a3bf416a81d9074e237413f80f50fd641c464586670f713ce6042816f22ba338e671825d1e8244047ce8e3099c70b540ec83a704fe1fac8388f9d1917097467140c3818601ac0ec8c8b1e6f33f446e80f91955322e034825d018601ac16a82fb1e823d846eb80f904a609847638f5f10061904645879a9e6b03e412e8f410f3e200c77ec2531d8d0bee16a81d9074e237413f80f90fd6375483883450fcd030e034806b05aa0764040805901860bec7718f3519fa0e9c77e4f3585aa076479a8d83074e09fc3f5907104ba44fc3f34f3580ba3b8c0b782d503b2020402c8f03a0f60a6c79b42fb818605bc03582d503b2020402c82fb19fa0e9c0d18efd84fe1fac82a903f214a417c2758cbd1b13017c06742fb80d60b540ec808100b201a402e82fb1b060e9c0d18f3504fd0bee16a81d920f60a6c13d87eb207e41c47ce825d05f6338e88387e685f738c40df8f408443068c0d08e30818705bc03580690186088464e82fb0789088616a81d900b208846718d88844305bc1104ee38346066474f4dc5a07e417a1e2c16f20f609ce66b81711955030e16a81d900b2072403480810186338c1108cfd04e63422110c2fb20f5030e0348f5b1a06362411083a71f3a04ec15c82bb06e6441c1e280c299c702046c18d9104e70e9c0d184f3203d0886681907b1b1101ae771806b0442358c7258ce3224a034c01a8dc501f209cc7258ce31d221ddc3c088731e06034c02a8efd017e14442f68f049e5b17fc3144efd80fe41644504e9181a6321e01a911a84e702f488d87770ef244143c2815504e602323b5c58502b5088603480eb00d6338c7258ee304423a4406d876b166a3bf41728c87006e3712643c0db0332015403f911b0eee41b48189105190e383c07d87bb1dff44b40aa4c8780be033c2758f2d109d2cd621687772236001400388dc885b0e9c16b910520e62cd400a827e844301a40358ce31c96321c2168f391de20af475780391dfe088215ec0eb211a0af402782b72229088688d87792016371407c82209e7310b40358ce300d2371401b8f3b0eee3ce279dce4b01f23b8c8189105166a3bf417288cb20d6383c1fa81a11e9d2cd61d381a302a910b603480eb00d6338c7718e4b02de42347578f3b1de23bfc01c81d700aa446c6e287790faa402c3bb807f01f20cac3af81f703f6045414d842d16693cee0348e4b1dc601ac79d8efd05ca338c8468eaf0072075c4658e0f1dfe446c2018777068241cc1fa83a51e5a09fa79dcce3211a3abc01c80eb05ae0e9c82d87eb20da3ce688d8eff81be3c0a59ac0a300a23bfa3efc2d7074e0fe41a140c38d462cd2035c0691dc6030c0358e911ac6035472581730332094c757803f054202343c487cf1e7206e2035c0691c9601ac06187df1d213ce678185ef1e093cde13d8f35a0aa429427580ce8fbf03bc77882531d5e3b8c3ef81d71e6a37122a2c5230a893cd602480f902e2010c19588030f461e943ec887303ee0a6c05384c31e0a3c0c07187978bde142a3b5c1711b890d0e0cc90d28367102423440c380d63bc40348ee31c96030c0d98d630ed604d47078dc5068602cc3cb81ad807a06b21a1c17501f63bc43cb803d05420d0a3b5c0ef04a60724757816f0ed60364781476b9e5a42720d9c2e501de392c643876b1b8a06cc0598797009203bc0218f3386f60a6c83d80a70312442a0d9c1b31e5b0b647854ee790e614420d9ce4b026a383c07d81a100ae017406784eb00fe1e5481d908b20520fd485483a50366416a3b5c05d01de033c275804904a607240e88eaf02de177c0eb8dc51e0603e4195804310061e8c3d287d910e607dc14d80a709861422061cee31c9601a477e80c31ac61dac3cbc2531d5d1dae0eb83e91b8906ce0b7815481873b8c7258efd00d63bc403482531d5e37140eb82d701f2010c46e908306f501ae12e80698186399c773806b1e5a01a46788f0f2202389c0d987970ed53cc632490530fca20e4364476b85aa0164799863b1e62) (q (ReplayFast.packedGroup 6 0x9744fb879b044204d43f1836f03a1088663e8da108ce38ba0fdc25d00923e740e7907b014a16c415d82b92221072e66b80e31a05053603581d9018602cc0688069029a3cdc0e5825d03f63a7c0718f5a83f707641d388dd04fe03e43f68db91baa20d41fc83450fdd07e66dc80d51a49072e03581d900d2030c06880b3029a3cdc0e581f904a607ec6eb8d831e8206b476341fb83b20e9c139822083f3076402482fb191e375c7a08f350fd609ec14d907b014e062c0c491011c6204d41298ec7067e0cac8a989ee839701ac0ec806901860344059814d04ba3cda0a6c1f90f46072c129814c839707640fd83a704fe1fac83887e7068a44da0a6c1f90f4605bc79c814d1f3a072a3d1c1d919fa33dc1d38273868a20ca0e5c1d91d82072c893804320f60a6c13d837b0fd63d046e28e2e83f307e412e827283f7375c0b88e9e83f305bc0a8825d039733f465e834d21ed05366718caa818701ac03480c3029a07e46e481fb1e260f6472d82ef01f200dc88d87770ef244143c2900b0396119c088811306521e8c6b6808d054a1fcc4118fdf075605540ac81a50a3216223d1ce5b03f63c4c01b911b0ef2402c0e584671d6e1ddc81881bf1c3641b4172807f1912016407582bd1b123a5427581991a12213a0e5c03722361de43ea816f02ea35b407581cb211a028c75b829b03aa41f20fdcdc905ca396c01b911b0eee44140fd8d6d02ea36343d18e1a9b1b03e41af8d8d074a1e9c0aa8e95034a03c409b8f2503a2174c09841fb806e446c3bb91051cb60b940fd87a31c36232c6c68e95074a1e9a3d1c03722361ddc88280f903423bfc20141fb81d600dc88d8777206203e4172816f0f4605c470d8e950342047c0e78f230aaa15647928f1f0baa451a0fcc14d018601ac0348f1905b607ec789834510063adc0fc82551e4d07e678c8f131b920b6c1a2803722361ddc81281f90455322e1fc806683f7030c035814d00d207ec78c480383aa42cc80782248f4703ac0b781511cf507ee16d825104be3adc79381d521661ddc81281f921f50536061806b00d205346758e5b04ba200c6b68f1304a6098475b8f271b9200fc0ea807f00b203e4195817508ce1e6c3d187a10ebe1f6444d8789080e07ec047861f0c46130c78d804d08b6122c7918f1f0e621914334480399d6097417280ef1cb6200c0cc81a11d2a322c70d480399d6094c75b8f1305ca03bc7398d891d063724275807f00b203e4401879b1a122282645cd89026a07240e8818919153aa62ea874e9d0705bc7ce8e7b9d2a05c46e44e7586260cda739cceb04a63adc0ea8f131c360d240df87af200e0894684c2dd1e5105360618ceb01863c64035806904ba3c4c1a28e5b1e5205340d182db00fe01640ea8225200e422c2798f2088cf03e4401414d84a63ada061c06b00d2030c233814c9a0f3a143248e7a9a0314148914c7d9d8231f415e4b358c921d8482947b5891212023d6c4f31b211e4627888a088cf42d43bb90250fce0d0416a81d920e609fc1f0c3a5036f0b941fa414d81860534034806b036e39cc6a4803505aa07643c8911b04f61ddc15090251c7e1f9c1a282511ce106de73981b707c21ddc3d643e185aa076481290730fce0f8413f41b79ce6119c71c80eb05aa07643da8e7107f20d143f387dd0fc2401c82a87cf0efe09ec0db911b053605bc01980a28f6b0b540ec87b5166a1ddc3be902520e61f3c3f390c104fd2cd685982511c7d1ed607582d503b205bc8468e3f215a42cc14d87790152028c3ea883f098601446d98e750f6a097c74147b58072188c0fd810f0871119e73984671ce20d143f390070efe1eb688d80371b65119e0758e7305aa43546f9813703a236cc01b911b0eee40943f383410262119638d85d30ea510ae01a84cb082b446c1f4d09f011d0d0e773878084430d0c6bf4151826e07220a6c0c300d60b540ec808100b201a4110811907d2068c2328d83006a446c3bb8779204a41cc3c2900b0fce414c13f827b0e1a0ea40a681510542023c3af8ec71bae130c2038605022614dc28d842b105e3d5c20a805308be19143178f5e88cb068c16a81d90102016417780851bae03e401b911b0eee1de481290730ebe402c3f3905304fe09ec302870d07520534089851b0f8e1b8c3f9877306a6200c15543e980d201ac061822107d2017c16a81d9010201646eb80f9006e446c3bb902511421d7c82984eb080e119c7ac904d1ec2159427f8f5c87d30b540ec83a70f2209fa1a1c3e91ba9088616a81d9044238c41d38b3504fe05bc3f5906d2166446c70280350685088616a910d0442404c1a68f4101f611941288ec688cb0b54809834d03b2020402c803921661ddc818902511421d7c08f905309d6101c2a784650c76448c7ac4343a11a34e2061c06b00d2030c1a18ccf0f6a02fc16a82611d061eb482986411d09322e3f1836f8baa0dbc3a747b581de1ed21a1c2e5068603bc0788cd71a06066486887de87170b941c543438686322c65e805f05ca0b5406784eb0fbe069468385051a123cc46804ea385ca0b540b78cab22ba341407c908d19b6010c19589f706f61e6c14d8115014614ec0288cfe9917068417290dd0fbd0d0e16a83431d52322c84e82531d463a2a76cc60d0c613b0670291011d813aa616a825d1d5204d47ce81d102de4274129805d05ca) (ReplayFast.packedGroup 6 0x1a3c3498fbd1a9120de2a788371ca23324166829f20c633167dc8279198a076411f8cc69ec3015c81e4e5181ee05d4720c1a102aa42ac08f48378a9e359441b8e871cba3904169829f03b244748678278906f00f441b4e419c9a09343694d65807a03dc88d87770efe1e048399031206a21cc08f80bd034237f46b2823f1ba239047dc8e629bfb3744731829f03b209e26e8ced305e6130c263829f1f0e396a6b2ce511da6130c2638f871c9533ce6e88d651996326c6798cb919ea339c03f817501f2068402b84f305b240826b2c03722361ddc8828dfd1aca394c70b817501f206840aa483781ee05d40d088369bfb018c83990011c5a0b6469a8fb91c523d846fe8417201f014c018500190ae40c483980f7023e02f405f81a11cda400413f86c903b218ec11d8e44a0031a3c3498fbd1ccd3ee60eb82a104f137466548d9d1ba2346c6e98dc71b5e015403e803509e60b640d0902a9f571bc4076813b1fe607427d4c6150e421be27b0cd351b3a388c6f8817508553d7e16682f1208209e27aec2cd03ae0a7413d4f5b89fa18fc2354f59898e0a8c82580909eaf040409944858a0a12124d5c50113553d361898f4987a60ce27a1c3bd05d20fd27a0c3bd1f950aee15d8f3d81d6029a79dc049014d3ce62d785fa9e6f17fc3134f358a2e15d429f4f338bfe41722fac5b30be93cc62d7874a9e5316bc2a54f1f8a5616822e6c5cd09753c66354874a9357107c24044619356134222bc45700461182789c05109ae106422c4f0390260cb277fc6f50c6d3bf62d485250a8d3b9e43b88a50c4a1b7429e4ee38a4a152a76ac21506793b0633f86309d4f083c19d4ea58e460dda751c5230a913a7e29185469d370c4c19d4e83916a1fca73ec44f0c6d39ee0f490889ce30a1c7db4db98c1a1a7a4dec5ad124926ce03c849a935722d442f496d8e4604a42b7492582c21682478c61120011646292859e860b0bf487042a7937a36e44d585d50b22224445b89b30f6623c403e80810da20bbc4b68e710ea20b940678305054e2492738c7111cf526f63a787111ce226f24c7c3cd0e9516466dc89ab0b22263c2f94e7b8eb626f2739c1c5019d39c63ad896c934303c40e449958f8a05ec0d785f68b2301fc04185bb0b9e174c4d089950a3a164271cc10f02f938ce3fd82a89c630ed43a5498f80fe020c2d385af134233dc4c74e2f8dce1a7a6ebc8230f7d375614386a09b930a1c1e04dc590c622426dcc75d12d9363618683ae9a13077c14949b98106020468149b38106020435886a9136626e4681c6010d3133f60d785fa99ef14642c74ce38e361d5a66bc05910a6413c803884f002243ea64ec08309f22282647c0e9019d32262d585a498ff01440524c7d897a130420c8f8e98eb1e1442649f781be034c06e8d7a93df103c46ec7d508d5232e282855d08ce16640e285dc90670b441fd83e28fdf00ec3f4c0dd22351f8e309869e8fb316cc0cb47d5a1da446a3d1cd910c923612333c5a70b62059c00f80a48a3f0124052451b82021ee2283c10102c9139e35d84e688cf16647bd442d8e361d42211c3470239052e046814b03710f9e083831502c90f161fd819d00cd0e2e1ca813286973cbc16a81d900aa020401b911d01ee1ddc3bc875f204a41cc80587e720a609fc386834906960d343029065075a0454413851b1179063e06e82d503b2063a1bdc62f08be16a42a3436f828e455217dc4170aca1fa215ec0d90082132c04842b98e6219a2139c61b22ad07ee30e86f883ef094470241bf8e8e1b320d6c5b70e95054638e874e829b108c21086f881872154234406b8b62137a021c0c3029a010c67580df1e4101a680790fa8087053406180431d2a038c7904043829a030c0218d6d01b23c82021c06900d6030c0a6825d1e26396c0598dc9035a0b941298eb703aa010c195815102de0624233879b206240940df82251c360d043f1415183aa3e7483d8e1b053605440df41ad84ba3c4c78c83451b9206b40b782531d6e07542338225204a1e6a0d6c25d1e263e74846907b1c363adc14d905f03aa010c195815183ee1f643d7414d8186053406f8e7d01860534035806902a20b9406f80b313ee1ddc6ee806d806e01b20a8c0c3029a037c06d8ea50186053406f80b301a201ac0ec8f5b1bba0e9c07c827f11ba1fac0b7903f20e2417c3f38e33068a05447a4414d818601a40a68ccf03f602cc0688db3035a31fc1298e3f0086012412e8f331ce107ee6a480d91cf906b671c80e31cf90536061806b00d206b40a641f98ba617ca0e5c5230a9506b60e581ad193a036468141ad85ca02cc12e81fb226607e412981ad01aa35fc3338d58835b354474d81ad1d1507ee12e82e503b202d405980d103f604d47ce825303a216cc0ca83cf07ea0d043f387dd0fca415441c827b0d8a36441508edc83f702cc8938ea7085a38bc6d081ad1e75072e05680b1016603440fd8cab039631d417282bd19b609cc67b89f70f363a8c233427398ea0af466d804301f2232c65e8d0503b2016487b838b069e0d2c1d2827f07ce1fac81f90710eca047c82986050a3e1554110c8bd111e16220fdc0d1016607ec12e827301c6088417280b31e92377412986671da909ce1728db91d36094c07c8e8b00860dec14d83c50a0d08860b880e31bb907ee0fd816f085a0624172805d019e))))) (q (q (q (ReplayFast.packedGroup 6 0xafc08d807f034203ec08f87af113a0d2c64782cb19ba0444304806d0ede03747b084f91bcd1dbe0318505191e0b9416589f71ba635ec6e3406d823e3eb43be806c8c13037c2768f608223337437a86f10dee04dc2b883410ade1414031883713ee046c15f81a101f6153c08f87a92046191c2c28d6f027618141a58d950a8e323c17282eb1f5a1df4805807f00ae118c2dd86eb06120dfc1ec80431fe6073c0b781891c821d2c46287ef006e044c08885190b12223c44a880d105a0cb41d581d70ec6182445e876f069e14ec78247ef9b9e1fbc6ec4cdd86821bdc37881370ade15c42828063106e27dc37a811b057e068407d854f023e1ea481186470b0a35bc09d8605069636542a387af113a402c82a903f19ba32ac6828d950de21bac7f981cf02de06243a588c5144e33fa323c15702de191a66ec0630a0a323c17282cb034201fc02b89f7027633746738d7b19e933760318505191e0bac16589f7027635f442780e519ca33b468686931eba1dec66e82591a1535f627c84ed1a19289e0228a2693ef0ba4067434b8a9e03ec0d0807f194205bc72083a507ea0b2c172834b13ed35ee34984f90d8935be7de8f871a971ab435049f7993635f44fb8f6109e635ea650c5d3039d0d2e08f8fad0efa0d2c6508c9f01ca352a1a5c9f71d2e35ba08dc2bf0dee1bc409b856f106e15c403185050276046c17580ce8237046c1d883b90c0a018c282834b1b4a37346fa4da58b96073c348c5ad03290d2e031850507e2323a08dc0570682181423186f10dd60c241fa8ff305960bac17282e90bae073c0b78ff11bea36540c4874b118a0d2c669811b1ca639146d78e6b1cca399c04081d901ee00dc3484cd380ae32946678cc919a6331c66680f70106076402286918a76102c88c434b89b63e1a08dc0dd00ae0d2c6d88db71b5a36cc6d5803b081602040ec911b0eee327408d875e8697037407b80370d2244743bc900b0696395c089853b1cbd0d2e06e80f70d2244743bb803700ae02040ec834b0a721d7c742840b1cf11a4601b8e4f1c92190e29d8da5223514e6040803701ee015c34886931c9639fc88e834f03b21ddc3bc875f2016044c29d85390c8537d66a18d451a22325c6a68d41203a0d2a302c1070776175c0b6433581ee03ec68842bf8dee1bc409b856f106e15c40318505057e0cd43028d351b9b0b9406746058de21bdc09b857100c615bc282813b191e0b9465c860501be38a26d2d07f0225181609b86f10dee15c4031856f0a0a323c17282eb1c1204ec65c8837006e38b41748e1705960c241bf83d91b3e18140e780f9030237c26cfc6f11fe5365e07c86049b2b17c40c581ce8c0b02040ec805922361ddc812875f20a6101c302863b0e1a190424083531c56205c24488d3081a388a19acd9d1a1e0b9464742bf8dee1bc409b856f106e15c403185050276033c16582eb05d20cd46cc8d0f1b36328c06e82bf0c8f3fcc0e742bf9b4e1414375830906fe0f640c081890316365407f82bf0e9503fe88d80ff0ef10afe01c803b1b2e0afc6cf40ff8102076402c911b0eee4094829863b0e1a191c32083531b4a205c46980ff0ec6101c20684810912367a19ac1370dee1bc42b785710a0a018c41b80cf05d20bac165813b07b237347f985d7039e3fc419a8de3820e05b219ac16f0de21bdc2b8830906fe37d40c48de3066937d664a8d33082234c219ac16f0de21bdc2b886eb03161d2c19a8e1f196e37bc01b8e9701f21de480581130a763864462c41700a2137405386b908bd0cd637886f70ae20c241bf8335006e10446f68e151c2603e474b8779118a1a3c3498fbd1c1d231682a900b1eba044c6fc853b057e3832208c03700aa44740ec87770ef241cc812900b20a61c341a988170ee6202c41284111e5e09fc840811101f20eb2208c0810d1e180c7de88c50d2637dc37180f908221d7a462cdf31c6a1b8c07c853902250cd637886f70ae2330c65a81d9197e13cc19a868f0d263ef465e43358de21bac37b86c5118a415413d8f5d053632cc7d1804f066a029c35b821a9bc7039406e8cbe9b9b1bc437b81370ae2018c2b785051b970fc40674cf38ec61de241bc6f70de204dc2b785710276153c1a080c701a203a407883f50bae0e941dc83bb06460c8467988371b96343c6998c951a7634f41668e9709e61ddc42b86c50d1e1a4c7de8d389b9736a401e8dcb1c3a32fc6fa829f02ea23526e5c03d00c636d465b8def02ea10ac46a8e190546105c8078dfa9b6b00f4166829f1b6a09f43f590a920da1e2c88d808d02ea32c26dac29f0d1e3ef46da8cc30d2632f26dac03d22361de43c288cd011a131c0ba8df29b53366c65182cd053e00d488d877720e63ee413c8d9703b208fc6cc48378a9e20dc6b7807d1b52372c6da8de7059a0a7c0d080fb023e3d843d484f920aa40846ee4da980fa36a46d68dcd034203ec1698d4a9b5301f4166829f1bc6329401a911b0eee1dfc3c09073206a21cc7dc8dfd1b5208fc6d54de3834203ec08f8f610f5213cc27690551bc6408613e868f1f7935be68c8d2f1a22349c04082cd034203ec6a5c4f31ec120de2a780f7106e352c6bb8d6f1a860b4c279807f03423d826a5c0f701020b346a581a1023e3d847d6877d1d2e327c80fc4f31941352e1668c971a96353401b911b09e61ddc42b86c5203b) (ReplayFast.packedGroup 6 0x3824716803505aa13cc0888e271ade2cd4712434b8de2093439a41f7874603a4068884501260e940fb85d30bae07340b7834f07c2384469d8e1d059e0d2a1f0c54f076303ec720434f82de0d3c01a83b107d6063a1d8c0350ae235bc39a825922361de43c2808f011a131c1518e04869f05bc02a83b103420d3c6b7857087630ec41f0807f109e42948389023031e34cc6988d3d069e414c6b786491a6d0ec627784f3076235bc6c343e1859a0b3c6af43b189da1eb21a7cd331a6234f469c82cd03b213cc349827f0d8a20e43f841f7908a15ba044c06d06821bdc378804301260c541d18323108a03fc1dd83b90dea02240e881cd01a203a40b781f70add0d2e01a829f03b202348488278857f12846a441f78bae15c439a8d6f04b209340fb8d451cce394c7228e6d1c7a0b54349909c83ef07dc16682cf1c8507de0fb8d431cba38ec72d80351eb107de15f803503ed0afe6a68d491a7e1a4c79741f7853e40ca044c3410dee1bc4021809306462114043406d86821bdc378804301260c541d18323108a03fc1dd83b107723eac37a86eb00da022464b8cb101d207240e8816f0b661d2c2a3856f0ae21cd446285cb049a35bc66940ff81e2025604381d081270fd47f980c703a1022603f8fab0de21bdc1d283b9010e07440e680d101d205bc64a8c9b1932327c02b81a1031e0b34814901f0f29021e2e9856e80db1bc47f98341008601b47d586f10dee07440e680c701a203c40b783f5074a0ee41d8831506460c841d188450112025407f8087197233bc0c7804120521e24047408781a20a7c1668093010e09e47dc878303b244140c78cb3047e32d207fc0d102de0d0406383f5074a0e8c044809501fe00cc029808f0f0641cc882818f197232cc1668fb8831f068407d815481ff031401884170ae1025665b81a101f605548148789011e00f4653408982de03240a480850986022467684c7099633ac67484190d2212e2044c09501120b3416c8cf4812b0a7c15090cd19b1022626180d10192021c13c827d002a001c347808d0f0644140ac81550b0a12840d084bd1979021e06880c50fda42a4814878b011a00cc0028041006205640aa85850342069465d8cc1082e3ed2036cfab00da367c0e881cd018a031c06880f102de0fd41d283b907760c8c1908cc919a2332c26384cb053e0b346678ccd198a106485480310f1600cc046406d8de23fcc0e881cd018e0344078816f07ea0e941dc83bb1992332c14f82cd0126424466240438dea1bc437b813b026e15bc2b8850500c620dc30289f700da175c6b780ff0086333c6528cc919aa00f416c8693010e182417582e5198e332c0ec80d7053e424c0484087898e3342021c13b026e1bdc378856f0ae220dc1a0860500da175c37a850500c627dc6b780ff031e0c242a781a101f6047c3d490552046191c0218007007a329c6578cab05b21a4c0fb808904f5010e0d080fb023e1ea43c280850a0a018c4fb834106fe021c15f8cab19d645747288095074a09dc1fa82eb00850afe0d080fb023e1ea4805878510b20d040fb8e5102ea0e94047809507ea02d406b82eb05ca339c66f82a104ee0d3c2538413191907de0d080fb023e1ea442c905500fa329c65782d90d2613e42538f610032035c13f83e11951021e282806313ee021c65584c71959021e07d81a100fa39440ba83a507ea0b2c17582e5010e339c67580d7093e3d82043c11f0f521e1482a807d010e02347b0829f093e33c2043c08701ae33c466f84a103b209ea0c7c50500c627dc65e8ca3198632dc658803d02ea32fc088c4f90d260b6406c84c7011e1e0c839883b094e12a40068019193a054c13f40ff8dea1bc437b81370ae20d042b7850500c620dc4fb806d0bae35bc09d803501a604440c782bf01fe0d2c0fb84c70822446a0fbc0351c4e36840ba88d5054207da208c78110e61de43c280d3006a023c0b78175039e369c2ef84f30a150d2e06980351b36386c0ba84c7082903fe06980350dea1bc437b85711ade03fc7108e1b09e6131c88d90bd0a1903fe06983410dee1bc42b785710a0a0c241bf83d901fe0bac1a540ff853e0b3406980350822369c07f8d988823034c01a817520650d2e37b86f10ade18142b883f5074a36d46d442bf868220dc0368111031e1bdc37881370ade15c428280630c0a175c06780d3006a141403189f7026e0c241bf83d905960bac17282bf1b3a38b47048d971c2d0afe6d18e1d1c2205d4208418f8dea1bc437b81370ae215bc282806313ee18142eb8d6f1be637dc6f78693057e0fd417582e51bda063c6f8411180da034c01a86f10dee04dc2b8856f106e0d041a58111098e13b488d87790f021e14439808f02de073c2ef850a8c131bdc37881370ade15c429cc0630237141406741118222034c01a86f50a0a018c4fb86050bae35bc2a78db31cb63a1416c911b0eee1dfc3c09073206a21cc29c83f5074a0c8408d8d6504a2400229cce5b05b2034c1728dd11ccd0d2e1a086f70de204dc2b78571106e01b408886f50a0a018c4fb86050bae35bc2318309194205bc15f83f505d60b9472e834b1b663a1402185391ccd0d2e7438e4d1cd21a4c0c742bf8a0a018c6e5411b9cb63ee471f41118a9e00d406980fb0342411408f406d8de21bdc09b85710ade1414031883713ee0d04302813b0a9e)) (q (ReplayFast.packedGroup 6 0xb8446083c30de21d42460c16100fe020c04082690cea1a2415386030d32230445f87fb112626742c6875b134d3326489891d0d6a130c3a380ad000602e403f807d0102140c25d84bd005e008c213841f0b3638cc6a180a7057603a40738e531c6e332488d877f206a101417b4e3380fe01f474382970526031c17480a7078635346a38d410de226b6324865f054d249e35a8926923f10bc48f499d80fa020448c898312d5265e0fa896a92a3020c4cb8f731349245603e808112a224544c1c1f50551260648e8745010601f404089ad0d5e1aac49189a903ea0aa43f987f91fbe21942688429085e26342a5893d80fe020c28a85250b1e267249dc1611e052476358891d0d66260248ec6b3123924de4dc81f51c66230248ec6b500fa020448e86a903ea260c1548e83137124d618d83748cf319e47c549138d5224f4358893b137222fc432808300fa1acc49a84d10d6a244c04088c10ff624dc31182a8926f1ac449d86a9127a26e445d88a70c021acc49a8625117e224c3a2807f010610a421789370a961454292858f12713f261ec8d3c822b14ec08a4fb981d2439a7dac60d0d5618ca044c0890d410f1601b83c49f570c541e583c291bb051c0984227853a089a3b0c8dd0ec133d60ec8cf48ad71c6c29585d70ad53c7e2eb8f1e9f0b10bc07f4f598b5e151a79fc3c7055a3f0a4f1ca03070e278a797c7230aca0de246ac03511a9166608485989e2317bc2884f0583aa0b6c112451f81ce147a781c5250b413ba630b80309d5b102c26284a48ba3070c73985d1025d3a1e0f28fc89d030b6c1a28e809d0b1c6c2b54435808e188c21a4e7f82a20fd273cc10120f139b63568619096a1a7a6fec5b307aa37f2645c19d191539ae7358bc90aee2fba735c5750af22f42734c1dd0475399e14382c29ccb0ac4728c0510145393e026848f00f535ee3248d7a9c9b16e40cb4e4983020292722c5d319c9390628c853c9c7b1f7487d4e358b36059a15ac3b30569384e1a08f429ac701f40418d628ecb156c7098e2c843f00f403e80f70336388c06a87870f0640fc3b288a1043e0472716c1a90ab6047a715cefd08b138a606d911a9c4f16ac2724df79bee259a711c1771c45389604081d90ec5388e06a808e9c431c8c1be4e1f82261e7c3db4e1d8546024270dc5c3113e1ec270cc3411d011db63b6850e9c2f07541124e1584ee3dda709c7b1113e171a708c1d911d9383e0fa83331c1b328c3154e0985aa414a702c01708dd37f635a874a9bf71c4439a4d9d8e3a36726efcddf216537de3ad89ae9beb21448278fad109e003c08f4df38de61bb42b84da18e0236826f8c2db21a9197632e86ed0cb137be2da8e9e9bdb004c2374ca98dfa32a26f3c4b70d3d376635d80a109d1374e0ea8d969ba3032c0148dc6882b068420a4dcf9a7205b26e6c25f0da125ce3ac875d12e5372e0fa862a9b8f1acc35484ba9b4b0e5c6d248dd8032001c46e4db78986117a6dac5ff0c4931d663a808e9b671ae43a54223a1661ddc11188a087331c5c1cc87369b63406c1964daf997e3cda6d5c83f086536a61d087389b4f1c5c39b4da58e2e1cea6d1c3cb0e9536861e98f849b3f16b43a54d9d80c2017c1f7831b06f9366e3be885121b211a26ccc69d0ca920ce0ce88329b2f0b3c47647618ec243ea6cac29905260c6c6c3c3cd078535f60ea8d7b85ba43ea1adc35b10d935be02480e700f535960118029005e3de42a4485b89da13142528433214e216a6a2c4d71a7f106425c4d3d8e3a1d422ccc59902d934ee1fb82f69a730f3c7c24d378b0e056a69ac1a101f60492698c0570352422a686c0e90302028a685c52d1a0b109c37c4cff8b363e1a67ac2d5045933c60828561026533be45b889099db31f47cc48e7916a2022310c80910261f1c47386210e6533a64f689cd021e2892673cfeb02f5339638c874e99bf148c66ec7230df1336638b83970e6d335630086248db31b6436d883699a70e4c7a64cd190ca22aa667c3190679333621e844d0061332e00f9102998f01440554cc59dc23bc43498efa99871804660c627197f3c0c4564cbd88521522034c069223532ee03c826e99730d1c7564cb78c261a9a65ac7190ea132ce1ec87509963209c1d64caf885e32b641e8cab90fa14f2654c6b10e95329e2508f72994b189c651c8a9101d3286185832e993f1c7c87e4c9b8b5e3a7a64bc4f90d8e22748454c95993a419a646c6010c4d2cd6250858893df180413b88c589421a6241bc53f065e1fc6409887e8fdf14747be47ed8b761d4a3b7c3a10edd1f5645486248f6b09dc0a78e608f5b13d44f7478b806a446c84f88cc8f13174c2fc476f8e2a1cda35ec051014d1a460f581ed0df1191e37c81ed078d182620b87b4893f1924236441581f63d82209c08309ee2282208c5e10b8d0fae07582b1014d0f861de8164876303c4067434b85c20ab40fbc1df0521063e025807a822314ac49240ff8c0218a204ac4c7098a3482049c7d508d1022635386ad097101b60748d2680870d0437b86f10086024c191884500da022404a807f00aa1bdc3788093062a0e8c191884501fe0ee41d286f501a203a41a581f70ade174c2eb81cd02de04447148ee91e7e3c440d080fb031e0b540ec87b720521e5481390710d7a414a088c54f076204421a7c035098e023a088ce171a6a) (q (ReplayFast.packedGroup 6 0x13c4208493d859e443a49dc4f311d524de3578e66807f00fc70e492580b23892491c1a51a6d247637f8cde8beb070c2fa449f89fa127a48dc0d9222d245617283b08ccf16cc3334423834e108a46cc6b30da910ae06c842a91af038c46c48cd81c2235a45fc5a912751fe62768eac8f4703ac7324659807a388a2f5c5b91bb104462d68110899f034c46644958c920a9a242c6ab1b710ad617482b485530b9c7c1401d8d52007208dc6ef0ea1025e027821a803b025c03f807d0106046c6a480811ada007435a82a9019a0a541de87548553007404b811b0bd6244c1548485092a01f404080831ada1ad474386b100fe35243a280c5018e0a4c14a802103be0ef43fc8d59117e0c1c4cb8e73099d17ae35a807f00fa020c6a480811ada00bc7a08754890b025c08d801d090a01f404b80810106046c6b686b500fe352400e8745018e0a4c14a802b077a059c2cf86ef0ea51216041807d00fe35243a284851b0a125401684210b3e059a24ac07d0106121424a8d848b3b0a4c17086d2892b018c03e8081010635b424a90e50da5125633a868b0901121603e8081010635b435a8e8708c6358c041807d0f460a9c33a865c86571a2c6c7411b92261ad404b891d098601f404086b10656032408d84bb005e008c20c841f0436354c32c807709290cae3588913003a1ad404b891d09861d1405680130022000c03e8081090a16742f585011aee35ac1958d53122a326488d8777109640947ad8d7b1aea090c6af432b80fa02046bb891b0656326248dc0ad0026000c03e8081223619643bb868b10963d6c6ba45eb812e020403e874512262474261801d0d6a12142ce8dd10d6212ec0178023019e086c6a982ff0cb21a2c369459d80fe01f4743859d019a14041498295005e07b425f81610b4235046a68d470dde26b22cec4bd097600bc2128925052d12162428913012e007403e80811ae62474261859d004612ec2808d6b0bd63264025891a8b3b025c03e80811226007435a8d73123a130c2ce85011ad617ac64c89151237354c195c8c11ace0cac68c491584b6094c36948c184ba098c36945eb815a000c2f5911a8b3b01f4040807f1a861ac44898745097a12ec2ce802f0832107c10d8d691aa6196424a868b00f235d43118d190a9633a232cc97d03ea246a2f5c013017601f40408777109611a42a98d70890b244c00e86b5090a24742618293052a00bc25f85e78e8a1d3c3aa86ef077a1682242c2e90ea90f163248760812f244c00e8485078a1d1407485f701ce03ac06382a90d6a2474261808300fa020435885eb012e179c7928f211d2a17a449189371351179e35880c705521d147438293052a00bc0ef87f9117e133e041807d123a217c26787f30d62020432c85e71246260c4d448bf80fe020c0408fdf116a26e434c899f0dba163a2f5c0ad0006020c04080ab00420a4c7928ceb1e423a541ad88d8878b0aa435a891d0e8e1d1435884c3014e0124054816f015a000c05b807f010602041e28f251cb633ac0c08e9522361df43e785eb03710f1626180a700423a1c1498297019a0ba417084c30152029c024804f078a008c35e808300fa020436989150a9619d437b82a70786180c0c088c10d3217dc45f88651126133c2f3893c878b05bc03f80831c7e3af466d8dbf1d8e06041e28e8a922b020c03e80810cea1a2c15384810c06245423086988ff305842d144859226007448e84c30e8a121406480e7097a12ec01780230832109420f86b50236152c489891d098602ac358821b0ff1121648e84c30e8a1ad435e80a9014e00840118049009e121425f84bb019a140414987f8924f1d1c3a28161123f168437b83c68ff324743a2807f01021ac43fc89151c763aec75c81810bee3a242f489a9085e263248ac49512fa07d448f44958d1612523fcc07f010601f404084d11cae217c433816110461fec3658914855324743a2808300fa020449386b1136a07d415487f30ff23f7c43284d1085210bc4c882bb1302152c291852512a11b2e03f80811b1912160118ee3097d0aee3a285f28237031c0648293005e12ea00ec913123a1d1403f808300fa02042dd801d124e1ac44da81f505521fcc3fc8fdf10ca163426889a5085210bc7718990803b244c48e84c3000602dc03f808300fa020435a8cc9090a396c6b6801d009e029c15d80ab1a1a039c787816f1a0d0076041808100fa35b4358891d0d6a130c75b899d0d9603ac15d8f270d7a00740248f1b0c4625f424a82ff0235267635a899c9a0f3a548508cea933b020c0408f0f00fa35b405680b7133a03a40738f211d2a33ac8848f22933b02040418eb700fa35b403f8e5b123a130c0568003016e02a4053816f0302012474a8ceb1bbe1d7403344859992244c2dd86b51d0e12140638293052a008401781df060e196606486b100fe020c03e86591ac635246ac83bd132e03b413486750d160a9c24087a28cb30324358891d098601fc04180e70156230472582690cea1a2c15384811a0d121648986b51d0e33244ce848500fa020c7438d630d960b846c78d910526190401381ed054e43942828658890b358c24286d2932f020c03e8d831af235441fd89971231121603e80830cea1a2c15387a300c61214282856313ee1d424cece870d6216ec48e84c30e8e02a405380210092013c14b829305d2) (ReplayFast.packedGroup 6 0x416638a8d5e865f0cbc2d58cda98431d6c61049db821e2adc5598a9b1556354c38486030616276a33ec67d1bf5412e2ff870d20830c2c80d8d589fcb180c718c30b0e1a1f1a66dc7550e9e1bbc3728e310b41334618386d4997f17cc7334c4d86160cb2624c6810da930de2bd8a6e98631bd47e14c278e420de25a9cb6d14e62b42587c307019d2a2e1e78161209529fe3008a8e94fb026c0ca4a7b9d0e24d252bc72d0c4d19c6338873a94ab0c1c87a4a478542340a522c6730d990cbe7638ce51c762c3c826832f148e291453f8a7d14aa298453d8a4d03ea180c5e0880f1152189c3318d911501291e763904d065e38ec6728a4714ae2b146138c4d16b231245e781f5011617fc5e0880f11521ecc31382ab0cc2410252bce3b14ae2f2c5548b3d03ea0c2c5a9880f065a0dfc1c1873917a1295e71d875b14ae2a2c0fa8b53101e2f047f28b5a97830c2c1c0832c96a718044548a8fa03a189a545cfe5158d29ce185838103ea0cb252bcfe51895291e826832f15e61d6c7f28b18865f3b1c5878e3b19ca0cbc5a98bc114e6291c5478a57151629a421781f50bfe0c2c1c08bf7997e18a25e0ce3b161e2f04618860117ee10bc835874f0e061c4438d8a59150a0c2c28b882e98632c3c7f28a8c97ef364453a4bc18eb6299c5208a5394be417c5294b53961e292c3ad8fe514a12c3e2d683cf1b050cbe6728ec7093a2c3c1978b5317822ad45f98bf7085e07d404585ff16d71344668862896a7127471d8bf1021e1d748338b53085e30c4045905909a2169c4308b6b101a3562618cfe515ad2d4e71d8ce516a630dc61d8c310616356438685ff19b6169c40986e321f2145483250679fca31c25f8c72517e21d6c7448bc1156a169c831c42f011641625f8c75b17e50cbe7638b0f021e38ec78d849d17e2418c1978a9d085e41ac407887b0a821b8428b856b066207d45554a9d9b222f0a197ce3b1e36419c217906b101e21ec2a086e10a2e15ac1978331070207d454e506b915241aa833c6011c76339483381f51b2241d65aa8fe118720c2c1c0870d065a20243e385171ffa30b2833cfe5158141961da85a0a0c712747638e3b161e2fc48318d9117e9418e24e8ce51c763b1c5878bf120ae418c0458fe5164f043c8298c6f16de3e54301870d061632842d38b26a0c7364456950579b2230d2813c7111fb12fc60878ce50eb6409c2d38b2b0c022efc217905901162acc54d86631aa6328c66a4bbf977e2cec55386631aa607d46524b2b821e2d145588bbd17e20c2c3848d530116180c593c80910221f1c3e19056961f339424e9063152f2c3c54b8b27165610bc04585ff09a2218445386250cc2198c6fd8b2ea0c7339424e906120c6419421790670116134443088a720d7407466a50679fca2a62832cfe51621418e7f28b28a0c31d6c5788afb152a2bf4045842f0cc613446688cd48157013c055505f83ea0c2c82ec383197e3e1282dc30b07060cb2682c4251a09416608784d110c2219c43c87c50a82415e71c851502921682829cb6f07022fd262ac5770af63152826c6810d99412e2d086e90e95410617786d488c32a645948461162140f6390893488c3022c21784611a0540ee2138419206f1a0431850338c6e18cc33f8458a05f1d643ad8a649f2b043c3ae8c6b16da180c386830b0702328440487c70a2e3e543a75027821e1d643ad8b4317d60c2c3848d530c0620243e3851722562f52810c8ab115a204c43e901fa03e0cc2686c3871a19407e3708540a03b1984366454390fa150a744ce891a6f1d6469b500195121d745354feb8bda13327f0cbc30eba30ca7d0c64106a13e0e28f82c89e4f182c33686329e4b0c0c36a4f23885e3f12790c31b1f513c6e20f850109752a0e2bb8a829baf38e46eb86ca9e1f1c6c37c4f07836a28d2781c71f0cbd3b1e18186d09d7b059c0648ebb805a130275ccceb1a753ade2d885f29d5b1c547ee4e959d2a1d643ad8b4317aa2fb45f5830b0a2e180c6b44e959d12377c3ae8c6118d62db428c8603061635a26efcbe717f22fbc5ee8b4b0a32377a745c30b1fad3a265fd875d18d9399e7338e838eb21d6c57c4e67964a1d745804e65965e1d6c57f4e538fe214f2065c38707062d12014c02901961302725c427098138ee1f78e3a9c7f0c143684e3b8e3a1d5a719c1e92251389643e88aa9c471c6432f4e1d885218c26f4c3771bcb04040b34ddf9ee60c2c3018fd69bb323844058877065e1b8429f4dd19a1613026dfc20b0c7136ee2bc8c089b7300c41918d9b8a5e1be26c8c7110e9d361628c8cf71fc214f26c1cd710e9d35e608789c49ae703947d049a9827a234450389c5135228326b8c6e50e95051646e81449ad736340f490809ad322f445d86988cef197c32b867708fd358e377874e9abf0dfc39b4d59870232826a9c3831941354622982170c6d34ee623875b179134de3ad8bec9a1b0e0c5a44d07836a05e24d4c10f135133ae3ae875917a133a6340863899bf0794173829899b71c443a94cc98af615d460a4c998d0218ca510c579144126d634588d8935b1bf43a549a99b7637942f48de8934b15ec2ba8b1e933f15ec585437b80a60dea0a5c0d50295267606f8f06822b011408a499781be3c424c8c0df1b3526361688d3a90b7102c42d49818a5625b24bec0e505ed254606d81b88823)))) (q (q (ReplayFast.packedGroup 6 0xf3c0ca8d5b0f5600840534fa187060e1c4f94f9596da0e045f74b5f8e0e1c245af4e0786360fbc38e8e0706f93e3606685dc9e7f044c80681b89dcf1ac481b4ee38b6e1532768c1491ef930c63188c310c713b3e1c1838716853b3637e86b71a713b2618d83ef07853af618d83ef07813ad6341873a9d63106425f4e95805237046c889271d113a3635a898e9d17328c79b49279b22249a655c5a91dc52656227854a924f00a46e08927132a12fc3a786f1083210940148e031955358e51c875d142933065678be714e62d9a5a9cb5317dd32ae25f802d02ce28d420c8425005e33046ad49959cce358c4938cab00521acc37f85b50e96263c4d48e85093a38ec0868601074a26543ae8f8d03ea2efc447874f1ee61c6c5ee49958d662fbc568899516d93a16630875d17cd32ae0148cab1b82399a703ce870781356e1e38fc1078532ae49380291956356c25f8425083237048178e038b6e152a6efc75b1b7b1d645064d5b8052356c3598cab0dfe34e48174cab946a249c65584bf005a05bc25e8167083210940178029019a0a4c3a786f1078e33063a4854a995700a46ad80290b6a1acc65586010dfe339471d898f0eb61d645f58aaf1686198c0fa830b07063302655c16f124e00a46de84bf005a109c20c816719561ad41e68dc10e9e1b443788f3f0c6e156a6e0c5af0be532ae6de84bf005a05bc25e8167005e0334149874f13521bc41e38749195536f60148d5b1b0726a42ad4d5b8b6a17ca5dfc8a7177e18a2674c75d1511336e35881f119d132fe30882010c6529fe358860b0cda18c2493c9a90052249c2d486b319b5249e01488bf0b52249c2f99001005214942d48d5b0c0229fc4938cbf093a36f45e18d83156d36f601485250b5217cc6ad860114fe249c65f849d0eba2b446198d8383ea022c5df8b6a9ab700a42d489270be604326abc71f0df129361ca8a4c995717cc2ad4927805216a42f98a7f19561d6c2ad875919ca38ec5578beb124e2d0a655c0290b5232fa5dfc4290a9529fe35a80290b521bfc4c7483d8b521494029854a865f1ac481d402980520cbc41e8d9118a120f619780290ee71d6c5e7432f9b2200a45df8a7f17a226a40148e3b167a0c2c6728bcd0c060e0c1978bcb0cc61c245e3849d0e9e1d5438d83d9178a147441e86e30f8e224c3b988df0b120d4c2aa873294ff26a45df8029065e32aa4cac1f5132a29fa655ce3b093a1d3c37887030e361d6c6218c4b16b630fc300830b0702147441e86e3117a224c40988bb0b1e0cb4681814903ea09c47db8ac6980b0c0c1644bbf923e00a66c88bbf1d6e00a25dfc32f097a12fc066874f005e00b43788a3505262efc01442bb861636c2014ce8900523adc15d4bf199aa32ac45542bb865e00a425e84bf019a00bc0168a3505260aea5dfc5f30e9216cc0b383c6965710bc82f4ad38a2e314a15dc2bb0e9e1bc45698167078e2c9e3a485f295a70f3c2d98d82946b1ad47634029805226a6358904c8053364401448dd86fe19847c54029a25600a2086cc690eba2fd2014ce67065e043410f80290d6638ec67280c90e9e1b4436686e51a721a2c12f8261039e23744d4875b0eba3e5454440298982106401786b300521d543a783f10de21b9414980cf1a723af436883c701d61d24274421f8d663b1a086ce3b19ca0cbc24e84bd097e03343a78d91005e1bc4381871b1cce04343a386b505260f1c0a48a350c02087c5698ddf0eba31845b685191d1633da569c7590eb615dc5ea421f843e377c7f0875d085e3614630421f8eb21d6c5ef821f177528d62ad8c690eba377a2adc7590eb62fa210fc42f1b0904361978ce51c7612f46c8874f0e061c6c73384bf005a04cc066802f04761064203802309d603247de849d0da21b342ad8e95010209c4181821b014e1a2c12f82610286074451a814315a607d40868eb11c0e37046ad8e8d085e016410f4ad393b21d644ee4a359992286a2adce3b0e9e1c6c0998d9104be09840a18a350eb228ea086cdbd1d6a3b3c7648d571c063b34768810d05b203640d4855b1ec1291e43188b71f0a291c2684a9d913a214a54bc6750ca9294e2178c04949f10bc7734a4d846e40f2433c0790931118607480a2865f0cbc35a86b10d6611846728e3b1b22179c4338a4d13b62a02433cce5123e276c6278b5b18522b1c6258bd103ea022c5e0880f1152219c3308f3693b71d6c5548bcb179a2cf4493c1f50cc60c2c1c18dae923f2c643ad8af290cf1ecc15582ef0da5118619786b30d621ad43a2849d19ca36442f3846110ce423c5f88c3b18e2418c56b4867952e293a230c32f0d66179c6c88e3b0d621184433891f124e2a3453a8a5914d607d47c2899599462f02493c75b14a6299a48fc6b5123e179c524491f8d6a1d6c2f38a4090cf36442f3869594a21d6c52545e78bce249a230c32f0e8a1d541ec86b31b2238ec6728f1b0d621ad424e84610d2a219c48f860103ea418c83a8a9c923f415c5fa808b164d219e087875b165618048318bbe8d2b043c4338ad315822a8456a8ab70c0210bc1858d590e1a0e044078809115222dc40a8cd51f421a52433c75b13b614ac742446199ca1acc35886b50e8e1d1483390611cce2c445948461011610bc13884d1123e219c0a48994a0cf418454c506584e2340a82fc10f204203fa2a1c5431155) (ReplayFast.packedGroup 6 0x18045ef81f50a320aec8698a0c85772d0c6648709057530c63ad8aae9603291c2f188c1022213345804b53a12e142a580c3150e023f6c1e78e890eb6180469c8bdf186243a428c842f0e561894451833d1fbe3b447e14a47899a3f6c69d45e391821c6c3a884cd1fb631b46238ad107de2fbc5b685e3164a07d45a99095101e19844548f85222e30ca2f1c4cd1fb631b462388c10222318456883cf0e0234e461884a1085e178c0a48cf7111e22444538a468bc70c547e1833c899b1d64266842d118113367ed91151fb623040888ceb099a3a143ae851907de2c045fd8b4b03ea0c2c3008a150bc632345d988a30f8e1c345fc867308f2219a2f1c5190cc2447c2f19117178612843ba8f84a23f44645e1911d885e3e147128e40a233198488bc6b30d9913363ac84cca22b1d7455b45ed8bb61d3a266c3150e0204447ed83cf1d121d747428d390a322f0c6c284a1085e178c2f684cd0b11426e69c8c2ea0cb03941698ffa9ee70dfc7a44db186160e0c3e38cad0c42237c19686230e652d7e18583831b6129f6873888e91833f6c4608a7d1d1234ec7338601214233247b9875b16be2abc5ea8b4303ea145c15d4f7398b2145c735cb6d21ee2d4a53ec8c11fb605746758e890eb21d74733860117ba39ac28b8a7d17ce42845a5830b21ce3dcc447849d0942426c7f0814920c929f628b83cf02c229f47648bc3169610bc18591018e1e32b2832cd390dd61acc2dc83cf1ab6008401784df0d9a1a2c22e4fab860e1b4a675cfdb19d529f669c86eb051305842d69065079e3f0c1e38d5b1d0e07b453e828891833f6c1e78701062a23047d58d391a7644043ad8a3922270e6c7a4510197da2f5473590e8945715dc5154fab91820c543808fdb079e33ac3ac875d1a722f9c5ee8bfb178639ac6c24d398d6634e2460c315079e1c047ed81610b5a3eac7e183c71ab61e4c7438027222614548808e890e961acc2f38c310bb227dc460830704d219843458c1119b634ea880d1130a2a3f6c1e78161062a3f0c3c98d5b004e0f1c7438fab0b5a1c043a586b30bce17644fb88c1060e09a4330868b18223a248808ceaa22705847d583150e020f3c323874d137944463f88540a21f3e5407f510d8e4e2022885c4a11ee5442643e8e40a20f328c07f510383ea237618586010a2e1c3c371882f102622a419688dd1919371671280fe899b37142664f738e1e14747b947758eea228a880c75d19b62e8a82fc795110e170a80dc3cf0056417a5e0c1f506161474387901b178143f64518c8ca1ef1c3c87ac30b203543a65ef8d851775439e185870f11793f5e0a481909ee73f5c7b950e18bfe234a860c6b321f142ee30086968c8f191c6ad50959782328c646507583ea330a346c68d1f1541ae2218ee2a0cb176425785a297ef140c2ee4535805e14d25b2c5411c4a3352566cb65159a0e040fa8bf6969b07d46264b038cc237ea55ccab9169a29cc5815061873a1ce26c2c4a1085e39046c2887b029222dc83283c69fd716dc2a6833d00a6107422d48c98d1a2322766cd5b078e00ac7664f959fbe228a767c14d22453b3601785350d213b062178e411c4a18aa66dc42f17e105761e7867d02ba0c5483a4c319fc229fe3ad8bba906f0c2c28c8836935f1c2c28b8cac92cf140c25e48e5a0162132393cfdf0b1518c68568051032911361f78fe882bb05742d683cf195110f628184ba82bb057473343238b761d3a190c6b11d8105760ae8e850eb21d6c5ef415d9d9a41fc21e90a102ba1d7483583cf19d63f8474489731696146433f832109420c2c0a48f7d1122218c19184291fd63612191c6b114fe18c43868bf882bb42845b6830b135e41ac1e78f950d6219fc190814902ba42ec447880d065a07c466d86330c223332190c67f0d62425461883210646333221ec8e50e5e1c9c83f87591d12428476690e10a321d6c1e78b4312ce2abc5dd86b10cfe0c2c25086310852113421e90c120c208042fe863291cb41fc74490a11d9a438428c875b0eb20f3c5a18ecf17761ac433f830b0e121284318842911c943863ad875920d62f22318cc310c6205242fe90dd9fae3df2869c1291c0d43463f6858aa19f1ac479350cd8d6218e283fd07f0eba1d645d9507fa0fe306a860c7c7117a202442f88bb065a13441508698a0ff1d6c5d548e5879e39046c2887b10fe21f40a488631026239483f84d1065a1ccc04281f10cc206543a28632a17730cc6dd8c611efa31b2856c191032a03a40534e2182523882855c5191ef942a6010802f08b142861f78d3ca12b41fc7e18632a1271a0410886388223175c088443f887e18da848c3871679423e2bd8a1aa10b2be41c28ae286a30c2c3848350a0ff1bd43088d5a9b77318428c8c46933f2c1c4cf8b0493c7278c50e49dfa0fe277c4f0838513e12b7658c8af3070a2b72664cecf1f2930466088cc91b76303a144c02703de0a240674c11981a306c2bb8c10a10711fc32e507f9f42400450a40298052137a3d5c5b70f561af40ca507d897a41de2818d90a0eb083c19e506b879e16dc654506793d615e44f450638af22862830c3cf207a00c482fc15d1ab5415e1e78ec902ba0f3c0978e06a09b03242ee4a7b87de1c7470383c1026e29ea81ec321064600c281dc1c1032e039c09f50378e121c1c59f5001870e0e044fc4fc18b6e)) (q (ReplayFast.packedGroup 6 0x7fc12c8f590dde3de47f5806309310aee4708732805300a408882bb0dee0c5418d89410eb62f3c226862092830aec18d83150dd60c24014860112821d6c69c896112de261c28c89a315362cec0fa911c930f2ab45a08bb903ea41724b7caf715b22bc428c8709195d258608886f70899250630082bb062a1bdc01481110eb611344b042bb8052057415d85d1130e25043ad862195fe2f9455a8b4903ea343418585190e120cb440886212211250615d875b0ba205744a08a95155a2a6c28c89a2928317440ae8111079e256428c8d85125e268c4a0896f1675268e3008db0925f2bc4497896e92b32bdc5a08959070626661859074930f00a44c387728ba3044480d83cf0b66381c38e8d9d1c76426c2e885fa930f00a40ae82bb0c021d6c4b0496f9a721acc372909b19d9258608885b315e62f1c55481f51ffa2f14383851d16be2cf482b894b838617ea15dc75b05750e7e33a894a8577044415d815d073e25848898a1292c304441e7870102ba25846c287011a72444c50249619a722ee4217895917e23ff446e495992c21984331894b17c50e7e3808d39178e2f3c4ac8bb5167a1c247b9839f11c21ccc3308663179a252e6728cb50baa1b4c1f88b0e873f12841e7888d1172340c138839f078e2f140a487ee925301e40a3492196020cda46ec5190a2e2f4a15dc11107de119415d40298052248446e4917885e301a46ec6eb1a720c6c18a86f106121bdc08885b3089a24a44b788dd03f2245a46ecad71876319c5b98bfb085e237248bc601129614644c38acb1582245c55049878a3218040fa86dd085e2d545e18ee9185925be5888b2f15d22c8c21786010a3232b4387870d163e3914596492982222c647f989289297314c28b896e925330fc5638c5116b62f44621851d218124863788fdc922f10bc88048dd94e61fc4720444d8b9e26f2014c44d00511b862d985fa8dbb3714720444d82220e7e2e985b30be500a61e780290e221c741cf844d0bce1b744948c3f158e31445e890c116b51b76388839f089a0f3c36e88dd0dc2444c51f46e1879e36148898711143d1b7638886e0889b1c74388815d17ce319c6218acf18a62d9c30085171dd211321cfc6e51a7100a608885b3079e00a41cf86dd0bce245c4908a7b125324a456b8bfb18762dcc2178e5314e524a63008d8517862b046168ee916a9248608883cf0b6630fc5638c5117a218047748a7b16b5245e014839f0dba179c0ae8111079e1b8446e87011d9a052484d8917085e268a48bc5b3130e266246ecb111b0a3992370cb19222628a236ec15d18ce310c5678c53185e180428b842f0a7a21ec454862903ea1136591911314650e7e0ae8111079e1bec2268ecd02923f6484d86dd073e1b8446e85190a3a302246ec39f064e0f3c7ec815d0df63b340a4844d11ba26fc1e78d850e9e16ec2c5888f101a2ae246ec8dd158a2d644a5880891bb24a4447880d11ba2b0c5398b5691bb18048738b4e8dc31b842d988dd122e266246ecbb5179e2cf45e28f7d0c0229f21cfc39f11ba146428e9061162523761e78fd902ba1bec766814911ba24844dfca53134714f443a894b9fbe24a6191858a92430f3c7ec815d0df63b340a4844d1b0a1d3c2dd858b111e20348308ab891bb3f648308b048dc3146428e8bc4873f1b8446e8aff073e284a46ec3cf1b0a334a370cfd917491b76088909b1fb20574226894b11ba302c49489210dba1b8428b8acd16ba2b241c081f50c8d248629e887b115226fc4d1892103ea03fa4dfc5b313331d3c4aec5d5151523765f28bc7155a07d446e494b82ba41845868b2116362c5428b8b0319b524a62178bfe805305744ae8cc10bce34e4380873f19de00a47358111213633b44df892912962664860c6011dd133b63a785d5019e026c676509b87e21d42774c70f21ea29ca014c1111982179c69c87010e7e33bc2d98bd117f62f743008e6b16961c3c18590e7195a223c21480289cd704441e785b314f533be5858ceb8d161b32660c4c302ba04442d983cf18ce310c62986010a2e426c3808b2312de29ee82b8a7b0bf525be5b390f71981257608883cf0b66430248bc91712de2504881895c91bb2d0446e8bd296b32d645398bce99a741845784a8b9ce617ea2f3c5190a3a30fa15dccd320ad057608885b30b9e179c54541118222057415d8fdb0ab631a261eccef1ef90aee3ac82ba8bc715e461e42bb8bc6044615d86f7022225ce2db85468c8f441c19642bb9fb63a24088864719d625cc7ed86011cd61d6c55781f51fe21d6c5ef90a117aa147415d4e6b8222191c67589731fb63fc4630860118b2428428e8e6a9bef1c7c37c86151dd136c63848db099d704447ed8e670b6e25cc7ed83cf067a37dc67549738eb225ca69dc8730fa525ce0888ff121423f6c4b98d3b1d12434c08886ff1fb618043ae8d3917ba2d2c7f0830b2215434e7ed8e669da32f9c1c08b669a7704447ed8e850c8f05841e783c30dfe149445f874d0c8d25ce0888fdb079e0cf42db897319d708340ff8c319ef2151a580c1ff041a00c232dc721046e1854239865a80531acc01484df148f16ec24e858889d31acc2744543885e150c7c248c18a5a3ea2088c11102ba156c08885e382ba3f6c08644cda0123cda088c5e3099a30c42668b01148e178c46081111fb60f3c744875b1cce) (q (ReplayFast.packedGroup 6 0x1adc31c4e75872239d28acc34522b1456e38086f8a2b30b6c1154b038dde2c0a7b6c64522413986040807f1cc13da627e83c49ecf067407187989e171a047da4f098b6a1532780cf011e123d9c3248f6c9e033da4780863f1e153da632286411ed1023601a808ca2af03ec08f51518d220a428a6c5030b3634fa8a4c5031a7d42e63488fca85e342e41785145881e13d4235513f820a04ca89ec08b13b944d600f9134a2770c441d651378cea1b4a6a1c08100fe350a316c62d22113fbe1698fee9ebf075c14e8f5ea26b00b422d5133859a0bda67ec5af19f937e66ff83451bf144c6424878ca193038c864512f820204ba896c0ed03a1449e280841f224544963208d7d0fca22cc332512199ae11ac88fc013223b00644765113883210f254eca9d0d853fce3558ff29c7b13fc3644925924a38f2887c5a70b9e168256dd10f16760e1c56d510f870a0e0c5784ca1821e328287fc05321fe086a885c4ed0a194426029821a9d4f0e6c75351079cd60fd2881cb3d067144061e5833ca1f316ec6e044278de616842d28427087943de28184b8a1eb3de42a550e98a5e15c2862c053199d2cbe2eb8b2ea1832dc45fc83811659424e02a902aa123193c304508f81ca0bcc2868873100d42161a487e6a10706a42aa8c30a0c7121c329874ea0c313ec0d9505d89de15640d9505789ea103c234503b81f206640ab41ed852a0a440f6869e8bcb17940cf8950a073040471a4643806e190a819c409203714ec2194ff58d5e1a14306820b0c653fce30686a09fd70dfc39c4fdd80c6017424c47ed87b21fb27ecc67b0cb93f563098a9a932313f40ea89909f8311241904fa1861a1f1a6e4c3cd1b9125f6169897c927b0d2449e4f998d521a82735c6751cd52b0e0508ac29eeb0f4c19f4f738b6217ea4dfc5ad137d196e33d865a9aa31aec6a84e7d8d6e39f249bc3cd126d00fe06b803e82bf16b40af4ced879633b2111c0590445325e0418c969beb015c81c44e380ae37d2270c4e30e8a1382782c3451e092636168908b206a26324c8c6491faa35ea467c19b1861024e4c88fad119e005c0028092882b01fc20a404b80963fd27abcd9b02213d2e181820704dd17de2d385f69e77185423f433787a2081c19b4f17821e422278ac3d10e9532663588c989e1b12bc2cf45f78b9e17da766c0790252050a5a0c12b0ae22b4c2b74ae195c22d0457b4eb3824e0de25a0c38316812b861c3838515c1114e3588453212539ae17f86d29ca7039c0534e4599924212706c6390c66183c22c495992b22b72703c6b108aa424a6eac5190a8126b61ea86b10b7226b263ec61118f9371616382c905fa0a626d8c277054936765d28577174d36067628d8105423c5a6cdc3cf14f9361622085270a95359e38f8d9a98fb1ac463e4cdd9e1a3acc1518d66956b2c8466e46218cba18843c7415f82be2ad266ec52b19b934e63109082865f0cbc25d4d0d85c20a42677c2770755246e020891a99db0c5419c4cd382024552667c419006133065c4857b170531f6010802f2065314e08f800f114130c607b811e98171a4c13d4bff884a12e25e9c12f06f12ee60c0814695a7141424043739eea0dca55cc5ad0a66057c55c843d0b492ae62d68ab90b4212ec0af8fa48bcf179c5698c4296bb1c8459086f89437418c50d4b5986f22d5e08286f8933f2bfc1c3899e969f1c8c6cd4b3d862e0c640184b21863a2c82597c52b15712c8618f80309637423c50b4b15999e0cf418b80309347268c50a4b0f8e4614bc18f86f8961b16dc618419582da0652582c12912da15cc296848096071bdc1ba4aff97662e942bd8baa959b16cc87c4ac98d5e1d2a562c1c1019d2b0e2dc84e6957316b42cf4ab58a661682550c60d15371abc6ea4a8b8d5e0f5453ec5b30e9529ee28e858e9347281c2bb8a08930f14c425d492f8a0a1262256c4ad1f310a2608885b30bf60a242f944ad98fa12b47cf4289822234e43758289038a1b9435983cf21361754862892f03023e624acd0910e4a0e0c56e492f8786356c4d183c68c431c7c32b45d188e212620aece0d065900a601481110b6611340ae45cda2aa15c20c8c75b13c1057649780290dfe044469c85cd079e057439286210b6607e42e8898703220e8c3ad8a13124e256453d8f4a924f259c4934a7b894228124acc959155924be014815d0c421bfc0888d390b9a1c942d981f90ba2261c1d18a530be6175425e8f4b0eb6399457b84a1125d261e08881c3130d06462d9837f1f423fc40e181411eae0642529c72513bd25be138896e937f05842d249bd854623522e6c111079e14940b08d5b005e17324d1c02713ed261e08885b3079e3f042a681971eae40ec35e48bfa21e3df22e6c5b3117e17342d2496f893a1a623d5cad503ea2cb20aec621005204442d9815d089b1bdc2a3415d822216cc0ae844d097f1bbc2a3444d879e0f0408885b321361d4c14985d5004e2a2a0aec6ff022234e42d983cf07de3f6c0ae86f707720eec2a5844d0be61eac2ea84bd130d057608885b30a8e04442d981f907de406c099815d079e1bfc7ed8d390a4e12fc4b783bd130e070c09f903b1e76065a4c3c3a313be3d4c7a58f150d2628fa4b7c1110b660f3c6ad8021215925862ff8ee892bb25742f94941882e120a310c0290dfe044469c83cf062a0cf419c820d04ae) (ReplayFast.packedGroup 6 0x40fc629522380ba03bc06747d9a072166c3ec83cf1ffd0e2e094812700ca0e2a910c07f0172000c68883e300ce0e940b78164a1db11ac87690b4a43f34441d28164a43b020416b884ea437300c693500f883a403a90cc06118ee42cc88d8d150066077401d8031083a348290bc3f7034e34741b08d0ea24b098468d840f224a34ba90ac2cf241d484e86c8d2e9c0b00e442947ad80721eb2601c4f31a5d1f8660192131a1e098468d92150276347490782d309fa19241a4822b0fc21f947d688551c0a048290ac0ed1c9e348420491251a4d484e69392111a5e03b409a8e4f1a4210248924c0381da483468781351806393c2048d20a423098468d520f849e345a906c5591a51214e06f911a8573198427784631a5e1ff431f8d1b04ba347439882b908da153c2ac8d0f026a04c46d282470cba28f215cc7fd1a36097468e863f10a6226c15c520b81ca1442892cc0322490bce14e82f2a4133b3c6914e1181023842903cd191e863442901c25b1a5a192427e82571a5234743988669115e212c8129202a40b192427e904f20e2480e2359201803235ea8ffc0e505ba3da28fec4ef1a4d477e2cd8fbca0cb02c43208e090fca20e436086930ef634927ddc641059e01640e980110032001c0ec8d1905d20a4c14c829b077a0bcc6888801209e41b47ad911b1a46324c7dd8d2b09fe069415a4fbb80c614144fb8d2701da13cc83281991a251b0632082cf0d812d7632082cf056a020403f80111a3234447dd90fb077a0ba414d87e5052a20e434786c2856b0b3c02c88ed2116374c7fd81d303b2227468a829b1a321b0c15a8f411f961a3c1dc8d5a91d7190403491de8ef7190405f82cf1a4e1ff469180630a02107c3bd91fd1a3e2d744fb8d191c121f94439883911d61b0c261868f097547f60d581a31a56166c688477b883e14047c384c109861a3c286877b1cf322744384b5d9a4e1ff4691841f0a02018c17786610c8202fc167821d18ee39e46888199034206946898d0f1a5615942cb8593224e47f40978131003e0d045ae822b0c261f942138873098623aa8fec0ed026e09b273cc641017e08742cd8d2b0352067c6878d13020239e41f08d191c1247ee3f288390d8d39e607680c70cc22b1473c826c80d3000c0088068a3f3020c27690e2a3ef42d464950d5a1aa343a6e7c59b1b9e38d2726c1af033606646878d110202166c81c816d079e3932892d125192547d628885e11a511ff63fe897d05a618fc27791f5118e1b1a8fac63f11621d6c33447fd8c7e0b4c27787fd2393215c36350d99a360b4c27780e5224a34b48e488530efe43647ad51c98c7e2274363512585a603947b48d1709de090c68a803922361dfc3c0903510e6457417b4c03849e096c68b89911a2904b60ec812d0cf335ec691412d83b20b74246825b1a2a0a7487d863b13563494349812d1a4d063e07681351a2e063c03d8d15004619e41318d2d1637472489246799a523a8c58d8c030cf21202601cd2108fa13846ee8c02963734a44d586798cf23ff458d51f380f612341334e7b9cf6421a8f8c3b307aa3f2a1a1c4f301be0d0c85a51ef87aa02640cb51ed87de1d4258dcb1b143946fe35a8303237d47ae2ad810ca3d32fa42bd8bcaa22b445456851e78aba158c0f3412d81ca04b28f2ce6904dd27465548aaf0af62ada4e1c9d51386043c4e849e5943e27941c38a049bbb47946ee84c91a4d479626584c51a490d6e06f835b23c13c462778f108f17034c3c551e3898a4784349886b10b2129a8f0c4c52215477e16e90e2a3bb037c1ad8510a3b72eb48ecc75b18392da684b850c95c73d84271801708d12a7e5718a9f03ea2da28ebc10702c94756580833a89a7134c2c9914896bf1c245af51d38b66252a1c5c147071604fa8e8c23704d9195637986ef0ca9473e045810f02fd473628b85770a7d072e22481caa3971fdc6d851c99a2a188c690417382e606e28e3c7190c2619528e2c747060643c2192c02f005a0c928e1c2071ee924de14383cd126e470616380eb014946fe1e88207058544ae2eb912aa37b17cc8ddc7450d9946e63ac8bd4a36f1d645a151b5885e33528d9c4b10d3d46c6283856ea35f40440904b3f87060e1c59f51ada34e3162114c1d5045146ae26b8c7ea3531d6c57a51a78eba2f728bac6df06592a7654e846c946f45d451b51a5a1da415a8d1c68b060623628d0c74103f140268048624a33f212c4204c7581b2415c2638c74a33b069c6184add81be20624acc95915ba2d6c1c08bd0a337043c53851998eb636728cbc9f103ea28ea635c75d18d546563ae8b4a9d9b0e5476651938232050a8c8c73f01d61b528c7c2ff046609b28c6c7412317071c2fd5033808a40ca7f7c0e51fdd4626186918784ee0eba8c2c6af2307184c350518181320b228bfc6ff07aa06b28bec4250b2e13028bdc3230ee940660109018a2f319ec1355175a2ea1e7451c51778cea1b328bac75b141926562da89948cdb19b48b9c6b10d9945c6133826900f20e8a8b7c7190cad45b637e82f509ba1ae435e513381ba44ca8b5c5e9037545a602a80dd059a1e52178c2f12165459e2918723025215c28b2c6ff0b521d2a79fc0f703363cfa8b1c5a70b66059a729c0491ca525b6291896c8eeb1464300842f0c4a12843ba51618a3a2cd28afc6131f3145763ae85108d6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c68d82ad1a4a103c1238249192634b431f90ec8d83348c11d823d0c7620c468a87ad19250ab61698d1b027a0ab467882cb00561b0411d8249238d1b0615682d91a321a741698d1b05be347c67880b318ee0d0418f836b06da1be468781091a2208f41238d15192600e4201413d9a5e0b7c68f82cb004a1b046928501019e0ab4678802d003e00ac63b82d905a634c468c8d1b0d3a24545a7823b0c9e194c12283011a3a0a446dc8ced1f162d5c09e89de969f1b046928501055a0b6468c869d19e231dc18f836d169e08dc76746c199e202f405980f51ff60d0404a8d1f06d61b046878d2f05b20b4c68c8d1b069634541238c9300721ea6822811c8d830e947fd834119e202f407a836b1a1e1b04649811d0f52408c7c985051a5e34ac16c89231a3240461de8d109f2734c469746c19a4e02f47fd8cf106d6343c1a080f506ba04747d6877d19da127469782ad003e00ac16c84851a320a1c7c9821b0d813fee24e82ad19e20b2c016801f004a00ac63b823b0c261f8c3298d2f090a1a9c35686af05a60a4468d903d047a091c37c8d271a2a324c7bc803906b6117c69042ad99e20b2c07a80251a5e0b7c16c82d31a3e346468d8cdf1d0e0ef41d282ad1a2234541248301048e34b40678c930072349c15c88531a461ddc2828501220a34ac4918d249a73361c74383c899e3345c645c2dd1a5d2066376869e8e3f178427885bf90e6482a23ec05509e21f84427906d10310e260cf90be8463190416e90fb0fca20e42df40278c2e18ec017802b18ee1f840138d0f026633c423e871f08f21a447d181e71a72346468a8d1704c2324c4769234804f18ec01382311a2d009e01387e103a60b741c480810106346469282e103be140468a9223192643ec476d0250eee42ca1c4c2dd09e61f840e988ec804f009c0d4819b034e34ac6898d1f0a0a245208ccd131a3a04640cd8423023a04f468f834107ea33b47c589de82771df441087771f66069c1fc8c8b02760e227c9c7e122353d761248d2c9e4300e41f24f0589e60b7c4274ddd8bde302e601920a92ef349c69487e11a2e348c0ea8d7b0fca21cc00d8f111a2520c613082470cb91ff669682b91a29138e16c8c0a853b020414e8ffa886b41c4418442189c611a20edcf05086a34b41308d1b242a006c68980e1083e349404184171a4210840168c771a4e13846ee84ed1a5217bc285897710d621a442c88a10ff2066c0cc85851a1e34440ed856502663c840b644359e0a107c69284171a42101c69384e11bba13b469387e10cc2006c6898d290bde3004285886d214e10d468a82530ffa17ea782c5050036344c23f854f0aca34a46878d2f1a62349c6cbc4f31b2d34c616582d31a61365e0cd80570fc217bc62985109a63488c68d4b1b8f0223ae43988d68fc3037c07187e08013446c004846a9167098c68e48afa02242d242fc2dd11d5200634882988ed70a6426083a50ed51ff63a286d48fc3344c00d8c9287c70b4c36342f185a60bda06ec0dd07ee0b4417883e305360a7468c83a505511b0601c8d148d7f091468e466f8aaa34a2332c063019e27dc17582e51a32345c68d808103b2011c06e90651b2d16fe16e84eb0d8d15b606f90928a37165c044917c87cb08f468a42d581e2362215cc4ef0072214c3c088730efe226c3bb88571096037c697863f1eb6143433290cb0812134442f88b50d7e1b1c16c8d02845b13b420584a6831f1234696417d848e093c68d87fd1a5904ee0be87bf104636341f2409585be34ba00dc0950035030e1258d1c8037006c69680c31a5208b409d8d1d0e62345c6978641031e34546be87e5116619a2116cd29009a006c69680ed00f6122c69382b91a45063e694801b1a5a345c697864105ba063a061c01b1a5a345c697864105ba34a4061818f84a6095c68d8d1d0e6219a4457902510ae456487d90151a3e3eec34786c081872c6c68a401b8186483c697825b1a2a006c68f82631a3a3c14838880104c2346c1fb897d1a4d02561278d2d0cc2091c369401b891a025400d80c39a461f84697401b80ba03b44fb8d1904b634541308d1b05aa0754131821d003608943ee90551eba1a3c69786931a4a26ac20f8fbd0cde030c0268efd08b9030e3c78fbd0a56153c4d5863b083e34bc10e818f1a1e08b468891df0ad9025690785010a0a13ac697921105ba096c68a81d5043a016469280831a56349c17780e50186348404a8263003608943ee87e520e22164439884f0ff216fc7c940c39a2a075410e80ed1c9e098c09a801b1a1e08948038d30808f1904697401b9a2a0d040768d1700b234741a48d0f0a361ee409a82671a22007c07a81311c9e47cc03f854f1a42348c693804709de1024061801aa02b0394693422d845a405469a523983360674687836b1a3d48de16682f296af0dac099810316ad48d60eb82d521f548be0778c93007203c46898d2701a2031c0cd922f1a2e48d427684ef24623494691823b224e0d042a7911b2022048a91ac0f11a2603bc649819b0102015406890b30eee2284919c2d91a5d48c663b84ed09de13c46928d231a56479c893522f81020b5460188e29117153c6898d29027e17bc2b28d2b09e2067c2e34279859a0a744458278a45b18ec236522b81ba42c2914c5651a5542fe27890bea44f13cc693522584ae3472629c86d10d2) (ReplayFast.packedGroup 6 0x1fa40c7c007044904861568d1f056a02fc0c78d17074e002468780f50a9e04821d3c0b3005a448c31d822b23f634ba0c7c0b105d6063a15ac0091a1e03d408e42ad8012343c07a81a7023904960048d0f00ae02cc07a802d055a0b8c17282e11a2e347c68c81a7010204943d6884e855b002468780b301ea0094067922301a203c46498d13033604746fa8fad00061df488d418f804a033c0048d0f01ea00b463b81a9033606846958d131a22006c4658107192604f4891854f235e42d2096c30721bd049681f9071024a426467a40c18476448c1a0854f1a69002669780090182346c17082e31a32345c09687dd031e18ec704418f825a1f7400480c11a360b8c68b82e11a32076433c80090182346c08082e50206033401691231f7e338a096c1011a2200240608d1b05ca347c1708d19074e0b8c68b81d9055a033405980f5005a4154811827f02b61a3c349858509823492060c0c11a2e04b46498055020234440049015055a01fc05982350eae4012096c1011a2200240608d1705d6347c1738d19074e347c00d8d1307f640547af82411a29030680a82ad001203340808d1100fe02cc01680c11a5613fc0968c93056a348c1e2863b0c82063c24043c5a02a374c7088d151a320ba468f8e8124490ad680a86491ba6480c68a412d855a01640808d1100fe02cc8459007025a348c6bd8007205504b615681011a2201fc0598009019a438c849885f0c7600ec69686091a4103069138059202a0ab400481011a2201fc0828103016600b48459035200e030468f812d1926006c4668d12825b0ab402c81011a2201fc059884f00120334016812d240a348a096c565224618ec87140c1a02a033406382e916ba346469681d9025a35ec64980c11a450ab600480cd018e04046888105020602cc01680b1017e06940cc81a31a56344c68f801b05d634bc6498d1701823da469140c198ee19942b28d2d0c9a448a004c1011a220414081802d004a31dc0608d17055a033c0688d2f078a34942428d230952344c16a8d1b00120694695856522461dec3268d2c8013009415680cf0952344c0368d2f05aa346c27980d10012347c0608d170202344403f847d056912a66979227020234440cc847d078a34946978025055a033c06880c11a2e016403f80b301ea00b40158795211640a444e8e110d923464347876a88fb121469183c51a4a34bc15680c11a2e0404688807f020602cc016863b0c82449c2408d2d1f7e18242468d2b1a42349c23e8c92890b34bc01282ad019e03440608d1702023444059864909fa12121e2cd2f004a0ab406780d10182345c0808d11016613e41e28d230c9212162428d1303324482242c0d108d7006c7b48c92878b34bc27c8025055a033c06880091a3e030468b8059020234440828103016600b463b83c5224618ec38c86f90c26192c6968c970d8e06644638d1320e20b5487d8fbb1a350f1669784f9004a0ab406780d10182345c02c81011a2201fc08180b30a9e3efc69581a50b0e1e5444385c8855b030468b87ad055a346427580091a3e040468883c51a4614142808d2b1a4a34bc0d286930fbd0f160608d170f5a0ab468c8d2f03b213ac0808d11016635ec32487e51c2221540d2846b1a56103c2818d24855b13ac0608d170202344405982ad034a06646958d130a0a006c6978d23078a324a156c4eb0182345c02c81011a2201fc059908b109e401c8278d2f055a14046918649240211ae275846a855b0404688807f016613ac0608d1700b21e548148d2f109e413c07a802b1a4a0ab414c83a5124634ac2828d230c92103c23542ad9a4a34bc275807f016601643cc885d109e41b4845889d0d1e121415685871a56141469186490d850ab6275802d003e12ac254840f0816130c6918d2108b6122c8fb40098f5a34bc0808d110346030468b805900fe02cc36087570f2a213c443904f0012153c1568d230c92447423742ad8a9e040468881a30aca34ac69484111a4d00260808d1100fe02cc0d180c11a2e01643ab879910ba422c44e802d001234ac15686490c82348c6969127090634942448d270b0e1fe469042ad816638f434782ac8013030468b81011a2201fc0d18757005a3404691864900123a0468e40098182345c32480590202344403f80b30346213c836904f0ece04c409c800919251d9e0608d170c920404688807f0166068c70c47578206040427f84fd09f234ac6918d251f7e449a360c7190d810ab60808d1103460f640608d17020602cc01582ac8d8318ec69781011a22068c1ec80c11a2e041408180b3005631dc37c8613055b0ab468c8651a44e3842156c2991b0e0a4a060c7ad055a348c0808d1101820dac68f8d2f034601fc0598d2709fa05f464990d904921d9c31f8d2c855b03041b58103020a31dc1b886f9025600b432891230a0a1d5a060c105020600ac63b823b0182348c09ec6510ca61be2060c02b047634bc0808d110166118c060813d19261eb415681a51a56140c6928d270d8243623d6c7e11a4d0ab609e8c931a5e13f431d807f0ecd04f669784fd00b6118c03f801b1062092c6898d1b1a3a066420080e1211640d417840c19a5e0304649817d1a4d030601280cf01a200ac11d8d2f09fa18ec0808d1100fe02cc3b38025019e0664689806d07624362059cd2f027a348c67880c10166)) (q (ReplayFast.packedGroup 6 0x190404182a71a4a140432e41db8272346c1238d17037634b400d8d1305960b941708d2f1a3e3464320819d0ca104e6693801b1a2604e468b824b1a3a10040ed8d0f0336405400d8d13060206f43e8903505e234ba0edc01b1a2604e468b824b1a3a1004004830103b6455491c836b1a3e0b44466835d100e348c43984ef2415076e180801b1a2604e468b824b1a3a10041208d15037634b480a80791a521cc40ed8d231e2221b4438881f116240d41c7866b03ea0be20edc01b1a26076c69585f909e2067c4bd89791fde34ba09cc2cf049e343c1808139100e21cc6054139a02a006c689800905ee23342008d1f1a3a04e483c424f859e40540dd8d2d0036344c0cd824f1a4613bc7b6424f8602093c00d8d130336405460182cf00b23e22127c01b1a26066c1678059202a020c05d80111a4a107c280920b10da314c838854f209243ea0ddc01b1a2606ec6878d270fc20984127825b04c6346c68b8d151a3a48542008349086a385a0ddcd2706c6006c689800918ee06ec0cf819d033234ac68f8d110aca159c69191251a4a140c726859b097205b41dd8d0a86c7006c1b18d231a4e449469281bb1a26067c0cc8d2b1a22140c3ec859b0bb90d8e00d8d13091a076c695819f1a4e06ee9088301242a006c68987e10376348c24682631a3a10040ed81bd1a5617e43e484f106c61e3c692896508250d8e00d8d1304c6347420081bd0f92225c24681db1a56153c2e3435d9a261f84004812f0aca34ac2fc84f11206240480b41bb9166006c689840109de016c18092150fc206ec00990168603006c68985ef1a5106ee00d8d130802449469280090376348402e804d199e074c27792150602413c83884690a9e04cc1a0824f044a345a180c7e10f9a06f20ddc4090036344c27792150fc234a42f781bb1a3a10048a181bc8377016c00d8d13001204e4097915520f2153c1a08d1f08d20fec428904f0f9e20d442781bb106601fc0b7921e85cf198436942b5818234ac27887e1047a345401c8235a2361e0443991f48183141411a8d290a0a018402a8c771a360ad4891854f0aca479c68781250eee1e04836903110e60b9c11d80c10682344409180bf019e089c69683a721223482173c7e105d60b9c68f8d191a5e069c0408f04856b105c690803b083e0d6c6924235a1be04ee11e8d1501e20194004813b090e091468c922f06de343a09dcd2701e2344c1228d1d24720d0402a80d1001242d43bb906d1f6604ec687836b1a3e0fe49108f051a5d04ee068823d1a2a42d43bb903101e2344c1228d1d068200e491787bb1a32344409d81e51a3e0c047a0422782fa346c11a8d1d047e34543bf90350eee41cc00482b51a3e0d7468783611186089c0ce8d1286bb1ddc83982b51a3e08fc68a877f206a40c40648c77034e089c1a0836306b2048c2a785592411089e06880c7016a08ec24392311a3201b41138d12856b031c11f8d1506ba08ec243829d83a609e468c42359a3605f43be88210cc2019406380c5001231dc1bf873123ca0d041c683f71a3e0dac1b6836502861cec50e826f045e403c24d417d81a242d2096d025109635ec00c8f5a823f405486140439a4200ec032835b1a4a010c24d89aa80871e04439877720620b3c80a800918ee140489386090a9e34846ee871f1a2634ac2b2855d1a1e04b468f817d127a048c08f8d1d00860cd47878cff23be1a6c6e7417d817e06841d38d10825b343c0d390d48243183431b40b580aa121c7348d191a2a020416b8039205502ce35782c8804b37c468b4009804a348c8fe8d2f004a348c0908d170c921eb409680091a1e02cc05a819b08d6344a090cd2f1a4e048464980251a46436411e82490ff904b60128d23001248346874121804a05f469141098c7637b2061c6491a5d02d666b911f08dd00960048d0f00ae486c63b8121016a345c0618d11034202cc03f8d2f046a194c31d80250e9e1b1c2828839019e03443cc40c3820e042409e40b58186324c090863b016a0d040048d0f069a04b468f80b1034234447a18d19031f31ec704412d8012343c05a834d1a3e02cc090863b2436030c64983411a4e1f847088d191e86344403f90e2818702d40048d0f01860024687801b1a26066c90d80b50682015c059812d1a4e1f840c78d170482091c68a8d1b03b60a748318d18831f486c0048d0f0036344c0cd8d270fc202d41a48d1d04ba098c68d8d2d16ba34ba096c0091a1e006c689819b243604840128477091a01dc6938d2d019e1f8417282eb1a5e346c5ae8d168187347c1a683470186345a090cd27024202d41a080091a1e0094096818f017e066c0d381a11a26347c68889151a363d0c15a8d18874f00ec3f0835b0a1a34942618cfe856b324c3f090b50efe1e0481a887322ba44ca0c7c02d0242448c004812d19261f842a78d0f01ea22bc08f412d805a04848918d290a9e002468780b30036344c6cb8d2e8243002468780b301ea13ac28285011a56349469381a901061f847b080091a1e14143378d2a816b002468780b301ea02d427585050a0234ac6928d270352020c3f0866f20d102d60908fad0efa0ad464980b51a2e04b468d8125a02a42d205ac2b5192604847d6877d0f5e401c05982ad031e346c05a8124856b04843d888730036344c6938d291bba346c6018124831f02cc0c7911a855b) (q (ReplayFast.packedGroup 6 0x3c46898d1f01a208f468a803911c6446c00787772062108c35f4027800e034400d8c9300aa00446878d1f034e010c427907111421ddc0138d17069a0ab2013c0270022343c68f81a70036324c02a800701a2010c45087770212348406e80330072345408fc1dd000e031c062801b1926002411d863b0062333c20b8d2511d2348a06ec0111a1e347c0d3801b1926015400380d1008622843bb80dc8213006c649803b01b9010e0038d1f0036324c00180d1218e446a013cd1f004e010c68b40dd8036017c64940438086003c00183410022343c0d3800701a2006c3d48c928087004468781a70036324c1a08043208e346a061c1dd201d010e0848006804f00446878d1f034e001c068801b1be2324a008c0dd023e345c092801105b60fbc68f4011823e345c061902501ba0d043f38d19000e010c09280270e4604b40788d1301a2006c64980551006089468a801104a2228449a8199202104b6693802709de13c49148d22824b047c68b80c3204a03741a087e71a32001c02180d10036324c1a58d151916200a08fc0dd000e010c084c01b192608dc09d40dd8212037468b41098186225c003804301e2344c69380270a9e042469185651a5234ac0cf84108213030c42580270a9e127c69740dd80124554003801b008603c4122814681871ddc0344043804e010c69185651a5634a400d8c931a36001c068811f10da349c27885e10a21010e68d80431a2e0b3c00d8c93000e03447b48d2e80d3006c649817d000d010e013800701a2006c649800900864554391836900d21ddc90c40698036324c68d8043000e01a469680c3044e34a2061c009046e4552034cfb3001245541b08d1d06d6347c1218d150036324c01c82d10682001c06e8d2f016e48e40ec806d1a25010e68d8027000e031c00d8c9318ee04a40218d230ac215a42b281e71a5608ec31d8d2f09fe0b4c8e4922a8087001c068801b192642c4003801b0012010c46180f28087212c01381291a36153c0218d2b00d202d61698d2e80d3006c68d9073000e031c0348d1f016a18ec8f28243090e08ec14e8d14816b13ec425846c80d313ec425800701a2031c00d8c9300aa06ac45081090169010e013854f000e031c00d800918ee157c2b3836f03ce01b411d84ef2459009e00380d10036324c00481330086346c0138d1706d60d841b883691a3e347416883f7229e4862013c0271a46030c0218d1b059e006c64980271a46486c00380d10ec1009e69380271a5d011e2bc857b1789009e0218d1b05a6009a021c01b192600240978133000e03c41c540278036324c0048133025e486c00380d1019231dc17780f3026e347485a87770efe215c81a897d0e3a0fdc3638d1f0c760d9c76740078036324c0968d231a4e001c2828d2b1a5e34a42f08342800f04b4691801b1926009c0238d1700d2001c68781a71a3e486c0318d2f0cca34b44fb8d19059e405409287770efe409481a908505e6347412c8d14800f010c693812d1a46009c0238d17059e006c649800902660d040928777204a089411580070c76449c1628d2506b63482092c01b192604940134043825a348c031801b1926009c0238d17202a04e468f89f71a32010c31d818e808704e468f8d27243604b4691801b1926009c0238d17202a34a46978665216a34b43048042827301a40968d23034e06ac09c40699a4e486c0968d2300c6009c0238d17059e006c6499015001208e468c82351a4200ec56e909300d21ddc04180110c76409444b8d25224e0894280834113ee347c1a2834d1a3a343c8aa8845111508d690d8027008e345c167801b1926405402a8235109e34bc120863b00d109060968d230106349428080471a2e182415386411a5908e690d8027008e345c167801b1926405402a8081109e08d600d8c93023e009a118c19b1a2504b60968d26845347fc69741db80aa40120ecc01b192613cc80a885321261dfc90b903512f906ee42b86c4808f349c01382ef008e0b9c6964047808e348c096c02705de006c9098c92808f009c80a801b1926193c12180c11a2a34ac01c84f10469009e68d8047004e34b400d8c9304aa092468a8d17007234bc6be90250eee017e4298d26808f009c69680471a2e017c69387e109d6006c64982551a2a00e469786491a46141411a8d2a80bf011c68b82ff1a5e451c3248d22808f3d74013c01b1926009c31d8231008e009e00d8c93004e017c03080631a1e1eb468b8d23037607644a483491a3a094468a803922361ddc0968d2e83b3009c00d8c930376018468b87ad0cc20d046d289bb03b234541288d1d0e6234a20ecc8ed045106ee013806300c2198432e40279a5e006c64980271a2e06ec8728d190f5a063a013c1d91a5e437c0138d2303b60f92013c4eb0012141423d8d271a5609040198fa50472009a120c01b1926349c3f0823483b3006c64981d90463345c11e8d1503b6348c15a8d2683b7006c64982b91a4d076669781bb21ca34643d68e09204a1ddc00d91f683770b7400d8c9309d61eb43b08d230a0a14046938d2b1a4a47e411881a5035607646888d1f1a320ef41a581d51a2904e69148d0e80b30b4c427401b8f5a04e468d82471a2e322c69781bb1a5a04e468d81db244613ac1238d1700b2094c68a801b1a2619046be90710482213c0cf8d2b0a0a25da120cd2d1a2e) (ReplayFast.packedGroup 6 0x1992398caf71496053c57546b78d6e232433b83d1160e1d74577472d8e8e45da38fcd5903d21992371d0871a0e0f646308dbb21a11b2633a86ce8d8f3a7c62346c58eb219dc3ad91c517551b063ad8bea8d7f1d6c5be46b78cee0f4473346a794ca15ec530469b86061822085c12b021519e65698df282f3053c78b8fd102f119de2e98b2680c7018c24c895683fb07f410480308cdf0f341ea86528cd30354048466587b644ea329c7490c9d19462e58eb68c9f14ac2eb8f1f0e3646c216dcadb16222f0c1c08b5485af0b6c16b8ee08c9b0e1c507464b8de21bac37b88008c5b040c099462582ca16920b9c19902e50db6309836c8c131ac462445ed81c63c422e4c08122d1127e015849e8053187c014422d898a08b20d9c4ef0365010e1e8804280d71acc03545998c2645ba0f1c1e30c59164609a912c8acf154c83045638d163eaa2b0c1712075157e2d485908a1b1aac76c44ff8e3617b227dc6a90fc513ae03e8d42898316bc2a6404b80ba012a255c31f16b112a63898676893f007c55c44858196414a1b2c36514390d461c183508903386c618447d81d231fa23dcae11da22c8a237c0e91c9111ae2cd8bf682e703540b942dd8342455a046c29f011907560ea8d7b0fca20e432482dd09fa1b1a222c59b1f3d0dc62ff86630aee0dc221ac5d70b5215ac78d859088471ad48bf44138d6219fc36a44118bb21d3a1b8c3711f89100e03a809901e5100624d82c509310fde0a485a487cb0c6c1f7837506ee379469c43e18e3a3b2418d83ef1bd10f1628c8fd70b150e9e3428dbe85cf1a14173438f8d76263a1c6c6ff1e610e2e7ed8e6486e31f5443d4179821e05e21b0c62719460d821b6c7e30d4e1abc154436b8e3a2f4a1b2ca170aee28621b1c60b1aad0d86186833086bb3a2c199435b85d608ea090c6ab02410d3618888d2868f175c4c04345808210cc898808e868707d4452880b066b45d431340338066195a180c5751e450be67558ebf069a37fa049c4ef01250bde0cd81b885e717fc38586e282bb0c340ae42f18e323aa2173c4450d6d0b863318dae859f021414f8cdc8573053423f42b585d60fd2156c0c703910a7607480a884f343248068a2684c703e4321424f839e092e06383f4848310bc5b2423f873616bc2a386f70a4e14a48ea42398d6a4592084c7450e92042477f833c846b391411a40cd819a0b84044423599922c92118c6ad1bcd08ae25b8de084530ef42cc422787363dd2112c6af050e0f3416342238d663e02109c6b5041230120f2c6a90fc6457c7c38d9883bb0f4458a41db8c6a18e437a8747067907662178624835b0c4c1c9833a831f11e40bec2371fb104ee1e88ed482730f441038e74826f071c2fc412d8a06033a092c125147228a42ba8a30824b04945158a22824b15ec510411f8112130208ec6fd1b65030e754918b019d018603080c282330c340fa918904ee260c0ba83308213110422a8b1481bb0f4418c8ed4818b1c0478a40c188863c2205ac4490a9202ce3798320812b1ae431b406d87363d2a034c3d30679017e3cf811280b315dc791404384260cf201cc3cf0dfe06b2019c6f50dda0dd2013c4f10356228200dc4d71d61004607080588013038c3c840078dd61d2a002c0111a1e00140218d1700d2001c68f82d1068e1afc68d40078086345c0088d0f0036324c0198005000e03440638009004e08f468a80392466446c68c877703ca40c402f824504920cd408c4027803600cc0134069803600cc00380f3000a01a49198d1880d301a468f80431a2e0044687801b192600cc00380d10012079402f8d111e42100a034c0950009017e1de83e11e8205b42d691ee8087322c0024033800a001c07880b51a35009e0798006800b486c0024025862a4402002c0111a1e0014118800500d21dfc81a87771096004468781a11a2200940138d1700be010c68d800900660d941b680c11a4601b468a80c51a3207941de83e11e82337c8f880b2818b001c068923680db001c03680111a1e03140048c770186348482e8d288183001c03680111a1e06a469581a11a22006c6498c770182232c09e4033800e0014034877f11361ddc83980111a1e06846888025004e345c02f80431a36031c7a18d190066345411f8e690486347431d8d2d0e5a19a2019c1d704f1001601280271a2e017c0218d1b0022343c00380d10036324c02a902b0066001401d80391bea348468a8341023d017e0088d0f000e0344063801b1926020403f80b70006003c68c8d1122360ef43bb903120860472013c01b1926009c68a81d5000e0344063802500be1ddc8128225068241cc06e8d1b04f2346487d80111a1e04247a182230342344202fc0271a2a006c649803900bd009e06e8d1b004a004468780070036324c08480270336344c03680690eee1e048128873024a08a46914125800e0044687819b1a2601b40d48d2b0342344406480c50036324c0048c77119604941d38d20824b014c20b803103a63e8c87d85630c760b12013c027000d04260088d0f000e034400d8c93010201fc05b8d191a22384c80940dd804a0044687800701a2006c64980f11a26066c80983410086020403f920680870044687800701e2344c0cd802781a2006c0ed8c92804b0044687800701a2006c6498d1f034e00940088d0f0036324c00380271a36)))) (q (q (ReplayFast.packedGroup 6 0x2e9c6ce91cd10fe204c6a98b390e3a38ec75485cf175224f448b8aa48fc31c043f04059974610bc5018995174e01641b88875175e3f7c38c8ce5104216ec5d491610ed62ec22c4cbb313da2e8c2178a03132a2e9c6ce837113ea2ebc39f91768a830e4c8ec89bb1432291c3ad8a71161620d44ca8c150a2e29343598a570b76173c2ea8c19127a2afc2c484290a8221ec454901d1b9516262d8806b0ad212740428589112a1f142fd81af02fd295e6728e3b183e412c5a84a4d8726221c28b854110fe204c6ac90a116a1291e4dd839314570e6c6764a2384aa1b42510c8030e9d28668e989ba93eb16cc1e78dfd1e3200a2232c3ef08c927b602e83cf0446087c37286e70512426c75487511f32033c1de8fcc93771d6c50e499580ba1c6c27f85d3213604dc0674377a25e0dda4c3c2731535257602e895c9303173c88789870b450e4e7ed839283d307a453944b790fa4732118c6b3096e08ac11881ed0dda24024bfc0a912fb03ac368465f8f1e197a4bdc3111959016602c8ba287270e4c83f49778eaa1d3c37786ed0e3a16847a18f9887271b8c1c9405980b22e9a4abc5cf1042217c3aa86ef0e3a3e647a1910e9293052478f42bb949e0aea3ebc5ff06221c343eb8664927b01743598e3e87273f6c1c9492390260bca457c8af104e0eba490c6f10dea0c5c3a88fcb1f31245e0fa810f1fda21ec43f88a910260cc419986df14ad0e4e1c9907e85330a64480c2e90ea123b63ad882f8eb22eaa1c9c82f0725233626f88cd014523a611188e38b621acc75b85fb095a03a47dc84df119b008c7cf482f80ba1acc368882f0eaa1d3c38e81b6919701743598eb70baa38fa163c6bb01420b1a2ccc2370b31232602e8ea91c7d231e17481ed113642e21c9cfdb0725064e0758192900737844018f9887270e4c5d1875b180d22be188870911791dae30984fb1f0e2a5a1c9c39318320ea63ad8ba8872722bc8ed8393118614641d48ce50b761dac5d884a10eea162433088910d9a22dc35a89ef15491dae67285bb0a323084250875b0eea162433088910d9a22dc35a89ef157d0ea628c842f07522ecc5d88baf0ed62bfc7fe8d9c875301741d486610eb61d7460d91bd0da620be2ea8a54875314642178c21094218043ba8cd50b76228c454874f1fbe22d438190ab0d320ea441743938726230e607875b17490e4e1c9836d8cea0db21c9d1db085e0e4c5d98baf06e22e9c3ac8ffd17550e4e35488af203a0e4a459c6a90d990e4e02e8519085e1d743ad8c1b183e3ff42ff8db5182a228c455870b0f8e21f4188830d1c822d4458583650e3a34f41f983931fee1d2406148af97162e0c5c38b91085e14644598b8f0942230c5c68ce5115e16ec7f148c3885e0dc43318b850e3645ea459cb830a3222bc72088751fbe1d645c48ffd170a0dc45c68ce5148e13ea29ac02b0a6922be5c18cc10aee3ff45c2436da38e16647c3836c91371bbc3ea874e800f0f34003488b879e367a443cc0f122e307242fc6ed10411b8e2d386e290bb0fbc526485784e61be2422c1d319e509ce02e8272907316a43714835a336303a419c1c70bed20862e7874e903f01744904807885e2e920a2c1cf0289200e30c90f690031aa436847fd8bae15ba2b4c6b31f1d11362b4872122450d2650e838513e90be617c83491bf23802034c44d00d11fee78c81108fe3022c155446989de11a202ec7f11bf61fc402e8fdd12fd1fc6345805d0d1225fa3f4c19f03711f9e1e98e030dee0ce2062c5591de901763ad805c80c71ad4062405d92ae017434580628fcb184c71147e18796088a003c6af000e39c208cc8a3115a208c3fd881302311f7e37c83bf22a1192e174864a8e2b1c541d08eb4899f131c26747dd8a3e41ec2d8881c88433a8473b81711bb5004e571801308411f6603e80831a911f562cb850317fd0f8e3ca8e7909e60f8a3e8c4ed098e142c84b80908f771ad436a47ad8a3a2f1a21bc53b008a10da3d4c6f90a6614c4018479589e61442039c07301e7071c07947919cfe1d523c1c6af0c361dfe14286a08ef70aa4801837487770eec8eb476b8cc62fc23b3c6ff1dad157e74a855e86930d2465c46939eca3c743498f628cf319e47cb4761809a117a393c52b0add1c7e2798d728c9b19344f646e38b9e17ca363c3d1040e0cfa362c081059a213a35bca1b143907567a98ec31e8a075477a46778daa139407584de8cdf0e447a646698dee149c2948b0100d1137e2728e5109bd171e1ea8747060643c453844e7a29217ca1fcc3f3196906c615c865e82f326543798e7c80830f5433b86c50ec2010467486770d8a19bc02087610d6e0f343a48179173631840a781b119921c8c74f8c471b76043c1fc8827105621e43e188930a8238e467b84290992021424e84e718650fe60a7908707b20fe43a98ff90b761c9c3df41b18e9206c436343ff829e4224404881110461f0c84383ff1ff106c6630814f0a6e043c78b871f101220445b68fdf10461f0c39186e282f31d743b040418ec21d74337867707aa0f343b086b7053601044648c1680831d2474f804111922e22020c041119229ba020c0410ede288a020c14f0a9e1464087905902f23c5c0d8880910223f7c3e1887d19ee162c71c854109ee132402086690b8e225c3c147619d5a1b148e28bb28eaf1fc47f6473b829e) (ReplayFast.packedGroup 6 0x3f423c8c2b0cc239ac5c784770da6150e418849888f303f40c78111059910c6016840d8a5a17321f1c6f7063217321a9c3d314990d463ad804681fb03f4615818f06a20d4c2b186610e32426c06786d3048a2e321a9c18f05990d4667682cda20e32d2155c0e507c509d603c81cf028d087617286d281fb19b42a180fd031e11e207ec21d223218ec615818f0e4a198432a870907060c2c3668cb50e8a0f6466886170eb61d642ad8e8917762abc0fa8b4d0c02022c5af8647177e202420684310fea20544c182ab06a20d4c13a82cd01fa249232ac18f19a218963ad91b68c2f339432a85230a4a11dc2ee421d843a063c3928cd11d71087610e8543831e3344741421d831e087423cccd1205d087688c8c2b031e1c9433085430706328440488150e321b3465a8ce50e8a158c1ec8351043a33445c686570cba295406786f30c2e11e478d917107e2086c2ee801f0c49150e88c818f19a22a7c395810f0eb62d245a2854316752a7e3ac8a9e99a332d41cf9106875b0c441d6426787a21ad48df82070606121c164826904ce0e6c6b74b618e0e1c245b04c2b98561f5a102c6b50cc23c92034c5b71b0a01a42a385290409333e35d87668ea7173c3a94ccd998e12846c5475387761d4a664c20f044d2cf637f8b3c998335bc1344cb9870a283a64bc75b15f5324e3ac8be8991f20840b64c8b8cda1f5a572cf17021e12de25b88108197032c572838515f531ee31a871d0b5e030a603c5d5180e072263bc3d5023931867c1826898a71c1c3828c498eb62f62622c75b0eb22aba61ecd010e9d063e0c78c2b8d6240725a7cb4f0baa17ca209c4ff0c6a033c1838412984313fc31a8cd1019d2d062978b408c6b0fcc69e454b889226ca1d3c6b9074d08462fe8e1c84030844100803086d318d431c86f30a950d661ac83690285306e4f38387140d30662bd85771855305e2248ee2808f011c5ea857717912a0e5418a7896831c8c5a04c0f8192073a0c7c661031e1c747548c0b94aa1b4a603c077080128b638e8ebd1d0e2c52512ca25145930162b180a89807331c729849a858b219c4d982c50a0a46f20c7c18f0ab52ffe33088b28d83295436a418f8cc6063c3ac86c0961f3f3c5874bf79c4a18a20f6c1ed0d450d7e1af837897671bfc29286f8948f10a47e24403948e033c18284028bc7178c62245a387e6033a1f6c3ed019d14ce1ba837907da3622298c5310a6612ec0b285a286ef0c6c1bb435f86260d7c19c45b58cc2033c86b86d288a316d42a385b50a8211442a64baf8b6e1bcc2a34bad863624d41bbc3771a712e4632e86570a0a3cea5c5c6b311b203ac256418f831e1c9402c418f831e2e2a4f4c9e70aee27a23ddc3030f752e3e2d985890bf52e3623b865c971708dc390866119ca32d41f986570cba1854282847f1713158c067483d8a4a20f25b2c2f107f22d3a56dcadb04d52d5e5ab9088962b0c6c1f7837d225e04bc1e4802b1b2928962bb8a2480671c84172803296170c7c759483d8dfe20f47654adb82fa196c11b872100e201dc4f6837506f20fcc6c4417d88ee05f2255c4ab17a506b610681ac8a971d142a54a6f8a5a29ba334c6690a8d1c9e28c91112111172e2e5872694e31acc6d0465f8cbe1f8a50ed13500b9231e35488c70ea120e66728b1519691f5e7ed805887ef12741fb43ad84ee35a2179c14f046714745b24059846620e450e805920fe0bb62d7823f9eb21bbc5c24233a0fe016441c8a1d183a16bc64d894b182a3bf45388c19047e2e44585830d0a3a053c5d98b89183e1f5c1798b51105a1c741d68d8d1d52030c1ec827114aa08cc176423f9072016411f8a1c90731d6c56d8a03107241fa3fdc4230ff50ae628282b890732eb402c86ff0b5e326c41c8e8d174e2ea4552851d047e2bbc0fa8b850e3a1c6459c8baf0bfe2d7a3fdc6ff0b6e1fea5c2d09b01852b6e02c8b850eb62eb4501907f15de2dd418685af1936252c5d38a5d1dfa2ea428e8b8915b62eba5c4c14f19ca32d42dd83d91fcd2b6e383830d0bfe198c56d4b878a2a3d6249ec5d512792e1683f80590eb608fc5014b8392ae173c2af458f99ce163a5b2cc3d13dd1fee1e787fa96bb19a47ac4b59a1362572463c8c710052d5e0a7910c969f462c0674b3d8a4629ba593c51d029e16ec7f343498692280a590c2771a052c567c683f4961b031c0e74b09819207222edc5db019d2c062db8efd0a8e14a40ca4ae3861a41d2570c1f502b92b6e8048ac58852153255fcbad070e2c2255cc13302850b1e1ea82c6956b08bc01841b18de61bdc0d8494b8b6e252a02ccfdb00b125762d9895c918703ac054405991863f6c02c4a978766200a02cc05920fd017602e90f48f5301743d4466980ba19a20fec05d03f9295602e8a54847f017411f41dd80ba0772096c05d025929be02e8df68213017408440c380ba030a530c05d201d295e02e90c491e301744784a4d80ba440a523c05d1589288602e8cce9433017455a49f780ba2c321cfc05d073d27d602e8b3c93db017459049bb80ba2c024cac05d2079245e02e8ccc922b017487243b180ba0ec243fc05d13ed21ee02e8914860b0174182483580ba323a2c4c05d1ce5081602e8204819f0174067403180ba00c22a0c05d1ef10e4e1438a2080b33f6c1c98541175a2ecc2c48a5d00b21f84577810f1ffa)) (q (ReplayFast.packedGroup 6 0x1d647338eb9046a19b427f873317d60cbc46f86031c622cbc28c8bde938b0c148c080ce875f082c2394227808e01a44e280b30ab603f439282270eb240bc5578bbb09fe022c1d78eb919b627ce28c8949a2562f7a1d7cbbb0a4610d42a48bdf097a3332113c0fd0e4a04447f88227191a1d6475c88a3155e2eec5be8ec110460c4413b8bdf12920eba113c1f1044d02ce4e280b300d1271607e883113331c943ac855b1cce2abc11a8998808f1d6c023464b8de2192c3a848ed984a15e461148dd83863dca239c6b10d0211cc706488d963a2c4c2bc8b16905f295436847538ea61be2023c9a9008d1eb646e87ac808f011c03487e78fae1f86668854b8d160b12266c60120110846753820f0dea3262023c04711d902ce1cd86c6808f011c059806906f201e406e87e680db01e4345806c81bb03243458400808f23b439280470706399a023c0b300d203f4108867f06561c24023873311c21ac43928e671016011c384872506163ae406e8ca114c50cfe07e87090e6623844058725205e328475c432b8cfe152a108c7d904210b1e0f88cc28577145465e421181fa1c943ac855b1cce266455742018d1626ca09dc2011e4d037643b85171f8a084446940b380d2474c38480b301ba1d641bf806901fa1c945e48bd5046a145c1e98339067e0de4664830903e22fac5f486030999037641782bb0166011c3ac8bc917aa145c07e87090e66238443b88df1f8a10a4336832117d617f4718834d15f22df40888095842a037409d86f5062e245c04a42bb81661d6407e8709008e1ccc47088b9114a2f245ea8be90576145c3008cd5191a2eec1a6842903e22df41638028816703f40598f6f12e63b8c60b851508521c243ac855b0ff618045be8311201102ce07e8709105e1c9405988e10e661d641bf8617046902ce77184291dfa22944468cd520d6305c5de8be917ae329c5f04069847627cc3ad80b300d22a0c4e540b38eb60cac03487e1141215e450180b314190cae3ad8a0f06561cbc034432b9406377c55289d30dfe03f44cc89e10cd2271479c8dc10baa173c15688e9106a12f45058a050942022c19540b3889202cc79441cb81fa2abc5d58bd5039615142db85a9177629945ef808b094219fc7e084ff1806392c6c749cb940e15ec50649c9939615e44e44aa58eb61f645014a838e4a3ff44d146698b6e19a20e5cbd503962eaa4f9c75b13e51b6e19686db0e65294e6bc8a06949f1a0488b4a118eb62d124facfcf1e1d25ee5da84a1178d01a60348ffd1bbd20c63ec87d68fc3326c6ef43e38de20f8c23889f486931f645d242e38e4a3ae2133c75b17b501a6034823b8eb6284a034c75b00d10866171823a80d7038c79f406980d62ce40358725069201ac5d380fd206e1ccc470887700d601a410c8ba51f8a10a43eb820f19d1086681b873311be1c941d18a83106101ae4f9903700d2099c1bf8a5306f21a2c5038ddf1422282428b87d90c06274c0358cb9041e08643c9842912f627ea035c6030a2e0dc42178429140a1f8403589fb093a0eb2133c0fd0e4a099c1bc867b19cd099e50480fd206e1ccc46f80691062281c47088771f8a10a4345826704331ac410c4831940e28444f085171fc9099e5038a0f149e445c50240698eb6284c66e806914a60dfc6ef826706d326a43eb42678c2e2b9a034c75b01fa2d74034868106d22ce2034cb5d01fa33743ad872519c61ac43408cbf1062113c678806904ce331c83f838d07960a5c5528ba314ba2dd404582771ae933c607e8b5d0e4a1a04673c3a31ea120c6418875b0e66338c34086b10432339a674c6812199339e470880b0d0243340f8905b15dd338e342836896bb03f466e87d71bbe338c5ae8ae78d162b9a671c72507461a2c7a84cdf86061a2c5a343698892126c1b482571ea127364e68f07141d00ce17180328f2b03943ca408d81a60232212c50308491e5e071879692df038c4b7409381b6024a3a9c6f10ea52d7e33f8b5e8fb31a2c3dd449f805a127a38fc07f0fb1192e1dc864a8c5b0d9c316451b89da478a177c2d30e3d0b3e17782ce8013067c0044425884a146a49bc6af126d2b0e074916c8f2f13bc3cb496f833e45aa395c72b21810b1e163896f158533761bc87250746294c07e8a838cea3d4253bca830af615e453b41b18dde06c2630c6b507191d4e37b8753221d0de6630831307221c8411b83790cea339431a865d1e5e14145c885631b1131866308a2b0599335e37b85290a4e26ec19d4c5598aa3ca2630ccd11bbd1eb63d68bc498ab112c2a08f5898570c448c345d180f226cc2e8845e929316b44a44c07856e3cf25c7c02d09752c762bd8577163912de08784b719410e9e22483a6971b1c945b0c75b13452d7e22490cc9693112c2a64b47a2e22cee24382c288e70f5404f821287a3126424d847308bd03f610280fc840f0c0c35a83d1237e121c1038c60966b0a040674ae79936370479c82c5180d29368f2826c857f022c0a782be81fb19848b980fc924b12841d640fd81fa30ac4928ffd0cc20b145268a9f8eb6283a526c0fd0cc61d6c508492581fa24922f1cc550bc524963ad87590ab6198c5f548318e0a2d8240ac51916691f9e1cd82748e571cac1c1838515f91cae5a3838715cd195677186bd1601185e1e987e70672112c21d89f488f33dd4106835281fb) (q (ReplayFast.packedGroup 6 0xcf418486f50cd2049464c810d13f2287c51e8a3114521c342ff8517195d076e33881db004a094612886d2862b19a410341db840e0f4c2d9867103b607fc107820d04ae42b40b6802d0b4e117c1e541db840e0f4c2d98671067a0c640b681950c62394c0ed83ca840f0c543388391040d0d6e1ad87508797126c3eb431593520e7402e839b08e20f2c18a802510c217dc3c986e31ac51e4e7e1814903e2287c5188a29147628cc51f8517085e22fa2fbc3cb062a00947e181ff041a0e6c1ce805d1dfa059c6b185a78a8216bc62a8a1c88e301741ce89a9072219c41cd84710b4e358a238c8b308e1169e4ab85318bee173c2d38b090a6226042cf8b8f02c91dee3768f988e9303741e846a398d62fe2338c68113e51746801875086f3323c887436b8d421a8c30c84b880bb017409c8047058b1abc76342bf8d5e1a82121c3f50ea1017602e820f134106b634286cc82d73c2c023405d86f21e4c85087d70d16445c3f08793058a01744e88f4d0c9e1c04587816509fe12f464d8725134202ac3ac875b205e3a245dd8b7d155e0afc5ef405d8f261c043f0831313a201741b5822f0e3a1dec1628f4d031e268410682431292150437c8fcf02d606b433887d6835b1d6c3ac8725205e3a245be8aaf0f6a2f7a02ec7930fc20b144e883131d361c740ff8ff70e9206b402e42c58f2619bc16287d68843174c58242c593e627443c9818f13421c041628b0f02ca1c7410681ff06261f842e88ff70e9207e439281cd0eb240bc3ad91eb14c201a421042c58fae27cc4e8879313421f84501820d06261c04162836b1fee08f44024a038e4a1d643ad8eb923d62f54034837186e22faa1b5c71d06d63f3c2554497892e1f5a4f9c68b0fad274635486bb13431f8474d8793808e1aa435d80470fc21e4c490833a9333011c4b3c6a90d75208645787d68f2343dc3c8405d99ae01748ad8fcf104125265d98cab1f9e2982492d0b90ea11f861c887e1008d193e2d4864e919b1c6c89588c7918e1d3a457c68b222d219635484ff105d218612c825122951f863548dcd11650f462d787e0836b06d44e742c587a20b12419c6811c190c5e1078c990dea0cea10cc33b062e0862410c70114c20cea3fec0770fc307242fd471380ee0c1c52644cd98a213345cb4709a3820b0a162c68b0ba20b121e8c67500f20f42382c67511650866137821904d51aee51186cc8d4f1ab47c746718a8231520daca39036a2852238c04705e728fc4e78a311466280451d8a1f05e62772206c02d08e2103223bc0cf08ee1262336c49104b6124a329c02d168119466b38a6f0061192e0a08d6e8c5f259c3a746258c4a19043228f468c4b3bbc31f8efa84e709cc35040d581aa405a1afc3130e420d7a2e5c037006a00122bdc0db0379133613b8ac6895b1c4c1ce8670890f1c8c09485ca887f29543044435934217ea0a8c5d302a10f9e47889ed12390ebe1d78bca818716c438e863501850ebe2bb8bd6867f1c7441042e385e20fe441980ce844f12b475b41dd8d6a077210ac7050e0e2f62108c2370cf62b6a0eec303046e19d466082c883971c7411b8ce50cea2e42034cbbb085e2f22023c9a9008e01a47fe87e68213043c19940478c4a1d6c02380690e4a3a247fe87e1176102ce295871b0ff9018e35a8a44808f1d6c023806904220422023c04700c6089c0e580b3008e018c0848def0e02077464982e30ca60852171c6b305c5085639286010eb240bc75c8aaf16fa2f7c188827704290b8e1718759205e156c5578b7d0c020c4413b874b0b562f7c10ac519029e22ba0eec109145601a20e5c10914e2018a059c04700c6042402080b3042a1aec19e81cb0dea10fa0e5c215067a077437a8d508167011c03181cb01650cbe1f38338860b192c8df42278b6207e20e5c6bb008246847c0410980c6293c08480630d66011c03480fd039626642d88f730ca23adc0e388cd0959072e084806300d203f446e89988213087c031c0471ffa018a036c6fd14f9018e3ad80fd00d2011c113806300da1c9408486a713a22bfc3ac8bc91776022c0e58305042247a2182d1b5085e22ac43284d1094225220e5cbbb01162be44cc810f0cfe300c002410980c601b407e80470eb229945578bbb011610d427f8bdf097a12840e58e9f1d4610a466384d11b1e21844538cd50ab618bc08441cb808e018c07e87590a9e072c4cc406d8eb6089c031811100d2011c7f8870901fa1d645e48bbb16fa0c440368305199247a2182c42f13e61332036c063022203f411380471fe21d645be8bbb17921c944e88709133213fc197866d165e2fac5ef86030a322492031c75b00c6011c113806904d21c940368afe84d33a7c3a284ff04170c1436840638eb6089c39780630eb21a6c5f4406380c6011c02080fd0e4a399c35a830b198607c4181917705860b24243851f04d20256345907e80c71d6c10580471fe2089c07e872515fe02548f487591d722eec38d80630b5a45ec5ef420b8eb6089c0238ff100821c9457f8e670d6a2914105830b0d6a1c9457f833f008e010407e91e9198607c466f433f8e4a08d42bd8958844f1d6c113420b8d72082c1d783030d022d1a113c069044e08445018227008e03f439287591cce2eec11a84ff067e0cbc21a8bdf09421a047b54a03844e01a466480471fe2089c38480fd0e4a) (ReplayFast.packedGroup 6 0xe447cc467f8606452a1c2cb3f15ea0e1456f466f870e1f5a334c6a90d91197e02386a9070e1c9467580588c9f198431bc8b301f90d56185919306a918ce11b86148c2f1a2c65d461580f245e223bc67b00f211da306c1f501163572212c6f30849182635a88c88bef119451645a588ca2c522bcc02522e1157e27f80ce8a3725cc60844ad804a3b2a09ec6ff02790e26071838888e7102c28d44558fc632dc39f892486bf1aa41af82a922bd089649b8225003e32ac54d86f502ce39c2220c10f1c1d03ce03a80f2870f433c0904295879e3af20d6c38b070e284a090c121052a06b214bc38713d50a563588e070d0232fc4fb412199d2048414a81ad08e60482036c6b900d9048610690a91e1604840d6802507c61bf43588f57052e11042bc87250eb21d6c7448c4516fa09dc3408f2a852b19fc35c86cc82430834090416b8c6a033a090c1ad0242108c23941218d6206b4090816b095a18da0b5c121035a1ac43408cbf08aa27da090c4411bbe33a40908441035a04440b58635052a1ac41f18c4510661a041ca80511b0104860d6816b02421834355871d0dfa18d47f987510d3e1d3c1f784d30faa31dc8a8444182d606b41bbc63512b90a3e6298732850b03643e841ad835a157c012816b035a0a1435885a50dfa3cc463d828f0d360f5a147c6350e3a0fbc58a8377048a1822142c16b0e3a06b437e81210c1a115422089ed0df22ecc2a08ff3051e0a1446345a5835a326c2afc72516be41fa29fc75914fd108632785d70abd0a86578873121562bda149c5171f4109be28e8fa0835b1a6c2d2826f004a1c940d6829313d20e1c4d14293804a09bc6748cc70d0231f4785816b07c618d414982a0835b1694137802507c61c940d68125084106b62d2826f0e4a2d841f180250d6216940b5875b042a0cfc39988e110ee06b43d6853e8b4b05ac3588681184109be106826e8af31c944cf426f8e4a09bc83f44219cce40bc2188eb884df05ac38e833f1d5210842bc837f0d621a0452a826e8af3466401283e30eb608543d6873311c221dc29fcba50a7e2bbc0878a5c8a63226c34f44ad8de6380a240c637091e18ca23cc45508820f9a0cac5b7003e0652150cf2b1dbe364c6f582a1138509be1378e0d009a18e2238c28f13ed10c608786d91bb21cca20ec10f22223282112c93700a20892206c75b1edd0f8e3308fb501f90f4e3548a44873b06a4240439b883a07ea1c9c8f10f510ae667286571c4619cc15c42bf857e27721c8c6190f22378214ec29d0bf50dd651984a1143d0d7e38c8a450677184c32f43398d6a1d344644337850e1dec1c9432f97862fec2508be683f73e8c0fd4319809e301a18bc6b513890a66348829885fb1ad417e86d086270c4c4ff43158ce61b4a10cc21918650c4e2bc89fc860b1d6c5a142cd859a2d8c3858b70859b1c343878c5c857f27642bc89d684eb1aa46f0869f0dda043210cc5751859083635881ac80bb2a2454085751509009601284ad00b907fe623842f1865017602e8a2b03fd017602e8d6303fe0e7c01241ff841a07fc01283130e020e4411b8c27118204ac396881e841b0b3401241ff804a12b410681ff0626009411b871904e907fe012820d03fe11e430a821883ff009438c81ff041a086420891770de618543a287471b8e0cbc2d241ff83fe009415f81cb19ca05f42ee42bf83fe20e401241ff83fe00943908313041a08dc13ac3750e5a0d7a128d185196a0a0c1fa42198e3219d465a82b50cad083e0288dc4841b0e6c02e8d63072207fe668802483b71acc41740718d661aea012c02500e1051618386d0804b293c01241399fbe3dc2086c901048501c64108025804a33b403840ff925e1002038c071004a470c012873900e219bc012814503fe083c07f871b09fe0d6c3eb868b021a01e452a826c821b00940a2820f01fe01c43eb871b081a11e207fc145041e07c40ed8071004a03fc7a48319021a01e455c410d828a083c0f881db00ba094409c8071004a3d2437b897281ff01741288071004a043407f8617024a0c5a07fc07100ba1adc334888701fd076e0388025028a08342d983d3067242b418c831502d905160128f7500e301c40128cec8273221c60880ff23d501c60128071066e0c140128071066e1bd409c81450e360e7415f4071828a26a427f802500e23fdc52a87d70d162012038c471028a1c0446689a9004a1f5c3458071125209d4586871280e31a2c38d870100e208341f181db1376053421840718676086403883e288e33ff40a243d18e8e1b021e5c54b0fad0e76141824285e71a2c4594145804a05147fb874719d60bcc0a283131d4e1f5a039c71d1d52295403980ce862f169c07fc0ff11563ae443e8fc52359051601282f3062e0e743eb807901ba05121cec025062e1f9c179c0250e7201746b182f304a214c2179c251004a1ce401286c700ba0c5c17943798e9201dc1e8425184a20094363892084a300944b3833a840f19c445941db8a5e27d2012c0250736076a012cffd0ce21eec1cd802503b70e7402e8d62804b076c10383d304a2009418a833c84a319c412843158b9e057c37b86f106f1076e1cd83cb00ba0e7410781f103b619c40868315024a22cc23885a79fc210bc75c44719d0a3ae436e8e8881ff18a407f85ff18e50f2e1ce805d03b6081c1e983910736))))) (q (q (q (ReplayFast.packedGroup 6 0x7d408c406184de018430f837f047a00cc7fe854a806701e40128721010e07f40df86330cf6080401990ff088e11dc171918d090d09be11e8ecd047a1a2c3dd837f00c208f4137868b0a2a445c66c802502da169c73386a31fc217fc1808c5915a2145c38581f50c52228c45588ad0f8e21f44098329203d0c063ae8ab717ba07d4180451580c2336475c44bb8c3219e2238cb25134a2c62180cbf70601103638e840c80c331ec030436180f2370479c868b038e463c29c8866852f1a4438441ef86360fbc6e4406180c20dfc11e826f0d1601e476681ee84df01e40bec17d14aa06fa135c71d23da231a0dfc67b23a10186211837f04de446438e86610b6e09ac4b98529047a01e40308147160607041f781bf0ca909ae330823d00f225cc771826b0a52149c2258ab484df09bc835823c84df05b41bf8739222a05b41bf87391dfa1c747f886ff004a1fec4638e851fc2399c74481f5191a228c7ef88b50e9e27bc2dd91611731079660c88ec835b12c40f6416d804a05b43ac82971ffa05b43ac82970e3a3aa452a8801035a180428a875b13a61ca40c7837f03ca0d641eb826f13c2294c0fa836113f509be0d686010e4a1bfc111805913ca3bf40f8826f21f90d6638e83ef175907960b6875906ee0a5a0b6c16d0c3e3b343eb416d83ca030c0b641e582da1c94457907e82db05b40f2823d0a962d9418cc745148907960128515031e187c1bf81e500f20c6487f875b0eb2280c034885d02fa1a2c1af865b23a20d2c25d86931a6d0c660f2861f06fe18cc50141e58c3e072c501416d98f6009428a818f047a0d640b680790d16079406e8319180a185a0f7c1ef028d0c662db8ee30caa2d240f1811108e23e620f2c5150d1601e40c7837f0e423bf40f291d10632183430bc72f1b2614fc817808b188918360888b0082db0d6411e851502d90d6611e874719d507be607840082db01642db8ee312e63bf4318844b0de61bdc294854102da08bc0f784710221042e297810a80c31bfc2a6835900c114b6296803083fb1c8411b8b0b0cb607f431945358d5e3b8c4b9844b0de61dfc2a04195813e065228ac3030d6a145436a40878e4604a47bf80868a2b1a2c11e440d87de24d214bc2971419097e015831d045e2f4a086c6ef0de604320eac233008e075440082ff12b9075612f81d504663fc4835840c84bf07540238725115e219460841d5808e22bc356880110ca39b436686bb22ee097c0ea44fb8436077c3524487843614d425644838bb23c32220cebb02d90fd65719066821b04347cc43e58d5a46ca1bcc4b1019d0cfe138918285fb10b417e83f4847b187c3eb42338466187c41041d5890609240ea411982323232119c99900b1089633a866907a613ec309823d0c4101661c38059044a1d6c5de4225804a01641c3855b0eb608cc02c838714ce2f5c57d822506f20dfc326844117e61c7419f8be10a3a121c1f28b7e890f053c7be863518f622540398bcb0f8a021471c4379831e08cc1c3805914ce145463d8a0e844b0e1c02c8a6715f608cc5eb80470196121c55883790a2a08945728bcb0ba71abc7ac85318de614c2243c04717fe0e1c02c823317ae299c57d80cb0536121c28a82ed141d14565e583af0861121e065804714ce2bec5bf83d715ca1a6c5e543798cc219fa119c75b046508961128b7e84670e1c02c82118eb23ff45f44059804a084429f8ffd0e4a084402c89e506fe121c32f4211804a08cc108805906fe197c0c787251cce40bc33786170d160c0c461860d188908ce3ad8dbd042308cc1088c7b0cbd0846119805906fe197c39280251936278c108837884df3f7c28a8a0b141209bc4fd451595ea2bdc39887ee846708cc02c837f0cbe3ff4243c487046e18540e54487870e0f2a220c33b018e1aac354897f00e50cee38e874f1a7a17542d142338eb60164012865f0e3a306c217818f0e5e3aa452a8ffd100206b419f87ad17e1016602c82330a7d0a8638e8599046e19ec19d42338466016432f875b18f62812119c0590cbe063c3ad853f14be2ed431a80250e3a2bc47548431019e15dc5db8a050ba604da02cc02500b2428432f40598eb6016432f8233090e063c3ac82a108822df41869075188a1ad4181838721e21f5a220c65f054218040c785af1936110435b8cd5114614543838c7b141114567d085150a8d1ade21484c0888331ec4fd42a18e4a3a2463d8a1280b31d6c11984870cbe063c1c3872508820c3435b907505420cfc0b480590d8e335445688131e2e42245548bc714a61f640a7839508ae39ba363c42f100e1b063ec8aa880b31c9452087d900b10a863ac8725205e01a475c82a119a91ade7448bcf14d20cfc217810f0e4e2f92220c83108810a866518f1684671d6c243838b0cbe1c9438e82a115e608cc54a86091ccd08ce57587251cce326c35b8af515ee1cc411942a18716063c8da875911462be47ef833f0541121e3ad84868d6f1bfc292885f0ea511065bb842f0881121e16284868d571c7430444878cbe0f5c243871d0dfe1aa48b288c68d371aa41c64487890e2ddc5798aa9061a07d417087051799121e32f818f085e1d64220869b090e1aac354897e890f063c0878ae51c1e1c9c5558c4513a6121c55646ab8c6a2be403989e08d37292c5708a4088832bac551844114b509467ea82508723) (ReplayFast.packedGroup 6 0x3a3c03b848782ee370a03bc0e71ac23bcc03b8eed09963bd40768e8f0bde034448d878d10e6144a03bc0771dde03bc00180c9190a105c245847f090e1b4a03bc0e71ac203b47478ef500063bcc03b8eed0ad2130c2638ef10832452423185851c8e16fc2b08dc28b7f1ef443985ec8ad33bcc0768e8f01ce358477a879710d61e14202444f81ce35840768e8f080b19646e1407781da3a3c0738d611de6132c3cb886d214e40cc6e1403f9dca3aac03b909f007d0fc672383c3a29a3bc2008c0e719c23bbc068803b22361ddc3c0906d10e63bcc42581b30a9e03a474780eb1dca13bc02d80d123c2144477885df08d6391c03f819900223bea136c0eb04d9000e7798ef7000600262f08ef480073bdc0048eef00060e246b043c1806a41b471443899df60e2477280ef19c203c47478ef30782235a1c4c07d00b63bcc1698795071221b474782d5a0da03b47488ce08007000c77b42858aa63bd203bcce11c0a3aaa001cef309e2034428880e91d1e039c6708ef301a20a140014009801201dc6b0828581d60a1203bcef7001201dc67080ef050b0b5477240779de613c403b8ee501e20a1203bc077078321b417cd06d1d210a161428ef1017a3bcc27880d105f21ddc3c0889710e6142c2618f870b0a171217cc2f91d1d0a1677984f1050a21b483682d51dca03ac07880ef1ac23a3c67082f9806a38a216ac2d31df50a1677980d10a16131c6b080eb24163b92004cef31dee13c40008d6101ce03ac0748ee500ee33847478ef301a2000e02a886d10d241b40048003223501de9058ef280033bcc77b84f101a201f40008e0b00ae06a4450879910d2227c28584c3098e3bc47c385850b8600362aa8ef480033bcc77b84f101a2032406380011d1e03b416a8ce11dca00d488d85bf0f01000603e8ef31dee13c406382f90a9e0f0441d800900aa00040068ce101de3b9403b8ef1098e0a14253829b05460a7c3478eab1a123b8203bc05519c201dc3c743c19de603443bb88690a16132c2638eed1de21e3c2458c8719c10be677b819f00fa3bcc27880d10782228482f88690b0a142c26184c705f10f060d7805519c201dc1b0c5f912f10be67c38ef0859b092c43f42ada396420214acb09055a033a12ac87f0ea107f60238bfb16e60f6c5d041bf8a32043c820417f8c1a09540fe8b9f004a2cb4351817f037e0bb451e417f97f21a8c0128b2d03fa2e7c14a8c4f19362e0c62e8c650a3a05fc0f887ab18de32641b085fd16e20b34820417f97f2009414a8c4f165a2b5412a8a910b960ccc407881111521ecc3e1817f18721a8c2d78025165a2b5417c854c82ff022c3f8840502fd0be6214844f2232372c637429597f21a8c0128b2d15aa095454885cb052a0ccc40787b305f206bc20287f11ee630e217cc2551522172c199881110fa1f0c8e7817f187202142b484291baa3adc2e78c64852b1a8c0128b2d04aa2a442e581f10f5631bc1b08ce916e210a420e85190dc6319212ac6a303fa2e7c12a86f116b109560128b2d03fa2e7c1e785b317f232a4637860d15aa07d417c86610782077c12a829516e242544008c7287832fe40fe8b9f05f219840128b2d079e16cc6548c6f0c1a2b540fa85cb23a642841d18b711902425478c8c7285f3009459681fd173e0f3c2d98ca918de183456a81f507e20f0c1e081df23a622cc85083a319a63a1c17c8b7087e30fc44ae41fd8c1a009459685cb135231bc3d590811012208c56a86170c4231cc13b81fc8c430bcc60f4617804a2cb42e589a918de1eac84088091046203c4548ad517f22dc47bb8e1504e231cc7cc86a90bfa2a3a306c7d9183d172e01980250e55167e019895885c7043c17140cb8066032a1c2c033070a2c7c5b1838117b9118e2cd90f68493118c1248261048e094c3128ec51df226447aa424999f618fc3248cf9049233822cece332111085e5d3823d18261d6c33e8c148407085c10180308b33172c88d405d94ee01722bcc12f1432455210cc21918510d2e1a586ce8a731be47d1810714ad145602d808309ea213a11bc705008e1c8411b420f80a6083a11bc705008e2ebc33a82370cad077e28a868b03bd14560ef84ab8d021f5a243c55d11dd11de01989de83bf077c459859c88cb2cec2bc446183ea3cb222ac9dd04ee2802223c4ed098a236a200cff11bde31fa1bfc03b22362b7406d8e92829b053461e42e79a0a12e2150c5410a9105f618f8fd282430b9c09040dda32e2772030c6ef01b900ce01280331ffa0a82019c44705420dfc019807902fa152a019c2a106c200cc0308abe80e718d403940ff81fe1004280859e888f00cc150806106c21932085c31f021500ce01982a106c31c74754843e80670a847fe82a100c20dfc223868d14760d84019854a86c30dfc03082a1088e1a341b08a3a888f018466c8c1c8543111c34591730541111e7f5907e87f3013c23042a19fd60a82194c4ff087d0a8603091ea82db08dc15087e50e7e3394282816c86030f3476442e3a04218aa137c82303fb3f2489441cb9526043c62841bf989e043c54841b188ca0d6208cc14f1645037637986f70955018603087171abd018608c8ffd004a018408c81b10e3a18d475480cf13c601dc06e41b182320bc41fc8b89039505b611b871d0b320a843f2867b0d5e1e3c0d88454823305b40308d62810f)) (q (ReplayFast.packedGroup 6 0x42da000cdc31de6004477b80031d1e17a427880d1007a05dc04c8eed00022d4c047400180023bcc06484c3098e34fc778400380223bdc00180c9018e20d40788d611dca370c00487b7001a0a6c14f80751dc2391c0d281eb052205d407c8f4e801b00243c380c7019220d46b080ed19c200d40008ef301a20af426780911dda3bc42618d3e8013031c064883505aa3582000c58500020024723800d02463582006c5850012391c00080e900ee3a3a004c00102de3bcc0088ef709e2000c08383bb02ca3bac1df81ab1dc200246b080e701d603a46708ee51d1e17242f483fb0f9e15ea004c003000205bc1dd8eeb020e05941df8ee100223bdc0d58ef309e203440048ee501e203bc7478ce100aa0f0490e4009800600040b7810702ca0efc770808107763bac16b80111dee06ac77980d1001233840768e8f0bd200fc1fd81bc80133bcc0088ef709e200d42b640019de6004477b8009004e35840088ef7001a02f400083891ddd003677980111dee13c40138d6100ce3a3c0768ce101e23b9403780030b86153c0068e0b0c5a3bac16880d480df0be444c40679de6004477b84f1000603442f4819f01263bac0378e0b00ce0036008800d1ded02662658b531235024e0088ef71de600fc4b783fb1dca03bc67085e51de900fe0088ef7033e3bcc2f484f10f92225c2e240279de6004477b84f10006034407380eb01d233847728e8f00aa17a401f806f1dd60fec168896f0f92009c2fc896880df067c316854f00cf170c44f87d3037100fe77980111dee03a474785e901ce034470582f70f9a41b4037401180063bcc068803f01e63a3c12780931dda0264670837f00761ddc3bc877d220a1e143e780111c8e040c48d8067037235842ef80eb209a3b942c283fb02ae3bac07d81c0820703cc74780111c8e01de0b88dc28023024c77680f3013233841bf8777107600440018ef3020e059c71a8076813303cc74780e71ac2121c0a5401181263bb4779816f02060044723816f01263bb4001803f01e63a3c1278ef301a233841bf803b08561ddc3be80671ac244143e780eb03723b942ef83fb209a3bac2c2862d02ae03ec705401182de024c7768003007e03cc747824f0dea1bc437b8ef301a2031c64281e119c201541bf842b20da358407580110132026c77287df19fe3b8477884ed0d8907860b7814b81263bb4779810381de039c7728d610996246c3c6887312763bea049cef5012633840738d6101e63a3c243809319c2040c77980f31d1e000c01f824f21921f2c3c285ef012633840738d6101de3b94068814b011e078426384191de1093e0ce819b1dd607063168e0a8207039c6b0803d1b85024e0798e8f007e3bcc06480650206382c0cd8ef50bde024c777841708fe1224037877d0f9e2544243826d1ac1024e2ac809282070194079803f0006040c0a3812e81e703cc77680c9018e0ec477288351ac203b46708ef30382130c2638ef10832118c72381e1024623520f0c003018e0a6c151829f1d563b840f08053132a0a420e0ce910ef21e1401a80d10f16023c03a81231c8d03ce06480c7106a35840768ce11de603cc723842b024705d46e140f3818e032441a8d611de6132c1d88ee501da338403a878a80ef1614091407580061bd437886f7018e321414d829f00e900fe779854f007e3bb40798ce115ba1ddc425903103663bbc2b28e0b00ee3bac8ce8dc282471fe477840f3807e3bb477980ef01ce03b40798ee51ac23a3c777807d0996159470580570336047e1778efa81e700fc77680e71ac23bcc265854f036621343c2844e80eb1f7c770406fa16e338201fcef3007e012e2798efa807f3bd401f806f00061bc437b8ef301de03b47728e8f0bde012c2b8841709162b4c31d82ab1df5012e0768e8f01ce35840778ee5009a153c00186f10dee3bcc0638c8506ce040c2b285cd1dde01d46e18177007a31d477884191442012c0f582cf05822af44ae8a4280df00fc0018ce100de03cc705836702060dba079cef300de3a3c03b87b110e6265a03bc54f00ee000a037c54f0006032406388351ac23a443bb884b206201bc705807785ba1814723406f8a9e000c37a8ef301920d9c081856522aa3bbc0e381c108d2415c12784071de20ee42b5811e807f153c00186f50de21bdc77980c9018e321477580771ac201bc74780ed0762338477282d101aa068c0d38e471c1615947778e910eee212c2349057080e3bc42318539098600fa06acce1006a01f4068909280df3bac77a806f19c203bc77283fb05a2067403b8d611de617bc03e80d512ca255407988fa80df067403b8d6100fa153c0018ef301a2015401a8ef50bde01bc71487770efa40c445087cf05ae0f740b989510246391c0b78e0b077e141a03bcef301ce03ac0748ce11dca3a3c1fd819d133a3bd2037c5ef21b638a2001cef500ee33840018d6101d23a3c77985ef01d63b94037878110e61e5477d40038006032406383c31d1e0ec4772807719c23bcc748878110e63b4c77d41bb89da3bc2001c0c90006031c1e18e8f07623b9403b8ce11de6130c26384cb1de23bb4889868f1df613cc1698e9103761dda1e1c07719c200d477a80031de617bc71487790efa1e143e781731c8e144c77684050986131c1e1451380ee338401a8e290ef21e1477984cb080901de07380ed1ac2) (q (ReplayFast.packedGroup 6 0x216853886d0f2d019e0098d61009200f477b859b1ffe04042818e53130e12f201ecef30026358477a85e1007a019c0c08e8f033e038c0dc88eb0fa5019e01e80131ac23bcc01a8ef50bc216ec6e1851f09ae13647768f090a7617cc53c403d80263584779803500923bd42f084f11b8600040b7851f0986135c77680450a7600f4285886d209e40fc85388850ace420c21984390b063bbc705840704661404283844d13da14ca01ecef31dea004c6b0816f093a00d428f84d71dda370c02284c320f617842788149015e02b407180e51d1e3b9403382b1211a382c7708eab0aaa075c1ce85210b1d004e6e18013007a3a3a009cdc30026391c0ba80028027021401a8ef70b36338477a80891dde140c0698ef3000605bc7bd90391f62004c7054089810a00d477b800119c20224723800302de40e40a182948113107c6e181750111021604680c90a02021477a8dc300023bcc001816f02ea391c03380cf1c16026477b8cff23be166c3538fa701cf426c0b4409981b213c42aa80988193107c6e18c850916013400480030f1e26ac6f784d502ea42bc723813b0c1600ac0838650811b3bbc77a8dc31de6000c06c816f02ea391c0338e0b0026032477b85e1011903262cd850308ce3ec2009c55909de370c0008c850bbe023477b859b025a38d42f88169059600b400990f71f3e069c8a983b51dd5023627781a901f5019e81c8f910202458c2f9405f9b8600f60bb8002806b3bd46e18ce1006e3bcc2f084f123b9005e8d2911a801310647158f8680073bcc06c8dc3007a3bd40048eed0a76246c0018787002e017a004cef31b8600f401a8ef1098e13b4004403580ce105c77a8ef31b8600f401a8ef70bc213c400491dd098633847c3804d091638aa01ac0671dea3bcc000808d1d1e17bc01a8ce1009a122c03d8103028102360338417000204b40448ce1091639ac4d540899b8600f474880c909863e1c2318585011a391a033cef51de603646e1803d010a3bbc27780090986131c7788419028e3a3c033808909a6118c3ea91491c8e151c2c280e719c202342cc40e7883226a43b040899de63bbc2778ef51dee154c2f0821723ba1444670886d091e413c0738ef880cf3bcc77a8eef09de370c01e8009098e3bc420c81471d1e130c06c80671dee15cc2f091dd19c204d409140678a9e3bbc2778dc3007a00242638ef10832130c06c80010a06134c3ea9149087a04b474f868f00ce0b2c77c837b1d5642747708915022e123c044414789de370c01e8009098e3bc426180d90bde17b443787cf037205cc0cf8e4708c63bda091cef31dea3bbc277854f083200047278ef902463bdc2f0851110da413c07341238a06019c21e411799c23aac4de8ee48037135c0008c7f1fe2000408b84d718fe106435e805108be048c2d6801a8247000408b805109ae106422f8ef31dea31fc35e81231dee1784278814700373fd400d41479dee1ae42a78dc3190a1614295815f0b420e7410188f10302382c24081470af1048e26b841908c63c7c8a4411789ae31fc7f88f1281133c4c6b080d908323bbc2778dc30002013403d845909863bd404481351d1e196484b87968113153c77780011c1615cc6f98503025a0b2c0098415034e391c775859b088a21fc044409980fa370c00080f7035202647b041038aca1e3a046cdc302ea03e43bb8779220a1e140ab8dc302ea00040d281a31dee3bac281887f10f60232070c0e121e503ee07b876481e7159c4728a2681e31a0436886b308ad01de77c804d0bbe3bcc22e84590c3e130c284886d11b222c412983e30cd5012e03b84170096122c4a082f108fd03be26184c708b201446b040ed8bbe4772025cef319c2037c6e180370bbe446c3c0887300961442074cadd217a111a03bcdc31dda3bcc0008ef501d2382c07b80771d1e066c13c817702e2358472386670bf501de6e180e91c1603dc7768ef31dea000403b8ce10286037c875864280ef03b40e180ef01d2382c7768ef31dea370c29d878f18123bc42aa84c51dee2ff42f8807681df03bc076ceed1dea370c29d8a17091a3be47c58637145103a67768ef301d203b47ce80759dda3bcc77a8dc30a76177c6708add00ea1e0424d8873088e3bc433d912681db3bd46e1853b02de070c0978131142e03d46d38a2714521e840c7877d1df22b742468ce081d31b842fc8e8f1dda3bd46e1853b01d2051c0768a6d01df12344d940ed9b8600040bb81711ac2391c02480a50cce40e403b40e99b8644bc4e381711c8d00ee01d8e2881cf1894236408f8916338406f808e81ab32143ed40d18986135c0dd850a806b034c74880350efa3bdc3e787e8811b3b840468ee481933a4406983e8818f223423840bd80f2049204cc2cb019d023e26184d71de213b439e403581c600d474887790efa1e143e7808f069e05cc26183f08127153c2aa847f0a0a3bda03acadd0f0221cc3be88430afa111c2a780748123178477b85050bb901de270881d20f501d63c78ef080df2b74262840b1b561de2033c68f1dde000406782cb1df6189427e8a9c807f03f40bf402780b60004727825b1dda3aac20480450a7606cc426883f20161d8c21b81f3022d00460c4818b0e962b0c26e8760801b00040e4400981b22da4047400389960d12000c0011ac2039c67080111dee000c7478ef31636) (ReplayFast.packedGroup 6 0x3bb477a855308d2214482787cf10da00548644035800e3bc420780091de617a407184f7098a142c4368013209e11a200cc16f18fd004e1428008801700dc714906f12a100260038ef1001213b477940099df6002402f8d608013002477582df033a001c77880831b86002c6708055006e40b2005c00b1dda002477582df1dea3bdc0d780131dde016c779819d000e3bc4041800101c617bc7b3863d10e600560b780d118fd004e24582fb0c95002e77a80071de2370c29d801300ae002c7058015098a3bca00ac0071de2102c6e1804508662104423883b0f421294089858502de05c46f28e4680273bd40048eeb0026038c7794013800e3bc4041819d05be004c670840b1b8614ec022884f214a32743cf90a720aa1f2421984c309923584024851f1ca605bc14d80e1144e3b9400a83eb09c63b82009c05501b6206c01d40099dea370c77985ef0012338401b91dc80133bd477985ef01c63bdc0038ef11b86002477780131dda1314042801a80273bd47798ef71df6038c2f780091dde001c778840f00323be4247801280371314819401980323d6a009c0071de23bdc77980e31dea17bc0048eef081e01940098249228a0066827886d0bd9004e25586d28013000477d80071de2141400480cf10fe0b2c1728ee11dca1e544388473113a3bb4361841709161702004c007000221fc66240078026358401a80490036001c77684d709160022003c03d02de006c20f85010032391c0038ef7034a370c07c8ef5008a14ec513879b0f4a4414424888902ae05542c283a509723ef42618ef30bc215f421c85830a9e07540b69126807b006c0098d61006a01240038ef70032391c77a8dc30002029426b8f091de63bb42f0853b007a15f42c1854f0aaa1c940258e0b00ba3e440b88e8e807b370c07c88831102402c8188a27210605c4035401b8026358401a8049000e3bdc77a8dc300023bbc2a9801b014a130c26b8ef31dda06cc8cf90328037001c77b8ef51dde154c01a8dc30032391c07c80131ac205bc0798eed00363bcc2f08217091e3be4312865d145e17d462b4035800e00d477b40079b86006472380f90026358477a8001007a130c26b8ef31dda019c050800719c22b7406f87790c8620fc0b890331d1e3bbc09681c90286159403a8b0c800f00f40098d6100ce028426b8eed1de6130c77a8dc3000e3bbc8198841214e212c436905d0f2e01ae7058f9d1d1d001e01e80131ac2019c0508dc31dea135c776853b008a3c2426d84c3000e006472380f900d63aac0448a2714da1e9424688491df2188c21c40899de6130c03f8dc3000205c474781c9026a382c02b81a10112098408f8ee48113370c7558ef51dda14ec7848ef90c723e2c3118c4b172a03f40a78fc7188101ae01e80131ac2019c26c80d480cf370c0098d61007a135c7768ef31e12136c26180191c8e03e40008c8500ce028c0b7806b05ea3a3a033cdc31dea14ec02280230092013c6708eab15ba1de441f900b206610e408a8eef03ea275455d81430c2a1ffa01ec5031b86006472380f90026358477a8001007a3bb403380a9014e394c0b7802319c2289c13184b90f3602c42c2913880cf00f477680131ac2000414d806700460124027843d19c23aac347812d05960a0c77081d704f61fac836808c80cf00f477687d50a06370c00c8e4701f2004c6b08ef500023214052816f144e1e6c882806b1d1e062c03384bd093e109c2c28157016206840d186431c163bac6708c910f7101ae6e18ef50032391c07c819904f23bca033c3d5190a2b2201ec0131ac2000464286bd09a6444c63f83d51591001e00c80131ac23bd46e18001007a164c03580670a76001a035c03d0b2600640098d611b86000402280079dda135c35e80072225019e1d28dc30032391c07c80131ac200040338e8f00d61edc836879f0112044c776816f23550226000812d007a370c00c8e4701f2004c6b08ef5144e05bc0448ce1011b2b747794089809241ec28f8281096626547db406b800200f42c283a51b86006472380f902b6056405f81a102de382c7ce81cf1de603b4670403d874a140c00c8e470026358477a8dc30002351477680450a76019c747812d007a3e7c7de84bd005a3bbc77984c320662104424884b0f0241740d98add1c16153c6708135025d019e07c81711c3e1e9a01ec68f1b863bd40098d610a063514776853b008a33b41d280191c8e03e4165828d1dc200f4089879b20e6022413e81d303ae0a6c7558ff3012d00f60098d61000205bc01e80a5004643da01ecdc30032391c0b88e8f002635840b784b5007a1bd44ca80cd0092013c132403d851a0f2473882e507f241ec1324019802635840008ef3007a3bdc281859b019e0b2c00c816f1c6a05a400f802d020e029405184451b92130c14d82e51df63b94279908e80333bcc77a80131ac200f477b85030b3635147768dc30a76011400080cf00ce382c07b8a270f361e94839884b109241747778f8723be130c2198019011205a40c08e8f0bde01aa044c68f05960e94146827f1dc1019e01e8ef70b36140c0098d61000240e40808fff0302019c1b78bb906360fb41b940678026358401e8ef720720604747859b1ffe04042818d451dda00040678ef31dea012403384c309b60224222828d04e502266e1853b008a101c20f84331dde)))) (q (q (ReplayFast.packedGroup 6 0x10fa009c0130456004c10f86b30b56005400b89f30d6619da00bc16100323d5a00ac5ab0d66004c00a8e950b36005c00cc7430dd60f1a00bc5ab0d66005474a84af0e960f442e786890129004e00986b3095e20ba00ac7011b45004e2d586b300261d2c1db83b302363222009c6b31c4e1ba44df821f0b561acc4be84de8023009423b400d8dfe088a005c6b30da100260c889f0800f00bc011821a80073f6c75c400180123a3c00684c300163bb40018ef3000e3bc42638d6108fa105c028800119c2370c01b80df22361de4805816f08de391c07c81130a6e2b0c22f400d800233846e180371de6037c88d878110e6001c8858ef08017370c77a853b000233840038ef1006e01bc77940018006002474780071de200047798ef50016013420b848b00f604d47058093042e003426380ef08023582006cef50006002c245841700123a3c000804d00f604d47058093000e3bc477984ed042e003464d807704c203c2006c011001a3bda008c0030016122c77a841700123a3c000804d00f604d47058093042e00940038ef11de613b46e185e121062c1c1ce8c010f6237bc2c3887311123034723850b0b02043c06c8019186d0036001800b0916105c6458ad280173bd47798003000e3bc46e18eed008a102c262853b0866216c42088470b0a20ec421822d0d1e002c2468ef901fa160c2bf85df0a9e0242005cdc31dda01140038ef108163bcc2628ef50a7610cc42387a100123a3c000800b142e2ff409a84e11c1603dc513816f0fba073a005ceed000e3bc47798ef51b86011429d885b0b0a13140018ea31e1213040488c008007003477780071de2370c779905710aa1e040018ce1006e214a001c0071de200347779057209e21b44288843109a20fc42c801100123a3c00981c30bbe370c0b780031ac2060472380f90312062c779800b081e13d404187711ade3bd400d857d0b02009c77685371df2482c07e818f1dca1a3c32e87b904a6129c090802d1b6d004e0048e8f1de6002c00a80df002500560038ef1001a3bbc82b88550f020024747800b1b863a5c009c59119c10046006800b1dde002474780071de2370c77980111f22338401b80df002d00460048e8f001600042ef8f9b1de6001c7788eef09ea004c670400d80123a3c008800d0002073a006ceef00220024747800b000e3bc427a85df1de6004c67081350019004e0048e8f000e3bc46e1803701be03a488d8eed0f0221cc28584c3098e11f46b0400d801200347474011802233840b7801500063584779805100263bb200acef5002233842a780091d1e002c6428015006a070c09880611b4e25cc1b24035806a002c0828dc3006e05bc0048e8f000e3bc4777840f00b6020c0018d610302391c77980f901be004c88d8eed0eee106c3af81d3006100d677a87390a3500660c08d60802b153c0088eef002a05bc0048e8f001600040e88019227e04cc4b9802d01ea0d4c77a85510aae33846e180370a9e001c778840f00b6020c39c8ef3018e037c88d87770ef2212c3af900b228a181c187811311a615d42bb881706aa2db200cc0091d1e002c000854f00223bbc00a81d119c2370c01b816f000e3bc4207805b0106049c00c80031ac2060472380f91de6124c06f841b22362114018401982de00640018d60803325cc7a680091d1e002c00081d1024e3bbc77a85510aae00446708dc3006e05bc2a780071de2103c27a805b0106060472380f90e723bcc2498499018e037c330911b0eee1de43c0884b0ebe402c439914503a6181c1878113122e1f1c2ba85771146142c0ec8c68802b05bc0048e8f001632140e185b3026204bc001849300c200b46b0854715860bd426e845e802305bc2a780091d1e002c0008c85026a04c409780611e9a007c016807b0b221a347ac8015000600446b040159dea002c09780f5000e3bc4777840f00b6020c6e18eed008a289c29d87a1092219b451489e70ed21a1475581f31449002e7778e0b018a3bbc0038ef11c16002c82b8dc301ee001c778840f09ea3214426885110b23eb42538e2d05ba46743478ef71c8e3bac6628229077a1d3414c4013800e3bc456e80df0f0221cc8f0400b9c163bcc2618dc301ee001c7788eef081e016c0048e8f0106000426384c51ac23bb402886bd08de391c0d0800b01ca3b9415882b71dea3b8475585591f5e075c851400b83423bbc0038ef1001640fc28a8efb05a60b6477282b11dc1002e0d08dc31dde03146184009800200240cf8ef300be038c2f48d61002a3bb400c84c318fe05bc0dc87cd00263bcc02f8d61002a3bb40008019098631fc02880a707aa002c0038ef1082e03bc22d85b70239006600580091de617a42dd81af06c2002477985e901c6001c77884f7033e020c3b6805f1ac2005477680091de617a407180071de213dc0cf8efb05a60b647728ee10f4605bc2878d3b0371004e77780071de2103c8278ef3002611a200ac00b00be35840048ef30bd2001c77884f7033e370c20584c501d2338401280450852038c285886d10de429c3e784330372043c0b787dd160d002e0048ef30bd2038c0038ef109ee370c0058eed008a102c262850b10da429c80d8ef480170054777805f1ac2002477985e9033e370c000848b19c2002c0478018802b017c6b080091de617a4071819f000e3bc4000840f006a) (q (ReplayFast.packedGroup 6 0x378c22082e70a9e34cc34785b922a600140c18d771a9e233c8a087ae81bf009437d80df01c23fa451a8711004a01fc04180811cb61744174801d03d9038e01286fb01c306140c380e081bf3fa403e8083010235b438f80df1e85038600e874a81bf0e5c0198d7e81b71d744a640d581b60f5401280d481b7009400e80db0d0e1b3206dc93301aa36a41e7807d010223d447c86cb10521ecc4c180d99352241206ac01d1599034e03f807d1c720022068c6e3134d033636580c9804a24fa062c01d22c9030e0fa8d6a810b258c371896880631bcc29485250a4e1e0c54d8085006102fe11e804b03aa02c4392875b017e030c3ac8c451d7201a40318370818708cc0588423188902fe05f875b237102fe02581d5008e02cc05a84ff225610b41b58337059902d60588c4481671aa4023404b8e4a00943ac804a81631d64038c02500aa07d4392804b00e2011c347809506160b840594071804a01540fa8725009601c438e875b205e02c43a886a921420f6401d9081061a2024170882317d60cfc1d540b192ca25a40128055053604445f6803b015f0114024407182de08cc3ac802500aa07d4019818f0686238404e829b00e202bc0588333101e22a46468f3701671d643ad872517d61c1474440b182de08cc38e8759004a015430f810f00061bfc41e8f091d4609ac04340af80e21d64012805503ea05bc119818f00660a6c30f842922120574117803b081a0e546ef407182de08cc3ac802500aa07d4019818f0686238404e875b0e4a0164038842905c6000c2218def11a102760c780330e661b6c36b8ca480e305bc02c802500aa08cc0c780330c3e3c2400187d700e2043c1ae4071806628dc1ca868b1d8901460658071165101360088091039a3a740da8233139900b63a28546803f04645764015802a0c6474f40158846151400f8ea308920054225843b0a461bfc17e86b50082265438d833701623c3a00fc0410471005600f8051009a0054057802d0e46148c37f81fb07363592028c04d041201046678523015e1bfc7d4801508b63a8a026cea3003e37bc04e896d22ce14140948015015e01042919019226a105c74f803115a61d1409e8051009a3884164887b027d0276059801f8a8a0054057802d0e46010429186ff1d3e0274751891d12e61d14225801f167a02c2059c0b300820772059c041015e0cf400a802d0e46148c37f86b506060b0c587842308420a640b38300802b0e9c70380af123a183c29180150ca60f9a058c61d03f6008414b40af9d4602bc18e831f006210ec23c87d6815f0c7418d802d0082148c2a38745041e3a8a016c02d1d46112c1b440a98d5e45fa04ec43b1d4500b6016831d054200b418e831f0dea1abc510869e80f70cb402a402d923a186430d80411d4600b4095803100a2084a016c52312e63a8c48e87230dfe01ec00f844b10ad007e391812b082614bc2b7810b005a007c01590e901521224057873f0dfe1d0466580b1088a139404e919109bd02763a0873f021600b422284e502561c8c04e80cf0166039a058c12b021602c405981ef02d102c620980af0dfe332c373812b0056042c18f80b11e82352a058c73f0e460df4752824521e102be09584130e4643a42448723025614bc64f88b302f902b68699081007502a623a90e90a5a15c2053c0090b3a0232052c87b0ea1028e0e38f38810f0294051808718f6011a052c0a50aee1dcc0538047014602942bb808701fa02a43ad86350dc61c748e98bc712f63aa402c80cf03e204dc64685bb0272228a054c0470146030c04340a79352029a052c0251352028c04380fd008e099c05280a78eb60eba052d1a90dc61d6c5e287ad0186474c5db8a63021e0902051c351008e428405187590076009402a830d004a1d6402a875b006603f43928e891ede02d406091eb058e0162051c0330846009407e87250eb21d6c7448e67188a00ec7b780b5061a41d48f54087810e26a454f408784762e340438423010e028c392801101fa044415f8313004a0fd2043c0a30e4a011c07e89c9004a1c7483380a5057e021c8f68312814b00948338a1b0e4a00448508313061a330c0f891a300b1028e1b48047171a16bc0608377014a028c21a8314814b009400440a3808e1c7430f8b8d0dfe1c9400880a301fa01640f88b4919861534184830d087605340fd8f7b014a0c0404640a58e3a009410d825f04ae096424c40a39dfa1c9437181248133033c3a882e50da1025e02984ac812b0c145b64093871603f46464091804a0e8a047c4ff02d502367ed8a010eb627ea044c1f1070d02161ea819480f7184c25d4013802608c203bc03305b501d629f8fe080e300cc24240378e4a00da037c5ab090501ae019900080cf00cc23d406580f21ff2030c7190571017e38e85a480bb0f5418b405b8d66089a02bc10f0a32053c5ab87ed1cf5005e00b8fb480ab3a0c7ed8b24809700cc11a404583ea18041868277210235ac323880f101201143d988b71046260c6d886970d3244a406b817509920b7c27c81a320a1012613b8033211209bc404403d996633ba01dc6bf1fb62e6a01bc01103a900267ed8008806b16c41c740278e1e06fa011c375147d006e1c08b728033287c89e89ce802f1aa41a58ff2802b1bf41b1401380e2004c37e8c9908a61bcc37a86ed0c220e4c0b18c89095e) (ReplayFast.packedGroup 6 0x3a147fe854b00322f9a035c08f060e43c2027c06b009e0ea4033c0670eb626a45f040678e4a0094033864f0eb62bdc5bd830d0fb22ab483a81f517ca0b841b68be2809f01ac01289a90fae013c03f875b16f501fe3598725004a019c186875b17c229145f182e103ea468c556407d94aa26d2035c3a92142014e1798046809f1d6c57b40438eba00ea01cc0430a81008e50a8019946a00143ae8a39135228ec012800900d6241c4ee80dd0032008c51f804f13f200e4057808c809f446484a40398dc61c7471d86350362017c75480cf049a2e2a011c75d1472006435980251352037451d86e3146600247fe807f116628c485086610a3a27e4185870f1e6645dc0bf4019804a1d7451c89a901ba277401c8a3b0dc628cc004806b0032008c3548ffd00fe25fc51890a10a3a27e40488ee91aaa17fc112817e804700e400c8a1f004a1d7451c89a901ba273c51d86e3001228fc011860116562dac35b8a2880731d7451c89a914761b8c5198025001201ac2d98a3513ba037401c8a1f00a61d1c3548a3f0c0201b404681f91462147477489f90c6a17da01cc0250eba28e44d48a3501ba16cc004806b00fa200403f83cf0072013a03fc75d14721b8c5198ffd1462147401289a901ba28ec004806b011a0d7c1869081124605fa03ec005004a26a451a80dd13ba28ec004806b120e28fc144808d08aa011415683fd014d014e012875d147226a451a80dd13ba16cc51d86e3146600240358a1f00a628fc036808d079e35c45ac406da102239c4f74053946a27743ae8a39135228ec3718a33004a00247fe8a310a3a014c6cd826b06da27e44b0817e80a7287c012875d147226a451a80dd14761b8c37f86e50dce28a43a78f990d3e10bc8a481df1905013e8508f190122320201cc5b9060e0bfc01c804f00a613a201cc6ad06f213ea007cb1114a2022c54c4005800a1d6c007401d8aee1cca007c00f000a26a44b5802512620074023894300720b1448c403980fa02044c187f7169900760128931001e00e44d4896b00fe020485086ab129a030c48c400f803a003a01cc0050eb225a200ec00500660e0c4a1400f804a24c2002c005010a23f2002c01d000a003c6d488f4803b003c00e803900da36a406c406d80fa02044c187f714e500e666c8da911ed0076012891319d624ca002c00f000a36a447e4005800a003c3ae8da912050016007802500721bec002807f010601f400e809b0b5e263c2f985bb00da22542c6890d1272253c365882b0f86027a036c025003a026c00786fb0b5e263c002807f0f8a20b403680a10d96199449683990011028603f807d1212027e67e817a8137003c03f808301361f043df880d1fbe208c04f858d0b76364204fc00f004a00e4002890d12c624e44c586cb021e253c6ac83cd128a0e5c1f0409b804a001404288f301a623fa042cda9001d01b649886cb129900e601c80250dc6434a01cc039001e01fc03e832700da021404d894d11fa0f34062895b1c72043c3e088791e6a1dbc4af409b8eba0216371809b00da161403f807d010a028440887c31c72027a050c3810dc6328404fcefd0005026e01c800f0df61b8c04f803b128e0f3404d8e8c813f00e406d8327003a003c37d83cd131e026c3ae894281373b242ca8e3a80db0014371890f000a1d744854039800a00e403686e30eba243a036cefd00da01fc03e80250dc601546eb800280db1d7401cc00500fe01f4485802512621b2c41587c31c723bf44ad400f92ea003c0688005122201fc03e8039112a1f140bd81af1e72264c71c80c8807301fc0418cf70b1a43e44c9400580fe020c00280390b6601b43f98fdf104622d404d80cd134e254c67b83cf13261bfc4d48f19136e26e44e0406d800a01b4495807d010226a44db8983019101b6036809b8dc600e2036c0050142262405b808300fa269c04d889110c622dc03689c115420a1c3c189b70172027c268842f13ee264a036c00502de171c01c89b900da26da05cc03900fa020405d40a1816e00140b785c7007201f404080a1135a26dc05c89a70136224445b89b913820a1c05dcc791bf902e605081611f9a1c7c27584af166902de0028953000a00e4066882b1126034404dc00500fe020c67b899304d229ec4cd4039800a25d4007c75d1361001606a8739000a1d741d08902800b001437d800f12c6009400e888a801f25a451a8919000a0444012807f010601f40408931003a00e44ad8cf711fa223c44888790f66260c4b587150d06257c2868575148d00166c88fe9000a28d406f80b909d641dc38880250df6003c05b85d720fa37447cf809b0b460c9205bc005146a037c05c84eb001e41dc38880250bba16b405b84270136136c04c40b7884a1bec03f80810df202dc01983571ca902de040807f1cc60c9415a8e4309520a9c89386491cb1003e06f8a35000a02e4040807f1cc61c44012800f016e007435040b780fe0204309861b054e449c72c86490c7e390c730835b049a00cc72a400f817213ac83b80250df605bc00780b700fe02042eb8d451cae007417a8e371cba36b413c8e5e817341dc38886fb00fe01f415485d10d3a3fa485c887f0faa165c04d85dd1a8235342ae8f03092a351a002c711146a1bec0028d911fd208a485c400581be038c83b87110df602ec05c807d010236442cd846b1ffe))) (q (ReplayFast.packedGroup 6 0x2f5c119801d11c2202c452802515ea01c41c2805903e20cd2056cbdd14120cac004407181fa198c1e980708037006c54540ab80360532053c01b04d5018600d8060814b006c87740a38036231a050c01b1199027e00d8a7c8137006c4744099803637f2046c01b0445022600d8f1880e7006c8a8406f80363a32034c01b03cd019e00d86f880bb006c3a54035803600d2015d0a1011a0d04023802b12ce0162015c025068208cc392805d23d50086228861b0056008435680a307ca027c067405d86821d6c119805d14ce019c5eb8afb096e012402386ad141e3d6405186ef0de63adc34f85030131019e1a082330eb6084202ec72500a30094028403f8c8a00fa01dc009187d006e1b4868b0e7e1b3200bc033003500263928009002e3a2400480170076017430f8047003a238445280fd0e4a46d483f8029234614fa01dc0091b05005e01d90a1002e26a4037403b802e26a40048067002e0024012803b0c6a2004181806914a901be11980090ab5019e119855a807701640f8801d11c2202c01987251cce40bc0848eb8802f002400b80bf1b05005e0048725009e009400e88e1104a019c31a875121420f6400b821f00de0e441388e670eb200ea037c6a90822082a01dd1290075005e03390a1002e002401440698d5a06b2033c067003a2384452818f00121c943ac875b1d1201bc2ad8cd5085217ac034406f8eb20074470880b0066009485089ad011202b2033c009135200a662280b10ab50026027800900e60074355875b0092237c7ef86351d5226a42d986e302a21d3c2c480cf01361eb42dd81db00de00a403383c50b161d1c0a4897d0319019e0338ba8805300a41e783c517c101ce75485b30dc6011c3a886a900160dac7a18255038a092c36883cf032501be400826b01d61d0c0cb400980ba26a4050801d11c2063c0398081004a00243ad8a6714820d0c52540099ffa01bc0508635031e01cc2d88025013610c45a7800880171ab40058307013102864d4823300e60094371875b00922d1457d8a6717c23ff408783af106d01ce012807280df00940378073806608cc4d480ca80df01bc03989a90466009464b407380de020402780730dc6009402c81f1003a23844d488a50ea20fcc0fb83910eb60282039c04f23d901be027807323da3ff402e89a9046601640f8875b075e01ba046c233142101ce02c81f1010202ac371804f004a26a4754800709720294023801d11c2202c03990810119029646386a91c5d02860498afa8103013c304407d8d3e002c2588a5480df1b8c5f08b450616020450791d314cd013e4d4804f0e221c7402380030e3226a438d83cb0045000e38e8003017e02ea001c0a70dde000c037871100fa41fa001c7110e3a000c5b687110e3a4652001c711016e02e438880b70e36316400180a506161c640bf80a10bfe07fc4d740b7816e1c4475c40b7935202dc05e87110e3205fc2ff85a70a2e029418580a10e0632b205ec71123d502de388871b234d029e05287110e3205fc050871d0e361c0c37685e7014e02dc61f8b63061602f465685ff1352316a05ecc2d085210bc7738c5a816f029c388871b0bce028438e86ed016e2d6c5b68b6716aa16f45a880bd0a7a21d47ef881505e62dca05ec429085e3b9c5b740b780321c4438c817f017617fc30f80b7014a0c2c053871b0bce1c0c2de82210fae1c44179875d065d02ee38889a923d502de05280a70e221c6c2f3871902fe028438186ed000630cc05b85ff017326a463440b7861632b4214842f1dce31a2057c5ff0c0631c2053c9a91041029601287111ccd005e340801681431c6c38e80a1017e26a42f140a18e221c6c050875d009215d45ee40a18e361c4460880a1041a31a2050c0af0e221c640bf85ff0e360094063871d16da0c2c0018c590a2e304409287030dde02840ff80a5201202f4053866110ce1d1407f40af8d66029e38d871119d63042052c71117de1bb4388871b1822000c0528025018e1c745b6830b18b2179c38c817f0e0617fc7749009040a2b42052c429085e0c8463440a183ca086204fc28b04e501ee3ac807a813b16bc2738f28812f31348408b30810f1c2c14940719fb631240bf405d8eb601261a489a900ba00945e58049179a198c3928aa915e6167c1a189db11c20072024c0250f3a2f444d48bcb15e6167c5d283d3008e03f400e88e106861b02002c005009101767ed8bd080ab311488a401d831e00cc3ad87592142007404b80250c6a0154043832909fe2fa40388aaf04d2000c04f809d086207c402e902e813f1d643ad832917d201c45578269000613fc01280550c6a1c74392803315fe272c1a3840317be015c81740878eb2025c0c780330eb62f543838733010e0bcc7b740978eb6063c01989a91ffa009404d8733051e1c1c65a8ce517ae2bd419c80971555026e04386a9028a0cea04bc1f501390076046871d0eb200ec3ad818f0066025c7548635019e071c3c48b790e0e007204bcc7b16ed011637f80970a9100160028044811f00144c6408598762b0413b8b928107175412a4081821e1d5c1984019840e0062027c2f30fad00664d487d70d16013c4d487d70032409c35a86b30e8a00945918c6718c62b3c0fa8e8501023ce46e084bf0baa02943694081985e310c5958a8700ff474c0114019809e26a43eb9027148a) (q (ReplayFast.packedGroup 6 0x12843008017003e007417680b6803b16bc0fa808b158a2daa00bc9a9000e02bc01d8049008e3ba401c400d9352001c00a86e30d1e0064025802b0c02005c057803b0092011c0068ee9013200e200bc9a9000e0054371868f0032012c0158601006a008c018801d002e2f0402b40358152318200fc035013e2e1c00f40358942147400f803506161c3c87c8220803f0c340a78f7d111e225445e882d0e0632cc843400f802a009c00c804500b600ac00480250c02247c028809d0e1e14740118695001e014c00f831121b9003e00a80090032009c022805b094200ac012891f004616bc493806f053a003c0318d7f047e0042031c2ed0121008e4a580228057006469e83ef0e3a00cc01280090c021d3c2dd83390056458444888b7118a018c056402b813a027c01581f500d9016e0048601002a024c032807b0b5e016c044806398f6008a02dc51d004a01fc8738ee9104e0204211806f00b21cec01b4027802a011400c8009009601ec012807f00ca01dc29b804f0a3218043a8802700b202644ae80810c6a3ba40444027804a01fc08783ff004e00dc1f78088809714dc027875100960c8c3ba86612375012e29b804f1d5217cc2dd87750b6a198410e40459d6e02347b9805b127a06244714015802a0da2020c75d0095005600a912b003100564578ffd002a3ae438d804100ea01141798008808b0c8c031401585e63ff406080750e36148c00a861f008a161402080090c5e1284035868b1db501ae38d8523002a187c02280411dba10b403580b30c823abc2b182eb0abd01ae27f8a550629018e7c28f95102901067fe81f1004a399c0fa805500c6010435a868b00d60c0c232408783ea17fc04383690e16153c31d830d0a96004419688090f8e1b8c05740878e1617fc0fa830d1d72145c0438f331146198431491170161010e021809a8043128403a4007800e0082042c0070109003e003800e816f001c4ee4023800e008a00fc007003d02d600381b48167001c0bf40b1800e169a057c0070bcd02b600384cc8153001c2e340a5800e25c204fc007173102760038b1e8137001c5c04093800e30a2044c00716a902060038ac080ff001c588407b800e30b2032c00717850186003898480b3001c53a4057800e2922029c00715d901460038ae88097001c5a54047800e2d6a01cc007158d00de0038b92806b001c59b4031800e29aa015c007159500760038a84802f001c52c400d800e2a02004c00717f600941c58017001a428400380250716005c006800915262dcc00e8c5103963284408887d0eba31b437180191baa001c3718009135200842178c3b006a026a00ece89000e00941c58b73002e00343718c9b0b5e006462f851d135201bc0108ad71dd202bc1cf817e802f001c00b400d800e00941c58ba1061a0024549875d18da1b8c00c800d1936317c0118c7b1eb207f43778b270e9d003600386e3003200941c580091526015c62840099d1201fc003c0090062001c02c8179003a156c018800700b200940048a3500560032003c00706d100ae01583d6800f00dc01c8025146a26a400380090b5e00c43458dc11692130410d81e300ca08bc18e8499123a0184680403980a60da201bc01d1b0500c61b482f3008e26a400e872506ee47aa014c6af05060daa00ec029003a00cc0258051008d00760148725006e002403d86f70062063c00e88e1114a202c040805903e218ac31384290dbe02243c18039065a130473340898062063c00e88e1114a00dc040805903e2189c36f880b004a0cb4049408180521ad4014917f001100c6004807b0052011c018823280f7002401b807b00b2108c014407b83e202040148009015207c40048233031e007447088a50c5610a47948233031e007447088a50c4e1b7c405802500f5020601280fd008e007447088a510160202028c01b046500de05b83688053027c01b861f011201440144089804a00dc0c78033013a187c014875b014a2a9c1a18af0806f022401b409d8112238400e8037808e02fc8e9803700121b8c13a810d01390296044872511720094004894b0dc6326c11b8011003202b410a851d014a2bac54a8afd13de17fc1c5834d014e2b62052c089014a2a8c559830d21c10296405834303ea2d340c7866321022cca04fc0b5013e16c4044802507ae029204fc089004a0f5c119801d11c2202c452818f006601640f88c8d0c4e1b7c196838b0d360022044c0b501120f3c04f90a10165022630f802a81030cd404940518e3a3aa40ed4021804647ac02886e30032474c5468081009e02c45ce802123da2dba010d1d3151a009459486e30032014404080211896146420e84290402221a040c08118e202e41768b9c810302042d791d30dc6008401280890d520f5c2988b850177027440c4081804202045ce80b90ba631c205cd1d3151a1b8c00c814f1936316c28e8021186a2fd47be8895105a31ec3328b6e804347ac46e91eb151a1b8c00c8051004202c45ce804f0b622e12010d1eb0dc60084465809a816300945948c4b00af013c02b4081879a47ac630808080bb0acc157805c815b3f6c038c36917ba28240568bd7016202e403888e1003a252c05f407197ba02c405c8ee3085202b45eb8071004a0e1457a88a506863354555853517b502e60048bdc81632f7405880b781820022058cbdd015a) (ReplayFast.packedGroup 5 0x19c4000800f19b222cc000800f0e3a00cc00280091352001c3dd801b0086005402a40018f7600043778005000600b436640018d9a1cd4000800b21421bdc00986d3116600243598005001602cc52a874f0bb2140c282801900423c02000c8b30002002c002811122e61b343a38d5b002e1044605400180021ac465f40018da6426c85080051166044400583070e9e176c0559117001a091c12e8737000201e41b44001802202d402681cd000200fc74c400d801a125a00bc1671ef6041c7e78066802701a41ad400f9fb6003c0048017003a004c376841114aa2002009cf99002634344004013800a004c3a88efd0005004e7cc828b0d521a7c009801f0e9a1f54039401f800a1d3c00185a912ed007600b800f00121aa400e80a101461bb47cc869f003e00bc87b86d1036e1d5200fc00505223f2c7c68754803b005c00780090d520014012810d0da20bfc12180030ece25cc1eb4017801e0b14004401583ea42044048823061a00f2007c005001e005c00d89a9146a002c059800500aa001c00e80a5003e00540438070803f001c386830d0c06007c00c8023114e22f415d8460804700740fa8277061a1fd441388bb130636c46158cef21762c8406b815307be325200fc1f50a4a16a45df8827117630ac1fb8b20803b07a470a401b804a00147334017800a010a007c0410129003624c9018801744dc1b4867319ca29542828542800b0014371800b0089001651a8fdb1352001c0058009001a1b8c00c802500c201fc040800f193601ec00b8037010a006c0198004803700dc186851d03ea018430080890e1e439c7d083ad0fea209c40484a3054a260c6779189012e035c0d1808e802f1b8c00c8fdb001a003c64d807b0a3a28d4040802500fe26a4003800b001218040328ee9011218d463d805f06b217dc12682451009003e7ed89a9000e00340058fdb0dc6009c049400b8016232c7ed89a9000e002c3558251016617fc00d80251ffa0034371801900fe01ec19b806500b2022428e80370616439c0a783db1961002e35486e3001e0e34005801d1d521d4405183b306d5002e354800b0dda01f2005cea90015003e0278ea900161aa402786cd0cc21b8c7fe8fdb015e00344d48007004a01fc03d80a7010202240fa870f06161dac79980b2801b005c7ed80091352001c371800d001d005e26180170d52130c371801f009e1d3c40181450105007e35484c30dc60e3400f874f0ea22a5c051401f8d52130c00ec6e30a6202ea00bc6a9002e1bb40278f990b5e017436840178dc60cdc35582431d5200a2006ca35001a26a400380150dc61a3c00c804b0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38218 : (runProg 6 (evenMask 217) (s38218,get4 s38218 0) p38218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h36 h64 h69 h74 h79 h84 h96 h104 h108 h119 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R Z4824 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1623,(R Z5656 u36 36),Z1623,Z1623⟩,⟨(R u57 Z2512 57),Z7206,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5019,Z1051,Z1051⟩,⟨Z1814,Z6362,Z1814,Z1814⟩,⟨(R u120 (R u84 Z2705 84) 120),Z7385,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4021 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z5350 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),Z6863,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7612,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z680,Z4531,Z680,Z680⟩,⟨Z1395,(R Z5519 u96 96),Z1395,Z1395⟩,⟨(R (R Z2267 u12 12) u36 36),Z6999,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z4859 u12 12),Z932,Z932⟩,⟨(R u65 Z1700 65),(R Z5703 u36 36),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,(R Z7237 u119 119),Z2563,Z2563⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨Z1879,(R Z6730 u119 119),Z1879,Z1879⟩,⟨(R (R Z2767 u119 119) u125 125),Z7466,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R Z517 u12 12),Z4222,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),Z5393,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R Z6893 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),(R Z7673 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4631,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1440 84),Z5582,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2344 u125 125),(R Z7047 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z4924 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1746,Z5762,Z1746,Z1746⟩,⟨Z2620,(R Z7319 u119 119),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z3809,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,Z5266,Z1123,Z1123⟩,⟨(R Z1923 u69 69),Z6761,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2847 u56 56) u63 63),Z7525,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4318 u96 96),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1341,(R Z5435 u96 96),Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),Z6919,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7735,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z795,Z4715,Z795,Z795⟩,⟨(R Z1495 u125 125),(R Z5604 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2412,(R (R Z7091 u74 74) u108 108),Z2412,Z2412⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3674,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1015 84),(R Z4981 u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1764,Z5821,Z1764,Z1764⟩,⟨Z2666,Z7341,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5319,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1972 u104 104),Z6808,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),Z7568,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,(R Z4438 u96 96),Z635,Z635⟩,⟨Z1375,Z5476,Z1375,Z1375⟩,⟨Z2230,Z6961,Z2230,Z2230⟩,⟨Z3318,(R Z7786 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4786 u12 12) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1565,(R Z5626 u96 96),Z1565,Z1565⟩,⟨Z2459,(R Z7160 u74 74),Z2459,Z2459⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R (R Z4829 u12 12) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1663 1),(R Z5663 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),Z7216,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z266,Z3732,Z266,Z266⟩,⟨Z1060,Z5040,Z1060,Z1060⟩,⟨Z1847,Z6470,Z1847,Z1847⟩,⟨(R u120 (R u84 Z2710 84) 120),Z7399,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4067,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5357 u36 36),Z1235,Z1235⟩,⟨(R (R Z2051 u36 36) u56 56),(R Z6873 u119 119),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R u57 Z3022 57),Z7621,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z692,Z4547,Z692,Z692⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5525 u36 36),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7022 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R Z4866 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7243 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z297 u69 69),Z3780,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5237 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1895,(R Z6737 u74 74),Z1895,Z1895⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7478 u119 119),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z529,Z4246,Z529,Z529⟩,⟨Z1291,Z5406,Z1291,Z1291⟩,⟨(R u121 Z2119 121),(R (R Z6897 u74 74) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3078 64),(R Z7677 u119 119),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4651,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1464,(R (R Z5590 u36 36) u96 96),Z1464,Z1464⟩,⟨(R u126 Z2380 126),(R Z7054 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),Z4935,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1752,Z5775,Z1752,Z1752⟩,⟨Z2632,Z7324,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,Z5277,Z1128,Z1128⟩,⟨Z1931,Z6767,Z1931,Z1931⟩,⟨(R Z2851 u63 63),Z7539,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨Z1349,(R Z5439 u96 96),Z1349,Z1349⟩,⟨(R (R Z2186 u74 74) u108 108),Z6926,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u126 Z3209 126),(R Z7754 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z4742 u12 12),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1499 u125 125),(R Z5610 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2427 u63 63),(R Z7112 u74 74),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3689,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1019 84),(R Z4987 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1787 u36 36),Z5841,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z7348 u104 104),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5325,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),Z6821,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2952 121),(R Z7583 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4443 u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1381,Z5488,Z1381,Z1381⟩,⟨Z2235,Z6974,Z2235,Z2235⟩,⟨Z3323,(R Z7822 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z853 65),(R Z4790 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1578 u63 63),(R Z5632 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2463,(R (R Z7167 u74 74) u108 108),Z2463,Z2463⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z4833 u12 12) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1677 1),(R Z5673 u36 36),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),(R Z7222 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z3738,Z270,Z270⟩,⟨(R Z1070 u69 69),Z5049,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6654 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2732,Z7417,Z2732,Z2732⟩⟩,⟨⟨(R Z461 u12 12),Z4115,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),Z5371,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6885 u74 74),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7638 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z701 u74 74),Z4575,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u84 Z1422 84),(R Z5530 u36 36),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2321 u61 61),(R Z7026 u119 119),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3384⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3608,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z947 84),(R Z4874 u12 12),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1731,Z5734,Z1731,Z1731⟩,⟨Z2607,Z7259,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z304 7),Z3795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R Z5241 u96 96),Z1105,Z1105⟩,⟨Z1900,Z6748,Z1900,Z1900⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7497 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4263 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5420,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6904,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3091,Z7706,Z3091,Z3091⟩⟩,⟨⟨Z761,Z4667,Z761,Z761⟩,⟨Z1474,(R (R Z5594 u36 36) u96 96),Z1474,Z1474⟩,⟨(R u126 Z2388 126),(R Z7060 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),Z4950,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1756,Z5784,Z1756,Z1756⟩,⟨Z2655,(R Z7331 u119 119),Z2655,Z2655⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6774 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u119 119) 120) u128 128),(R Z7545 u119 119),(R (R u120 (R (R Z2928 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z611,Z4399,Z611,Z611⟩,⟨Z1363,(R Z5452 u36 36),Z1363,Z1363⟩,⟨Z2191,Z6940,Z2191,Z2191⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R Z7764 u108 108),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4768 u12 12),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u126 Z1544 126),(R Z5615 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,(R (R Z7123 u74 74) u104 104),Z2432,Z2432⟩,Z3473⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3694,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,(R Z5000 u36 36),Z1023,Z1023⟩,⟨Z1793,Z5858,Z1793,Z1793⟩,⟨(R u120 Z2697 120),Z7356,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z368 71),Z3955,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),(R Z5341 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),Z6833,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7591,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z653,(R Z4461 u96 96),Z653,Z653⟩,⟨Z1387,Z5501,Z1387,Z1387⟩,⟨(R Z2239 u108 108),(R Z6978 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3328⟩,⟨⟨Z864,(R Z4797 u12 12),Z864,Z864⟩,⟨(R u127 Z1594 127),(R Z5638 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2484,Z7177,Z2484,Z2484⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R (R Z4840 u12 12) u36 36),Z910,Z910⟩,⟨(R u65 Z1692 65),(R Z5685 u36 36),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z7230,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z3753,Z287,Z287⟩,⟨(R Z1075 u69 69),Z5206,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6719,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7446,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z493,(R Z4203 u96 96),Z493,Z493⟩,⟨(R u121 Z1271 121),Z5380,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z6889 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7654,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1430,Z5557,Z1430,Z1430⟩,⟨Z2334,(R Z7040 u74 74),Z2334,Z2334⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z4887 u12 12),Z958,Z958⟩,⟨(R Z1738 u36 36),Z5745,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2612,Z7301,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z309 7),Z3803,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1116,(R Z5247 u36 36),Z1116,Z1116⟩,⟨(R Z1919 u69 69),Z6753,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2816 126),(R Z7507 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z580,Z4283,Z580,Z580⟩,⟨(R Z1337 u74 74),(R (R Z5431 u36 36) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2140,Z6911,Z2140,Z2140⟩,⟨(R (R Z3120 u108 108) u128 128),Z7720,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),Z4695,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1484,(R Z5600 u96 96),Z1484,Z1484⟩,⟨(R u126 Z2394 126),(R Z7076 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1011 84),Z4964,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1760,Z5800,Z1760,Z1760⟩,⟨(R Z2662 u119 119),Z7336,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u7 Z338 7),Z3840,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5314 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z6795,Z1959,Z1959⟩,⟨(R u57 Z2940 57),Z7554,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z624,(R Z4430 u96 96),Z624,Z624⟩,⟨Z1369,Z5469,Z1369,Z1369⟩,⟨Z2198,Z6953,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7776,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4777 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,(R Z5620 u96 96),Z1553,Z1553⟩,⟨(R u127 Z2441 127),(R Z7146 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3710,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨Z1799,Z6054,Z1799,Z1799⟩,⟨(R u84 Z2701 84),(R Z7376 u119 119),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3995 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5345 u96 96),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1993 7),Z6846,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7595,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4485 u36 36),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1391,(R Z5512 u96 96),Z1391,Z1391⟩,⟨Z2248,Z6986,Z2248,Z2248⟩,Z3352⟩,⟨⟨(R Z887 u20 20),(R Z4811 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1612,(R Z5645 u96 96),Z1612,Z1612⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z7202,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R (R Z4826 u12 12) u36 36) u96 96),Z897,Z897⟩,⟨(R u64 Z1624 64),(R Z5658 u36 36),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 Z2518 57),Z7207,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3726,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z5022,Z1053,Z1053⟩,⟨Z1815,Z6370,Z1815,Z1815⟩,⟨(R u84 Z2707 84),Z7386,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4023 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5352 u36 36),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2018 71),(R Z6869 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z7618 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z681,Z4539,Z681,Z681⟩,⟨Z1398,(R Z5522 u36 36),Z1398,Z1398⟩,⟨(R (R Z2268 u12 12) u36 36),Z7003,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z4861 u12 12),Z935,Z935⟩,⟨(R u65 Z1701 65),Z5708,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z7240,Z2576,Z2576⟩⟩,⟨⟨(R Z294 u69 69),Z3775,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1088,(R Z5222 u96 96),Z1088,Z1088⟩,⟨Z1885,(R Z6731 u74 74),Z1885,Z1885⟩,⟨(R (R Z2769 u119 119) u125 125),Z7468,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4227,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),Z5395,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),(R Z6894 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R Z7674 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4634,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1443 u96 96),(R (R Z5587 u36 36) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2345 u125 125),(R (R Z7048 u74 74) u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1000 84),(R Z4925 u36 36),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1749,Z5766,Z1749,Z1749⟩,⟨Z2622,Z7320,Z2622,Z2622⟩⟩,⟨⟨(R u7 Z317 7),Z3818,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,Z5268,Z1124,Z1124⟩,⟨Z1924,(R Z6763 u119 119),Z1924,Z1924⟩,⟨(R Z2848 u56 56),(R Z7527 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4319 u96 96),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1343,(R Z5436 u96 96),Z1343,Z1343⟩,⟨(R (R Z2162 u46 46) u58 58),Z6920,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z7748,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z797,(R Z4734 u12 12),Z797,Z797⟩,⟨(R Z1496 u125 125),(R Z5606 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,(R Z7097 u74 74),Z2423,Z2423⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3675,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1016 84),(R Z4982 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨Z2668,(R Z7342 u119 119),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5320,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1973 u104 104),Z6812,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z644,(R Z4439 u96 96),Z644,Z644⟩,⟨Z1376,Z5479,Z1376,Z1376⟩,⟨Z2232,Z6965,Z2232,Z2232⟩,⟨Z3319,Z7806,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4787 u12 12) u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1574,(R Z5627 u96 96),Z1574,Z1574⟩,⟨(R u64 Z2460 64),(R (R Z7162 u74 74) u119 119),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z903 84),(R (R Z4830 u12 12) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1666 1),(R Z5664 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z7217,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨Z1062,Z5043,Z1062,Z1062⟩,⟨Z1848,Z6510,Z1848,Z1848⟩,⟨(R u120 (R u84 Z2711 84) 120),Z7405,(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4071 u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u57 Z1239 57),(R Z5361 u36 36),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2052 u36 36),(R Z6876 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3032 57),(R Z7622 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z693,Z4559,Z693,Z693⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5526 u36 36),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7023 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R Z4869 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1717,Z5718,Z1717,Z1717⟩,⟨(R (R Z2586 u54 54) u58 58),Z7246,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z3782,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5238 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1897,(R Z6742 u74 74),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z7491,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z535,Z4247,Z535,Z535⟩,⟨Z1302,Z5408,Z1302,Z1302⟩,⟨(R u121 Z2121 121),(R Z6898 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3088 64),(R Z7683 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4655,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5591 u36 36) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z7055 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R Z4939 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1753,Z5777,Z1753,Z1753⟩,⟨Z2642,Z7326,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),Z3824,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨Z1937,Z6768,Z1937,Z1937⟩,⟨(R u120 Z2917 120),Z7540,(R u120 Z2917 120),(R u120 Z2917 120)⟩⟩,⟨⟨Z600,Z4362,Z600,Z600⟩,⟨Z1355,(R Z5441 u96 96),Z1355,Z1355⟩,⟨(R Z2187 u74 74),(R Z6927 u104 104),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7755 u108 108),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z806 u79 79),(R Z4744 u12 12),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u126 Z1533 126),(R Z5611 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2428,(R (R Z7113 u74 74) u104 104),Z2428,Z2428⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3690,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1020 84),(R Z4989 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1788 u36 36),Z5845,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z7349 u108 108),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z3868,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5327 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6823,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7588,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4447 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1384,Z5490,Z1384,Z1384⟩,⟨(R Z2236 u108 108),Z6975,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3325,(R Z7838 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z854 65),(R Z4792 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1579 u63 63),(R Z5633 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u64 Z2464 64),(R (R Z7168 u74 74) u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,(R (R Z4834 u12 12) u96 96),Z907,Z907⟩,⟨(R u1 Z1678 1),(R Z5674 u36 36),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),(R Z7223 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z271,Z3739,Z271,Z271⟩,⟨(R Z1072 u69 69),Z5052,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6713 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2735,(R Z7418 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R Z462 u12 12),Z4191,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),Z5373,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6886 u74 74),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u121 Z3046 121),Z7646,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z702,Z4583,Z702,Z702⟩,⟨Z1423,Z5540,Z1423,Z1423⟩,⟨Z2323,(R Z7032 u108 108),Z2323,Z2323⟩,Z3385⟩⟩,⟨⟨⟨Z35,Z3609,Z35,Z35⟩,⟨(R u84 Z948 84),(R Z4881 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1734 u36 36),Z5736,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2608,(R Z7278 u104 104),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1106,(R Z5242 u96 96),Z1106,Z1106⟩,⟨Z1902,Z6750,Z1902,Z1902⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7502,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4267 u36 36),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5426,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6905,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),Z7712,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z762,Z4675,Z762,Z762⟩,⟨Z1475,(R (R Z5596 u36 36) u96 96),Z1475,Z1475⟩,⟨(R u126 Z2390 126),(R Z7062 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z4953 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1757,Z5794,Z1757,Z1757⟩,⟨Z2659,Z7332,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),Z3835,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5301,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,(R Z6775 u108 108),Z1955,Z1955⟩,⟨(R (R u120 (R (R Z2929 u104 104) u119 119) 120) u128 128),Z7546,(R (R u120 (R (R Z2929 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z615,Z4415,Z615,Z615⟩,⟨Z1364,Z5460,Z1364,Z1364⟩,⟨Z2194,Z6947,Z2194,Z2194⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7765 u108 108) u119 119),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z811,(R (R Z4771 u12 12) u96 96),Z811,Z811⟩,⟨(R u126 Z1545 126),(R Z5617 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2433 127),(R (R Z7127 u74 74) u119 119),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3475⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3696,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1025,Z5008,Z1025,Z1025⟩,⟨Z1794,Z5864,Z1794,Z1794⟩,⟨(R u120 Z2698 120),Z7364,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z386 u104 104),(R Z3975 u12 12),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5342 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1987 7),(R Z6834 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7592 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,(R Z4462 u96 96),Z654,Z654⟩,⟨Z1388,Z5504,Z1388,Z1388⟩,⟨(R Z2240 u108 108),Z6979,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3339⟩,⟨⟨Z873,(R (R Z4800 u12 12) u96 96),Z873,Z873⟩,⟨(R u127 Z1597 127),(R Z5639 u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7182,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R Z4842 u12 12) u36 36),Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5691 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7232,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z3754,Z288,Z288⟩,⟨Z1076,(R Z5209 u96 96),Z1076,Z1076⟩,⟨(R (R Z1870 u104 104) u108 108),Z6720,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2751,Z7447,Z2751,Z2751⟩⟩,⟨⟨Z505,(R Z4207 u36 36),Z505,Z505⟩,⟨(R u121 Z1274 121),Z5382,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),(R Z6890 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7661,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4615,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),Z5570,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2336,(R Z7041 u74 74),Z2336,Z2336⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z4892 u12 12),Z969,Z969⟩,⟨Z1740,Z5748,Z1740,Z1740⟩,⟨Z2613,Z7308,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z310 7),Z3805,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1118,(R Z5248 u36 36),Z1118,Z1118⟩,⟨(R Z1920 u69 69),Z6756,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2818 126),Z7509,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z589,Z4291,Z589,Z589⟩,⟨(R Z1338 u74 74),(R Z5432 u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2151,(R Z6912 u104 104),Z2151,Z2151⟩,⟨(R Z3121 u108 108),Z7721,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z782,Z4702,Z782,Z782⟩,⟨Z1485,(R Z5601 u96 96),Z1485,Z1485⟩,⟨Z2401,(R (R Z7078 u74 74) u108 108),Z2401,Z2401⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1012 84),(R Z4966 u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1761,Z5805,Z1761,Z1761⟩,⟨Z2663,Z7337,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z339 7),Z3841,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5316,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z6800,Z1960,Z1960⟩,⟨(R u57 Z2941 57),Z7555,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,(R Z4431 u96 96),Z625,Z625⟩,⟨Z1370,Z5471,Z1370,Z1370⟩,⟨Z2207,(R Z6955 u108 108),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7782 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4780 u12 12),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1554,(R Z5621 u96 96),Z1554,Z1554⟩,⟨(R u127 Z2444 127),(R Z7150 u74 74),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3498⟩⟩,⟨⟨⟨Z189,Z3712,Z189,Z189⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨Z1803,(R Z6146 u74 74),Z1803,Z1803⟩,⟨(R u84 Z2702 84),Z7377,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3997 u12 12) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5346 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),(R Z6847 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7596 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4487 u36 36),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1392,(R Z5513 u96 96),Z1392,Z1392⟩,⟨Z2254,(R Z6987 u104 104),Z2254,Z2254⟩,Z3353⟩,⟨⟨(R Z888 u20 20),(R (R Z4813 u12 12) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1614,(R Z5648 u96 96),Z1614,Z1614⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7203,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R (R Z4827 u12 12) u96 96),Z899,Z899⟩,⟨(R u64 Z1626 64),(R Z5659 u36 36),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2521 57),Z7209,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,Z3727,Z247,Z247⟩,⟨Z1056,Z5027,Z1056,Z1056⟩,⟨Z1816,Z6410,Z1816,Z1816⟩,⟨(R u84 Z2708 84),(R Z7387 u119 119),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4027 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R Z5353 u36 36),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2021 71),(R Z6870 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z7619 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z686,Z4545,Z686,Z686⟩,⟨Z1401,(R Z5523 u36 36),Z1401,Z1401⟩,⟨Z2295,Z7016,Z2295,Z2295⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z4862 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),Z5710,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7241,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z295 u69 69),Z3776,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5235 u36 36) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1893,(R Z6732 u74 74),Z1893,Z1893⟩,⟨(R Z2770 u125 125),(R Z7474 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z519,Z4235,Z519,Z519⟩,⟨Z1282,Z5401,Z1282,Z1282⟩,⟨(R u121 Z2115 121),(R Z6895 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7675,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),Z4635,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,(R (R Z5588 u36 36) u96 96),Z1447,Z1447⟩,⟨(R Z2346 u125 125),(R Z7051 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z4927,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1750,Z5768,Z1750,Z1750⟩,⟨Z2623,Z7321,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),Z3820,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1125,Z5273,Z1125,Z1125⟩,⟨Z1925,Z6765,Z1925,Z1925⟩,⟨(R (R Z2849 u56 56) u63 63),Z7529,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R Z597 u108 108),Z4339,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1346,(R Z5437 u96 96),Z1346,Z1346⟩,⟨(R Z2183 u108 108),Z6921,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3207 126),(R Z7750 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z799,(R (R Z4738 u12 12) u96 96),Z799,Z799⟩,⟨(R Z1497 u125 125),(R Z5608 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2425 u63 63),(R Z7101 u74 74),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨(R u84 Z1017 84),(R Z4984 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1776,Z5830,Z1776,Z1776⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7345,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z3863,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5321,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1974 u104 104),(R Z6813 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2949 121),Z7578,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4441 u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1378,Z5484,Z1378,Z1378⟩,⟨Z2233,Z6971,Z2233,Z2233⟩,⟨Z3321,(R Z7817 u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),(R Z4788 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1576 u63 63),(R Z5628 u96 96),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2461,(R (R (R Z7163 u74 74) u104 104) u108 108),Z2461,Z2461⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z904 84),(R (R Z4831 u12 12) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1668 1),(R Z5665 u36 36),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2538 121),Z7219,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨Z1064,Z5045,Z1064,Z1064⟩,⟨Z1854,Z6546,Z1854,Z1854⟩,⟨(R u84 Z2712 84),(R Z7407 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z450,Z4091,Z450,Z450⟩,⟨(R u57 Z1242 57),Z5365,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z6877 u104 104) u119 119),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z3033 57),Z7633,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u74 74),Z4563,(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5527 u36 36),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7024,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z4870 u12 12),Z943,Z943⟩,⟨Z1720,Z5723,Z1720,Z1720⟩,⟨Z2596,(R Z7247 u119 119),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),Z3783,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R Z5239 u96 96),Z1103,Z1103⟩,⟨Z1898,(R (R Z6743 u74 74) u104 104),Z1898,Z1898⟩,⟨(R u126 Z2806 126),Z7492,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4255,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5410,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z6899 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3089 64),Z7691,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z728,Z4659,Z728,Z728⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5592 u36 36) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7056 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1005 84),Z4942,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1754,Z5779,Z1754,Z1754⟩,⟨Z2647,(R Z7327 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),Z3825,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5288,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6771,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u119 119) 120) u128 128),(R Z7541 u104 104),(R (R u120 (R (R Z2925 u104 104) u119 119) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u119 119) 120) u128 128)⟩⟩,⟨⟨Z602,(R Z4371 u96 96),Z602,Z602⟩,⟨Z1358,(R Z5443 u36 36),Z1358,Z1358⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6931 u119 119),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u127 Z3256 127),Z7756,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z4745 u12 12),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u126 Z1535 126),(R Z5612 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,(R (R Z7117 u74 74) u119 119),Z2429,Z2429⟩,Z3471⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3691,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1021 84),(R Z4992 u36 36),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1790 u36 36),Z5848,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u120 Z2693 120),(R Z7352 u119 119),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1177 u119 119),Z5338,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u7 Z1981 7),(R Z6824 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7589,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4451 u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1385,Z5492,Z1385,Z1385⟩,⟨(R Z2237 u108 108),Z6976,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3326,(R Z7842 u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z856 65),(R Z4793 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1590,(R Z5634 u96 96),Z1590,Z1590⟩,⟨(R u64 Z2471 64),Z7175,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R (R Z4836 u12 12) u96 96),Z908,Z908⟩,⟨Z1680,(R Z5678 u36 36),Z1680,Z1680⟩,⟨(R u121 Z2547 121),(R Z7226 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z272,Z3741,Z272,Z272⟩,⟨(R Z1073 u69 69),(R Z5195 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1867 u104 104),Z6714,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7428,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),Z4199,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1268 121),Z5374,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z6887 u74 74),Z2083,Z2083⟩,⟨(R u121 Z3047 121),(R Z7648 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z703 u74 74),Z4603,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u84 Z1428 84),Z5545,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2325,(R Z7037 u74 74),Z2325,Z2325⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z4883 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1735 u36 36),Z5741,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2610,(R Z7279 u108 108),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z306 7),Z3800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1107,(R Z5243 u96 96),Z1107,Z1107⟩,⟨Z1903,Z6751,Z1903,Z1903⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7504,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z577,Z4271,Z577,Z577⟩,⟨Z1316,Z5427,Z1316,Z1316⟩,⟨Z2131,Z6906,Z2131,Z2131⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7718 u104 104),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z774,Z4679,Z774,Z774⟩,⟨Z1476,(R Z5598 u96 96),Z1476,Z1476⟩,⟨(R u126 Z2391 126),(R (R Z7063 u74 74) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1009 84),Z4956,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1758,Z5796,Z1758,Z1758⟩,⟨(R Z2660 u119 119),Z7333,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 Z336 7),Z3837,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5305,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,(R Z6778 u119 119),Z1956,Z1956⟩,⟨(R (R u120 (R Z2930 u104 104) 120) u128 128),(R Z7552 u104 104),(R (R u120 (R Z2930 u104 104) 120) u128 128),(R (R u120 (R Z2930 u104 104) 120) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4421 u36 36) u96 96),Z620,Z620⟩,⟨Z1365,Z5462,Z1365,Z1365⟩,⟨Z2196,Z6949,Z2196,Z2196⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7768 u119 119),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4774 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1546 126),(R Z5618 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2435 127),(R Z7131 u74 74),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3489⟩⟩,⟨⟨⟨Z185,Z3707,Z185,Z185⟩,⟨Z1030,Z5010,Z1030,Z1030⟩,⟨Z1796,Z6006,Z1796,Z1796⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7371,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z387,(R Z3983 u12 12),Z387,Z387⟩,⟨(R Z1206 u56 56),(R Z5343 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1990 7),(R Z6838 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7593 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z657,(R Z4463 u96 96),Z657,Z657⟩,⟨Z1389,(R (R Z5509 u36 36) u96 96),Z1389,Z1389⟩,⟨Z2243,Z6980,Z2243,Z2243⟩,Z3341⟩,⟨⟨Z882,(R (R Z4801 u12 12) u36 36),Z882,Z882⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5641 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7183 u104 104),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z4847 u12 12) u36 36),Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5696 u36 36),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7233 u104 104),Z2556,Z2556⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨Z1871,Z6725,Z1871,Z1871⟩,⟨Z2764,Z7451,Z2764,Z2764⟩⟩,⟨⟨(R Z514 u12 12),Z4211,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z5383,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z6891 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7665,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4623,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),Z5575,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,(R Z7042 u74 74),Z2339,Z2339⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3625,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z4896 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1741,Z5755,Z1741,Z1741⟩,⟨Z2617,Z7309,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z314 7),Z3806,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z5251 u36 36),Z1119,Z1119⟩,⟨(R Z1921 u69 69),Z6758,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2837,Z7516,Z2837,Z2837⟩⟩,⟨⟨(R Z593 u74 74),Z4299,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R Z1339 u74 74),(R Z5433 u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6916 u119 119),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7722 u119 119),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R Z783 u12 12),Z4703,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1487,(R Z5602 u96 96),Z1487,Z1487⟩,⟨Z2402,(R Z7087 u74 74),Z2402,Z2402⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z4979 u36 36) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1762,Z5809,Z1762,Z1762⟩,⟨(R Z2664 u119 119),(R Z7338 u104 104),(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5317,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,(R Z6801 u104 104),Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z7556 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,(R Z4434 u96 96),Z631,Z631⟩,⟨Z1372,Z5473,Z1372,Z1372⟩,⟨Z2226,Z6957,Z2226,Z2226⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7784,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4782 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1558,(R Z5623 u96 96),Z1558,Z1558⟩,⟨(R Z2449 u79 79),(R (R Z7158 u74 74) u104 104),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,Z5016,Z1047,Z1047⟩,⟨Z1808,Z6210,Z1808,Z1808⟩,⟨(R u120 Z2703 120),(R Z7383 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3999 u12 12) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1212 120),(R Z5347 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1996 7),Z6850,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7599,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4491 u36 36),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1393,(R Z5514 u96 96),Z1393,Z1393⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6991 u119 119),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3355⟩,⟨⟨(R u84 Z891 84),(R Z4817 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u64 Z1615 64),(R Z5653 u36 36),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2507,Z7204,Z2507,Z2507⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R (R Z4828 u12 12) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,(R Z5661 u36 36),Z1659,Z1659⟩,⟨(R u57 Z2522 57),(R Z7211 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z263,Z3729,Z263,Z263⟩,⟨Z1058,Z5034,Z1058,Z1058⟩,⟨Z1817,Z6426,Z1817,Z1817⟩,⟨(R u120 Z2709 120),(R (R Z7391 u104 104) u119 119),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4041 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5356 u36 36),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2032,Z6871,Z2032,Z2032⟩,⟨(R u57 Z3021 57),Z7620,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z687,Z4546,Z687,Z687⟩,⟨Z1407,(R Z5524 u36 36),Z1407,Z1407⟩,⟨Z2310,(R Z7021 u119 119),Z2310,Z2310⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z4864 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),Z5713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7242,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),Z3778,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5236 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1894,(R Z6736 u74 74),Z1894,Z1894⟩,⟨(R (R Z2771 u119 119) u125 125),Z7476,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z522,Z4239,Z522,Z522⟩,⟨Z1288,Z5404,Z1288,Z1288⟩,⟨(R u121 Z2117 121),(R (R Z6896 u74 74) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3077 64),Z7676,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4643,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R (R Z5589 u36 36) u96 96),Z1461,Z1461⟩,⟨(R u126 Z2377 126),(R (R Z7052 u74 74) u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z4933,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1751,Z5772,Z1751,Z1751⟩,⟨Z2626,Z7322,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z321 71),Z3821,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨Z1928,Z6766,Z1928,Z1928⟩,⟨(R (R Z2850 u56 56) u63 63),Z7533,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4343,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1347,(R Z5438 u96 96),Z1347,Z1347⟩,⟨(R (R Z2185 u74 74) u108 108),Z6925,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u126 Z3208 126),(R Z7753 u119 119),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z802,(R Z4741 u12 12),Z802,Z802⟩,⟨(R Z1498 u125 125),(R Z5609 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2426 u63 63),(R Z7107 u74 74),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3679,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1018 84),(R Z4985 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1777,Z5833,Z1777,Z1777⟩,⟨(R (R Z2690 u20 20) u36 36),Z7347,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z361 71),Z3864,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5322,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6818,Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z7582,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4442 u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1379,Z5486,Z1379,Z1379⟩,⟨Z2234,Z6972,Z2234,Z2234⟩,⟨Z3322,Z7821,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z851 65),(R Z4789 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1577 u63 63),(R Z5630 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u64 Z2462 64),(R (R (R Z7166 u74 74) u104 104) u119 119),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R (R Z4832 u12 12) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1672 1),(R Z5670 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z7221,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,Z3737,Z269,Z269⟩,⟨Z1067,Z5047,Z1067,Z1067⟩,⟨Z1860,Z6578,Z1860,Z1860⟩,⟨Z2719,Z7413,Z2719,Z2719⟩⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,⟨(R u57 Z1244 57),Z5369,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2054 u56 56),(R Z6884 u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3034 57),Z7637,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z700 u74 74),Z4571,(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5528 u36 36),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7025,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R Z4871 u12 12),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨Z2602,Z7251,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z303 7),Z3793,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1104,(R Z5240 u96 96),Z1104,Z1104⟩,⟨Z1899,(R (R Z6747 u74 74) u119 119),Z1899,Z1899⟩,⟨(R u126 Z2807 126),Z7495,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4262 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5413,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R (R Z6900 u74 74) u119 119),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3090 64),Z7699,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5593 u36 36) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z7057 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),Z4948,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1755,Z5781,Z1755,Z1755⟩,⟨Z2649,(R Z7328 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3830,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1135 7),Z5290,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6773,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u120 (R Z2926 u119 119) 120) u128 128),Z7543,(R (R u120 (R Z2926 u119 119) 120) u128 128),(R (R u120 (R Z2926 u119 119) 120) u128 128)⟩⟩,⟨⟨Z609,Z4391,Z609,Z609⟩,⟨Z1361,(R Z5444 u36 36),Z1361,Z1361⟩,⟨Z2189,Z6934,Z2189,Z2189⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7757,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z4749 u12 12),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u126 Z1536 126),(R Z5613 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2430 127),(R Z7122 u74 74),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3472⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3692,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1022 84),(R Z4995 u36 36),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨(R u84 Z2696 84),Z7354,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z366 71),Z3881,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5340 u36 36) u96 96),Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z6831,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7590,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,(R Z4454 u96 96),Z652,Z652⟩,⟨Z1386,Z5497,Z1386,Z1386⟩,⟨(R Z2238 u108 108),(R Z6977 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3327⟩,⟨⟨Z859,(R Z4795 u12 12),Z859,Z859⟩,⟨(R u127 Z1592 127),(R Z5636 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2472,Z7176,Z2472,Z2472⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z4839 u12 12) u36 36),Z909,Z909⟩,⟨(R u65 Z1689 65),(R Z5680 u36 36),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7227,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z284,Z3750,Z284,Z284⟩,⟨(R Z1074 u69 69),Z5204,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1868 u108 108),Z6715,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7438,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z465,(R Z4202 u96 96),Z465,Z465⟩,⟨(R u121 Z1270 121),Z5375,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z6888 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7650,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z704 u74 74),Z4607,(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R u84 Z1429 84),Z5549,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,(R Z7039 u74 74),Z2332,Z2332⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z4884 u12 12),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1736 u36 36),Z5743,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2611,Z7295,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z308 7),Z3801,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R Z5245 u96 96),Z1114,Z1114⟩,⟨Z1905,Z6752,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z7506,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z578,Z4275,Z578,Z578⟩,⟨Z1336,Z5429,Z1336,Z1336⟩,⟨Z2136,Z6910,Z2136,Z2136⟩,⟨(R Z3119 u128 128),(R Z7719 u108 108),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z779 u12 12),Z4687,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1481,(R Z5599 u96 96),Z1481,Z1481⟩,⟨(R u126 Z2393 126),(R (R Z7067 u74 74) u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),Z4962,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1759,Z5797,Z1759,Z1759⟩,⟨(R Z2661 u119 119),Z7335,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u7 Z337 7),Z3839,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5308,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6787,Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z7553 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R (R Z4422 u36 36) u96 96),Z621,Z621⟩,⟨Z1368,Z5464,Z1368,Z1368⟩,⟨Z2197,Z6951,Z2197,Z2197⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7770,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4775 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1547 u96 96),(R Z5619 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u127 Z2439 127),(R Z7139 u74 74),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3491⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3708,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1032,Z5012,Z1032,Z1032⟩,⟨Z1797,(R Z6030 u74 74),Z1797,Z1797⟩,⟨Z2700,Z7375,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z389 1),(R Z3991 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5344 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1992 7),Z6842,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7594,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z663,(R Z4469 u36 36),Z663,Z663⟩,⟨Z1390,(R Z5511 u96 96),Z1390,Z1390⟩,⟨Z2245,(R Z6981 u119 119),Z2245,Z2245⟩,Z3351⟩,⟨⟨(R Z885 u20 20),(R Z4809 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1611,(R Z5643 u96 96),Z1611,Z1611⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7187 u119 119),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R Z4857 u12 12),Z928,Z928⟩,⟨(R u65 Z1698 65),(R Z5700 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7234 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨Z1079,Z5215,Z1079,Z1079⟩,⟨Z1873,(R Z6726 u104 104),Z1873,Z1873⟩,⟨(R (R Z2766 u119 119) u125 125),Z7455,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4215,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),Z5388,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),(R Z6892 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3058 121),Z7667,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4627,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1436,Z5579,Z1436,Z1436⟩,⟨(R Z2342 u125 125),(R Z7045 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3627,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R Z4899 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1744,Z5759,Z1744,Z1744⟩,⟨Z2619,Z7314,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z3808,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z5256 u36 36),Z1121,Z1121⟩,⟨(R Z1922 u69 69),(R Z6759 u104 104),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2846 u56 56) u63 63),Z7522,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4307,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R Z1340 u74 74),(R Z5434 u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6918,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R (R Z7726 u104 104) u119 119),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z784 u12 12),Z4714,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1490,(R Z5603 u96 96),Z1490,Z1490⟩,⟨Z2405,(R Z7089 u74 74),Z2405,Z2405⟩,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3671,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1014 84),(R Z4980 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1763,Z5812,Z1763,Z1763⟩,⟨(R Z2665 u119 119),(R Z7339 u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 Z341 7),Z3858,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5318,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u104 104),Z6807,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),(R Z7562 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,(R Z4435 u96 96),Z632,Z632⟩,⟨Z1373,Z5474,Z1373,Z1373⟩,⟨Z2228,Z6959,Z2228,Z2228⟩,⟨Z3317,Z7785,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),(R Z4784 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,(R Z5625 u96 96),Z1564,Z1564⟩,⟨Z2454,(R (R Z7159 u74 74) u108 108),Z2454,Z2454⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5017,Z1049,Z1049⟩,⟨Z1813,Z6270,Z1813,Z1813⟩,⟨(R u120 Z2704 120),(R Z7384 u108 108),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4011 u12 12),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5348 u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1997 7),Z6857,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7606,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4506 u36 36),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1394,(R Z5515 u96 96),Z1394,Z1394⟩,⟨(R (R Z2266 u12 12) u36 36),Z6995,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3357⟩,⟨⟨(R u84 Z892 84),(R Z4819 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u64 Z1616 64),(R Z5655 u36 36),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2509 57),Z7205,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38218 ok38218)
