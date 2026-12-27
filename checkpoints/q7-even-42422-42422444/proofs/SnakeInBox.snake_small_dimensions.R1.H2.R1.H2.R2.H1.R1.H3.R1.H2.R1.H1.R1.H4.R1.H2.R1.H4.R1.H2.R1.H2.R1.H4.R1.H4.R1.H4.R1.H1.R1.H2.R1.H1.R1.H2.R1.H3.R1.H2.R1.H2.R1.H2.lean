import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s33847 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412471988117571960860) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 8633941016587685855284) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 8634103170363527299168) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 7969930296323065118788) (lf 811059) (lf 811059))) (node (node (lf 139271) (lf 963856090218020892) (lf 139271) (lf 139271)) (node (lf 1958079) (lf 864791192066850870) (lf 1958079) (lf 1958079)) (node (lf 9076798001593970114710) (lf 1130534357749841932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 14563860617) (lf 7527136365566029725736) (lf 14563860617) (lf 14563860617)) (node (lf 4362526773) (lf 1026922978078392378) (lf 4362526773) (lf 4362526773)) (node (lf 15772442819) (lf 1130507971215212582) (lf 15772442819) (lf 15772442819)) (lf 3391835)) (node (node (lf 2617548835) (lf 7527109346167288709164) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 112158239834188) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957033582760) (lf 6494001586253917896712) (lf 131957033582760) (lf 131957033582760)) (lf 1053934678895296523))) (node (node (node (lf 872488965) (lf 810733700873879580) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 8855401024664405458996) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 1053967665184194660) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 1204243) (lf 8634112140179386712092) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1008906378532306998) (lf 16174686381) (lf 16174686381)) (node (lf 794715) (lf 1130496975025029142) (lf 794715) (lf 794715)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 918826691014000680) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 918839885153534016) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1044961022799544484) (lf 1130525563669954602) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359083)) (node (node (lf 99517145063587) (lf 8265105209906579554348) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399685) (lf 1080976068808933452) (lf 5436399685) (lf 5436399685)) (node (lf 15906726093) (lf 8560262102494514708488) (lf 15906726093) (lf 15906726093)) (lf 1026919677798285323))) (node (node (node (lf 13221666949) (lf 819740902141902876) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 8486529193584326639668) (lf 15771984035) (lf 15771984035)) (node (lf 1728595) (lf 1130484879457419272) (lf 1728595) (lf 1728595)) (lf 2056379)) (node (node (lf 1243022086335799300) (lf 774711502937882664) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 12550840499) (lf 1026920778652483638) (lf 12550840499) (lf 12550840499)) (node (lf 105784551419033653416149022) (lf 1130507970409906202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337)) (node (node (lf 18143888187405) (lf 1008898683561574440) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 105561572720704) (lf 12953575607) (lf 12953575607)) (node (lf 131407143297191) (lf 1130522266477199422) (lf 131407143297191) (lf 131407143297191)) (lf 3473779)) (node (node (lf 8412526040113757855906) (lf 1026915281094344748) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047159889) (lf 8855464093750886432854) (lf 7047159889) (lf 7047159889)) (node (lf 61030076833871) (lf 7969786161343779700768) (lf 61030076833871) (lf 61030076833871)) (lf 102260621656071))) (node (node (node (lf 1155085) (lf 8855301932278463594524) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 7527109351664846848054) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 1130534357481406472) (lf 52232775721031) (lf 52232775721031)) (lf 3293443)) (node (node (lf 12147925125) (lf 7896026211044618059816) (lf 12147925125) (lf 12147925125)) (node (lf 12148048020) (lf 8486367067296275890234) (lf 12148048020) (lf 12148048020)) (node (lf 123709958062288) (lf 1130514567882424352) (lf 123709958062288) (lf 123709958062288)) (lf 3375425)) (node (node (lf 6375596059) (lf 810742496966901804) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 8855491103254022799424) (lf 5033730115) (lf 5033730115)) (node (lf 7584161893) (lf 1130517869235929162) (lf 7584161893) (lf 7584161893)) (lf 3473791)) (node (node (lf 127005875298467) (lf 8412535051706494795828) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1035953265466703962) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792259289136) (lf 8560181056392919564330) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 123153356161035)))) (node (node (node (node (lf 286739) (lf 6862963500321660567580) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 918833286070501428) (lf 7046832169) (lf 7046832169)) (node (lf 130305886822541) (lf 8634112177562782056544) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 8560226107782356140102) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1053928081825939484) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 8265060179407863906358) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901719) (lf 1130494775867523092) (lf 8120901719) (lf 8120901719)) (lf 3195157)) (node (node (lf 14563942537) (lf 8412580081105698816040) (lf 14563942537) (lf 14563942537)) (node (lf 8120705079) (lf 1035930177333149754) (lf 8120705079) (lf 8120705079)) (node (lf 1603338648727339076) (lf 1130517866820010022) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163)) (node (node (lf 11476967587) (lf 8633913990591875072044) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 8634085144969901506636) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830516477995) (lf 7674638242969750470664) (lf 58830516477995) (lf 58830516477995)) (lf 810742494416699403))) (node (node (node (lf 1409392645) (lf 8633886960198017777692) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915957384) (lf 1026919677798596660) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583965263) (lf 125352782266468) (lf 7583965263) (lf 7583965263)) (lf 8523800663)) (node (node (lf 3422773267) (lf 8855491083462813499420) (lf 3422773267) (lf 3422773267)) (node (lf 106114751766697) (lf 1080963973643976758) (lf 106114751766697) (lf 106114751766697)) (node (lf 794653) (lf 1130512368188047382) (lf 794653) (lf 794653)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 963862687287787560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998078634) (lf 8412679173491640680512) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 61029942616135) (lf 1130511270421233712) (lf 61029942616135) (lf 61029942616135)) (lf 3244399)) (node (node (lf 125906229436579) (lf 1008900880974168108) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352519) (lf 1026938369496268886) (lf 5973352519) (lf 5973352519)) (node (lf 16175177901) (lf 8781532961585907662860) (lf 16175177901) (lf 16175177901)) (lf 837769590141796359))) (node (node (node (lf 188423) (lf 8264979100320919928860) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1026919679543509044) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 1130493675550572552) (lf 1728659) (lf 1728659)) (lf 69826438225983)) (node (node (lf 99516339626131) (lf 7527082322370501181480) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 1035927977907241014) (lf 12282388643) (lf 12282388643)) (node (lf 15034212566) (lf 1130517866014703642) (lf 15034212566) (lf 15034212566)) (lf 3424565)) (node (node (lf 88521223348365) (lf 1026913082071089192) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592305) (lf 8855446067257749012544) (lf 4362592305) (lf 4362592305)) (node (lf 9076843046387410583718) (lf 1130512371275055172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408249)) (node (node (lf 8412526040113757855876) (lf 1035922480751755308) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12101532535098593296452) (lf 1035945570495938646) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 13503584176538450182222) (lf 8191102056431446442020) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 1053947873035026439))) (node (node (node (lf 81000833945388945089052676) (lf 918820091930968092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 8486340043499488362550) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151174) (lf 1130491476795719692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 8486322021404397453352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691307031) (lf 864793391492759610) (lf 3691307031) (lf 3691307031)) (node (lf 123709555343520) (lf 1130531060557086752) (lf 123709555343520) (lf 123709555343520)) (lf 3227975)) (node (node (lf 1318945) (lf 810742498980167724) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1080969472141819968) (lf 14161584323) (lf 14161584323)) (node (lf 7047258153) (lf 1130534361910591562) (lf 7047258153) (lf 7047258153)) (lf 1008892084880637963)) (node (node (lf 26940786663461) (lf 819754096281436212) (lf 26940786663461) (lf 26940786663461)) (node (lf 15705145547) (lf 125352782102618) (lf 15705145547) (lf 15705145547)) (node (lf 132507191877809) (lf 8560145030894435418160) (lf 132507191877809) (lf 132507191877809)) (lf 1053968763756265479)))) (node (node (node (node (lf 1204357) (lf 8486276978811053899804) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 8633995059783214399540) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027648652) (lf 8855491120846208843872) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056403) (lf 8191327260602071187536) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 8412724189696705167388) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 963870381855916086) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272279) (lf 1130514567077117972) (lf 15101272279) (lf 15101272279)) (lf 3227927)) (node (node (lf 118757323341960) (lf 864783495485456424) (lf 118757323341960) (lf 118757323341960)) (node (lf 8120606761) (lf 1080966173606936634) (lf 8120606761) (lf 8120606761)) (node (lf 1603338648727093284) (lf 1130534359494672422) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391845)) (node (node (lf 15235113123) (lf 8265006130714777223212) (lf 15235113123) (lf 15235113123)) (node (lf 6912925767) (lf 8486529206778466173004) (lf 6912925767) (lf 6912925767)) (node (lf 1630361895557480490) (lf 7674728314962298044424) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94564040146951))) (node (node (node (lf 9463472261) (lf 7527091322972686172188) (lf 9463472261) (lf 9463472261)) (node (lf 10994520700901422022666) (lf 98964100300852) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7584096337) (lf 1080990362460094566) (lf 7584096337) (lf 7584096337)) (lf 16577781975)) (node (node (lf 12013707411) (lf 6641602578033813061672) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564863656) (lf 8486511180285328752694) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332690034775) (lf 1130525562327777302) (lf 53332690034775) (lf 53332690034775)) (lf 3244331)) (node (node (lf 102265051635858) (lf 1053934678895706152) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356244535) (lf 963875881427320896) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 1130522265537675312) (lf 61029808365607) (lf 61029808365607)) (lf 3408241)) (node (node (lf 99517145063557) (lf 94566053789740) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973270537) (lf 117656200626262) (lf 5973270537) (lf 5973270537)) (node (lf 8855504637150434525356) (lf 8781695091172493295628) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008906378532012043))) (node (node (node (lf 2751602697) (lf 837755301054070812) (lf 2751602697) (lf 2751602697)) (node (lf 1351106279510458404) (lf 1035926878798266420) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14161584277) (lf 1130507969201946632) (lf 14161584277) (lf 14161584277)) (lf 1720444884026638398)) (node (node (lf 12147990677) (lf 8412526037910170271784) (lf 12147990677) (lf 12147990677)) (node (lf 6863008549520194945170) (lf 1053942376819408950) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843297) (lf 1130534358689366042) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 86321998758028) (lf 1053934679835361320) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441187619047604256) (lf 8634103152771341254720) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129454243941) (lf 1130525565414785092) (lf 62129454243941) (lf 62129454243941)) (lf 3506553)) (node (node (lf 10847144904496058220550) (lf 1080958476622889004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 1080981566769725526) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 8191291207615796346916) (lf 16040943847) (lf 16040943847)) (lf 1035940071326973963))) (node (node (node (lf 112711552835717) (lf 8633995046589074866204) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450151) (lf 7527136373262611120182) (lf 1450151) (lf 1450151)) (node (lf 122610110881943) (lf 1130500272888872972) (lf 122610110881943) (lf 122610110881943)) (lf 3227913)) (node (node (lf 14429905047) (lf 819747499614322728) (lf 14429905047) (lf 14429905047)) (node (lf 105015642742935) (lf 1008908577555562554) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 1130500274499485732) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 10625756950164884652048) (lf 819749696221659180) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 8486466156383682871372) (lf 15235342531) (lf 15235342531)) (node (lf 132506789404901) (lf 1130525566756962392) (lf 132506789404901) (lf 132506789404901)) (lf 774711497837576199)) (node (node (lf 3288670247) (lf 8633913994989921583156) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 126452293746778) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367919587504) (lf 8560181059691454447664) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 126452293746699)))) (node (node (node (node (lf 1597587) (lf 774704906270769180) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 8265105214304626065460) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449747535) (lf 1080987064327864416) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 8781695136252470034526) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 1008892086491807772) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333661712) (lf 8634040096878999814198) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107521051) (lf 1130488178931875862) (lf 6107521051) (lf 6107521051)) (lf 3244315)) (node (node (lf 32437673631771) (lf 8412634124301227360296) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 8412634137495366893632) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 1130512369530224682) (lf 128108474179749) (lf 128108474179749)) (lf 3359079)) (node (node (lf 55528357437477) (lf 864785694508711980) (lf 55528357437477) (lf 55528357437477)) (node (lf 15436669122) (lf 1026932873683042380) (lf 15436669122) (lf 15436669122)) (node (lf 9224435015574619766954) (lf 7969885227341442498568) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 94566456066055))) (node (node (node (lf 10000375941) (lf 8412535038512355262492) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 8634085131775761973300) (lf 15772000427) (lf 15772000427)) (node (lf 131956429430988) (lf 1080992561886003306) (lf 131956429430988) (lf 131956429430988)) (lf 8121147481)) (node (node (lf 14161240211) (lf 774711500924616744) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1008906380545622070) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701855) (lf 1130493676758532122) (lf 69825498701855) (lf 69825498701855)) (lf 3391789)) (node (node (lf 18143888236557) (lf 8412724196293774934056) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705567) (lf 1035933474257322048) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 1130511271360757822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539313)) (node (node (lf 125906229502117) (lf 8634085127377715462188) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436383241) (lf 8855446079352376918102) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929871) (lf 8560289130689348747284) (lf 62129856929871) (lf 62129856929871)) (lf 100063611633675))) (node (node (node (lf 106507) (lf 8265006121918684200988) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1080962874669400116) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761350267028) (lf 1130517864806744072) (lf 118761350267028) (lf 118761350267028)) (lf 3219847)) (node (node (lf 1482901) (lf 810740299956912168) (lf 1482901) (lf 1482901)) (node (lf 1387137825643986964) (lf 7527136375461634375738) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025179345) (lf 1130500274231050272) (lf 123710025179345) (lf 123710025179345)) (lf 3522875)) (node (node (lf 4228128799) (lf 92367433433128) (lf 4228128799) (lf 4228128799)) (node (lf 12953567392) (lf 8634112159970596012096) (lf 12953567392) (lf 12953567392)) (node (lf 7584161895) (lf 1130522267014070342) (lf 7584161895) (lf 7584161895)) (lf 3359103)) (node (node (lf 127004935774371) (lf 7527091336166825705524) (lf 127004935774371) (lf 127004935774371)) (node (lf 58829979607107) (lf 1053965465221333082) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 8560081975002093977638) (lf 62129856716849) (lf 62129856716849)) (lf 126450683035659))) (node (node (node (lf 112161729912964) (lf 963856088204754972) (lf 112161729912964) (lf 112161729912964)) (node (lf 1564843) (lf 8412580088802280210486) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 1130517865075179532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 10134659209) (lf 8633913988392851816488) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220161174) (lf 102262635184186) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 15100813469) (lf 8633895976193365557292) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1026932871938129996) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 1130534363923857512) (lf 131957033582820) (lf 131957033582820)) (lf 864783491727163403)) (node (node (lf 7046766631) (lf 864790090541957172) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 131949449314394) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 8781695118660283990078) (lf 974947) (lf 974947)) (lf 6715371533333206204444))))) (node (node (node (node (node (lf 286725) (lf 8486258964412544385052) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 8855301945472603127860) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 8855464099248444571744) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 8560226106682844512324) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 1008892084881145884) (lf 253969) (lf 253969)) (node (lf 1071961176731369638) (lf 864791192469504054) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777753) (lf 1130485979774369812) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 10805747849) (lf 7896071247040891846696) (lf 10805747849) (lf 10805747849)) (node (lf 3691421737) (lf 8634112156672061128762) (lf 3691421737) (lf 3691421737)) (node (lf 15772442787) (lf 1130511269750145062) (lf 15772442787) (lf 15772442787)) (lf 3539291)) (node (node (lf 2885984291) (lf 7896044227642150830124) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 112158642487372) (lf 15369543875) (lf 15369543875)) (node (lf 131957033566376) (lf 8560036922513145774088) (lf 131957033566376) (lf 131957033566376)) (lf 92367030124555))) (node (node (node (lf 1409359877) (lf 8264952078723155656732) (lf 1409359877) (lf 1409359877)) (node (lf 792726454291169416) (lf 963869284357554228) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731143) (lf 1053967665586847844) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 1543675923) (lf 8855473069064303984668) (lf 1543675923) (lf 1543675923)) (node (lf 12953460905) (lf 1026920777310224438) (lf 12953460905) (lf 12953460905)) (node (lf 745549) (lf 1130500273559961622) (lf 745549) (lf 745549)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 8265105207707556298792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814563866) (lf 918839885556187200) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1062975421309026468) (lf 1130531061228175402) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391851)) (node (node (lf 125905424130211) (lf 8486466138791496826924) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973270597) (lf 1080976069211586636) (lf 5973270597) (lf 5973270597)) (node (lf 15906726061) (lf 7453250294686092181516) (lf 15906726061) (lf 15906726061)) (lf 1080962874132037643))) (node (node (node (lf 13221798021) (lf 7084387479601361141788) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 8634103146174271488052) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 1130485978969063432) (lf 6107619411) (lf 6107619411)) (lf 2056429)) (node (node (lf 10537312403) (lf 774711503340535848) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 1026920779055136822) (lf 12148170915) (lf 12148170915)) (node (lf 105785658228184424664121374) (lf 1130511268944838682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260721)) (node (node (lf 88521223397525) (lf 1008898683964227624) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325111) (lf 8412724209487914467392) (lf 12819325111) (lf 12819325111)) (node (lf 9076870068535266394310) (lf 1130525565012131902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506547)) (node (node (lf 8412490009117514285188) (lf 8634112148975479734316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352457) (lf 1026938370838528086) (lf 5973352457) (lf 5973352457)) (node (lf 69826438324303) (lf 7969849211738563002400) (lf 69826438324303) (lf 69826438324303)) (lf 102260621656075))) (node (node (node (lf 24740152582149) (lf 864776898415689756) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577765) (lf 837769592289312822) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 1130484879725854732) (lf 52232775720983) (lf 52232775720983)) (lf 3318163)) (node (node (lf 1237015) (lf 819747497198403624) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8633941019886220738618) (lf 1499191) (lf 1499191)) (node (lf 123709958062240) (lf 1130517866417356832) (lf 123709958062240) (lf 123709958062240)) (lf 3473729)) (node (node (lf 4228112407) (lf 8412526040109193527340) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1053947873974894656) (lf 5033746499) (lf 5033746499)) (node (lf 62129454227497) (lf 1130522267282505802) (lf 62129454227497) (lf 62129454227497)) (lf 3506559)) (node (node (lf 15503646887) (lf 8486322028001467220020) (lf 15503646887) (lf 15503646887)) (node (lf 129206375243971) (lf 1053967664244621402) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192107241) (lf 8560262121186212380714) (lf 132507192107241) (lf 132507192107241)) (lf 1035953265466703883)))) (node (node (node (node (lf 548883) (lf 7895981168451274506268) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 8265060178308352278580) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062963875027697860) (lf 8855473106447699329120) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023635) (lf 8560262136579375169606) (lf 2023635) (lf 2023635))) (node (node (lf 9961593097067841011718) (lf 1080949679992815644) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 62126769446957) (lf 8855355989767643299894) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967257) (lf 1130496974890811412) (lf 8120967257) (lf 8120967257)) (lf 3227925)) (node (node (lf 87970997764232) (lf 8486367057400671240232) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120623145) (lf 8855491099955487916090) (lf 8120623145) (lf 8120623145)) (node (lf 1603338648727339044) (lf 1130522264866586662) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490145)) (node (node (lf 12013838499) (lf 837764097147093036) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 8855446073854818779212) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098570) (lf 8560081958509419560968) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819749693805658123))) (node (node (node (lf 2483134469) (lf 8855247889082935050268) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1035926877187555380) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 8855491124144743727206) (lf 6510223437) (lf 6510223437)) (lf 8523800631)) (node (node (lf 5570256915) (lf 1053928082765594652) (lf 5570256915) (lf 5570256915)) (node (lf 132503030833321) (lf 100063611928630) (lf 132503030833321) (lf 132503030833321)) (node (lf 630813) (lf 1130514567211335702) (lf 630813) (lf 630813)) (lf 3309863)) (node (node (lf 102814874558611) (lf 1008898681950912552) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998078618) (lf 8486466149786613104704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029942616103) (lf 1130512369932877872) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 99517413531813) (lf 1026915279752085548) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094343) (lf 1035945568885227606) (lf 7047094343) (lf 7047094343)) (node (lf 15906676941) (lf 8560181039900245147660) (lf 15906676941) (lf 15906676941)) (lf 864791188308672523))) (node (node (node (lf 319495) (lf 8633913981795782049820) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 8634112153373526245428) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (lf 1720444884563640414)) (node (node (lf 10537312403) (lf 7896017203845363302440) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 1035927978309894198) (lf 12282388627) (lf 12282388627)) (node (lf 1835231) (lf 1130522264061280282) (lf 1835231) (lf 1835231)) (lf 3473717)) (node (node (lf 720662262378037388) (lf 8855473075661373751336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592289) (lf 1008911877701107776) (lf 4362592289) (lf 4362592289)) (node (lf 9076870068535266164902) (lf 1130514570298343492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633)) (node (node (lf 1368103) (lf 8855491092258906521644) (lf 1368103) (lf 1368103)) (node (lf 12101532530699875680264) (lf 1053959968602800214) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 132507192090855) (lf 8560036937906308562980) (lf 132507192090855) (lf 132507192090855)) (lf 1080969471201902599))) (node (node (node (lf 81000834017446539126980612) (lf 8265060165114212745244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 8633913996089433210934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 1130493675819008012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 10256777044239291965446) (lf 8633895973994342301736) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 918836584605384762) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 1130534359092019232) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 53328528793629) (lf 810742499382820908) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 105561572966464) (lf 15235326147) (lf 15235326147)) (node (lf 8121098345) (lf 1130525566220091472) (lf 8121098345) (lf 8121098345)) (lf 1035913683047514123)) (node (node (lf 2751782949) (lf 819754096684089396) (lf 2751782949) (lf 2751782949)) (node (lf 128656552321218) (lf 1053968763756265562) (lf 128656552321218) (lf 128656552321218)) (node (lf 132507057856721) (lf 7305793455477668479024) (lf 132507057856721) (lf 132507057856721)) (lf 1053968763756265483)))) (node (node (node (node (lf 1335429) (lf 8633850931400998748188) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 8855355988668131672116) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465227) (lf 1053965466160939104) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 8560262142076933308496) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 8486511165991677591580) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 8265105215404137693238) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1843417) (lf 1130517865612050452) (lf 1843417) (lf 1843417)) (lf 3277079)) (node (node (lf 118757994446984) (lf 864783495888109608) (lf 118757994446984) (lf 118757994446984)) (node (lf 8120705065) (lf 102263038083130) (lf 8120705065) (lf 8120705065)) (node (lf 128108474425509) (lf 1130500274902138922) (lf 128108474425509) (lf 128108474425509)) (lf 3424613)) (node (node (lf 8338730055520019054755) (lf 8412580083304722071596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 8634103159368411021388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 7969876220142187741192) (lf 129207851638955) (lf 129207851638955)) (lf 1026915279751708683))) (node (node (node (lf 10000343173) (lf 7896026204447548293148) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 98964502954036) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583965201) (lf 1080990362862747750) (lf 7583965201) (lf 7583965201)) (lf 16577781943)) (node (node (lf 14161191059) (lf 6715389554328785485864) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8634085132875273601078) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 1130531059885998102) (lf 69825498701915) (lf 69825498701915)) (lf 3260715)) (node (node (lf 12483518610) (lf 1080956277062582312) (lf 12483518610) (lf 12483518610)) (node (lf 69823350956091) (lf 963875881829974080) (lf 69823350956091) (lf 69823350956091)) (node (lf 65428391780391) (lf 1130525564072607792) (lf 65428391780391) (lf 65428391780391)) (lf 3441009)) (node (node (lf 125906229469349) (lf 94566456442924) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047012361) (lf 8412724221582542372950) (lf 7047012361) (lf 7047012361)) (node (lf 1957999) (lf 8191093040436098662420) (lf 1957999) (lf 1957999)) (lf 1026920777309929483))) (node (node (node (lf 9740061023700435124228) (lf 7527136358968959959068) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068262641749675245580) (lf 8855491096656953032756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14564237461) (lf 1130511267736879112) (lf 14564237461) (lf 14564237461)) (lf 3162371)) (node (node (lf 1286293) (lf 8486313014205142695976) (lf 1286293) (lf 1286293)) (node (lf 1482805) (lf 1080963974181027894) (lf 1482805) (lf 1482805)) (node (lf 6510338129) (lf 1130493677161185312) (lf 6510338129) (lf 6510338129)) (lf 3391803)) (node (node (lf 87971467526284) (lf 1053934680238014504) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691323553) (lf 8855464081656258527296) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 1130534361507938372) (lf 66527500755045) (lf 66527500755045)) (lf 3187075)) (node (node (lf 10847144912192706764806) (lf 1080958477025542188) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 50033081294923) (lf 117656200872022) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436268774) (lf 8560226089090658467876) (lf 131957436268774) (lf 131957436268774)) (lf 1035945568885194763))) (node (node (node (lf 112711552966797) (lf 8855355975473992138780) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564849) (lf 7896071254737473241142) (lf 1564849) (lf 1564849)) (node (lf 119311441649815) (lf 1130507969470382092) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 118209782145171) (lf 837761895707918376) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 1035930175722438714) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 1130507971080994852) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 87046201075363972919820304) (lf 8264961094718503436332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 8855401037858544992332) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659625) (lf 1130531064315183192) (lf 128108608659625) (lf 128108608659625)) (lf 774711497837576203)) (node (node (lf 26940786663433) (lf 837768494790950964) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448843) (lf 1080992560946430042) (lf 5436448843) (lf 5436448843)) (node (lf 1085498367919390896) (lf 8781695110963702595632) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1080992560946429959)))) (node (node (node (node (lf 1597603) (lf 6715425576528734748700) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 8412679166894570913844) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214727) (lf 123153759010912) (lf 5302214727) (lf 5302214727)) (lf 1126035161941164210)) (node (node (lf 3288604689) (lf 1008892086894460956) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333628944) (lf 8855401025763917086774) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 52232909840411) (lf 1130491477466808342) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 50029725442067) (lf 8486421100596199784488) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 8486421113790339317824) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497435301) (lf 1130514568553513002) (lf 130307497435301) (lf 130307497435301)) (lf 3408231)) (node (node (lf 55528894308389) (lf 864785694911365164) (lf 55528894308389) (lf 55528894308389)) (node (lf 126458200121538) (lf 8855473095452583051340) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224444022773874507946) (lf 8560181037701221892104) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 94566456066059))) (node (node (node (lf 11074117765) (lf 8486322014807327686684) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 8855446060660679245876) (lf 102815948431523) (lf 102815948431523)) (node (lf 15034097868) (lf 128651317149802) (lf 15034097868) (lf 15034097868)) (lf 8121032793)) (node (node (lf 7748434236364146507923) (lf 8486276985408123666472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 8486529194683838267446) (lf 3959840803) (lf 3959840803)) (node (lf 69825364451415) (lf 1130494776270176282) (lf 69825364451415) (lf 69825364451415)) (lf 3522861)) (node (node (lf 15944730714125) (lf 8486511172588747358248) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893935570974) (lf 1053947873035239488) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 108203214755541699262988326) (lf 1130512370872401982) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359091)) (node (node (lf 125905692565637) (lf 1008900882584829996) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047159877) (lf 1008923972329013334) (lf 7047159877) (lf 7047159877)) (node (lf 69826572574823) (lf 8781695095570539806740) (lf 69826572574823) (lf 69826572574823)) (lf 100064014286859))) (node (node (node (lf 221195) (lf 8412580074508629049372) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 1080962875072053300) (lf 97318390292621) (lf 97318390292621)) (node (lf 14094467220) (lf 1130522262853320712) (lf 14094467220) (lf 14094467220)) (lf 3252619)) (node (node (lf 99516339626117) (lf 810740300359565352) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148162724) (lf 864793389076840506) (lf 12148162724) (lf 12148162724)) (node (lf 123710025179297) (lf 1130507970812559392) (lf 123710025179297) (lf 123710025179297)) (lf 3211583)) (node (node (lf 6375612447) (lf 6862999537914772619308) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 8855473088855513284672) (lf 106115624206496) (lf 106115624206496)) (node (lf 8121032807) (lf 1130525565549002822) (lf 8121032807) (lf 8121032807)) (lf 3383707)) (node (node (lf 12282306727) (lf 7896026217641687826484) (lf 12282306727) (lf 12282306727)) (node (lf 99739700883462732043010058) (lf 1080987063388209242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 8560181054193896308774) (lf 62129454063665) (lf 62129454063665)) (lf 128649974726663))) (node (node (node (lf 112161730035853) (lf 8265105201110486532124) (lf 112161730035853) (lf 112161730035853)) (node (lf 1958059) (lf 8486367065097252634678) (lf 1958059) (lf 1958059)) (node (lf 9076798002144061571222) (lf 1130522263121756172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293453)) (node (node (lf 14563860629) (lf 8855274917277769089064) (lf 14563860629) (lf 14563860629)) (node (lf 1107986125593821334) (lf 102263037837370) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772475619) (lf 1130534359360454692) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 123708011454621) (lf 819749698234925100) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778560579) (lf 1035940071327088716) (lf 6778560579) (lf 6778560579)) (node (lf 1080992019110461608) (lf 6125057697579801018376) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 1026913080728420363)) (node (node (lf 57727112241161) (lf 8265006135112823734324) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996941) (lf 131949851967578) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 7674737355146901635140) (lf 974931) (lf 974931)) (lf 7084306414808068325404))))) (node (node (node (node (node (lf 286727) (lf 8633832917002489233436) (lf 286727) (lf 286727)) (node (lf 57727112224777) (lf 864790092555223092) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 1026943868396666976) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666396739890462770) (lf 8560262135479863541828) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253963) (lf 1026906483659063324) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 7896125297933001785398) (lf 1450033) (lf 1450033)) (node (lf 6510288983) (lf 1130488178797658132) (lf 6510288983) (lf 6510288983)) (lf 3293455)) (node (node (lf 14563942549) (lf 864783493472190504) (lf 14563942549) (lf 14563942549)) (node (lf 8120623157) (lf 8855473085556978401338) (lf 8120623157) (lf 8120623157)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (lf 3178845)) (node (node (lf 2886000675) (lf 837764094731173932) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 8412724216084984234060) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 7231916385199915925512) (lf 1925227) (lf 1925227)) (lf 92367432777735))) (node (node (node (lf 2483101701) (lf 8412526031313100505116) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957412) (lf 963869284760207412) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449862223) (lf 1080989262948466788) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 1812111379) (lf 1035913684256079900) (lf 1812111379) (lf 1812111379)) (node (lf 16174686377) (lf 1035927976699183158) (lf 16174686377) (lf 16174686377)) (node (lf 745501) (lf 1130507970141470742) (lf 745501) (lf 745501)) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 8634040089182418419752) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 963875879414054976) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1062977070777794724) (lf 1130534359763107882) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3441003)) (node (node (lf 99517413499043) (lf 963864886311043116) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047012421) (lf 112158642733132) (lf 7047012421) (lf 7047012421)) (node (lf 16175177957) (lf 8560054939110678544396) (lf 16175177957) (lf 16175177957)) (lf 98964099989515))) (node (node (node (lf 7231862348606289805445) (lf 7527109337371195686940) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578930204834) (lf 8855464075059188760628) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1761491) (lf 1130488177992351752) (lf 1761491) (lf 1761491)) (lf 2048236)) (node (node (lf 12147925139) (lf 6715425583125804515368) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 8634112154473037873206) (lf 12148170899) (lf 12148170899)) (node (lf 105785658223678075989245982) (lf 1130512368456482842) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873)) (node (node (lf 88521223397517) (lf 8486529186987256873000) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935583414) (lf 8486511185782886891584) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870068535266394278) (lf 1130531062570352702) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)) (node (node (lf 8412526037914533249156) (lf 8855473077860397006892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094281) (lf 1026938371241181270) (lf 7047094281) (lf 7047094281)) (node (lf 13503521126143666995278) (lf 8560262115688654241824) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1053944574500093959))) (node (node (node (lf 42334217805837) (lf 864776898818342940) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 8264979114614571089974) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 1130485979237498892) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 10256632915856606773254) (lf 8264961092519480180776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309031) (lf 8855301948771138011194) (lf 4228309031) (lf 4228309031)) (node (lf 123709957996704) (lf 1130522264463933472) (lf 123709957996704) (lf 123709957996704)) (lf 3522881)) (node (node (lf 6375596055) (lf 8486313016404165951532) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1053947874377547840) (lf 13356277955) (lf 13356277955)) (node (lf 8121032805) (lf 1130525565817438282) (lf 8121032805) (lf 8121032805)) (lf 3539327)) (node (node (lf 1035927981128999074) (lf 8633895980591412068404) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13691871426) (lf 1080989262411497562) (lf 13691871426) (lf 13691871426)) (node (lf 132507192107185) (lf 8781695107665167712298) (lf 132507192107185) (lf 132507192107185)) (lf 1053967664244621323)))) (node (node (node (node (lf 548899) (lf 774704903854850076) (lf 548899) (lf 548899)) (node (lf 7046766601) (lf 8412634130898297126964) (lf 7046766601) (lf 7046766601)) (node (lf 1062963875027697804) (lf 1035951067651424352) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023603) (lf 8781695123058330501190) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 85769960767516) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 918834387595395126) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272279) (lf 1130500273425743892) (lf 15101272279) (lf 15101272279)) (lf 3162391)) (node (node (lf 972865490509791368) (lf 8633941009990616088616) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362510377) (lf 1053944575440011322) (lf 4362510377) (lf 4362510377)) (node (lf 13134550210374361710628) (lf 1130525563401519142) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3514795)) (node (node (lf 15235063971) (lf 7896071249239915102252) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 1008918474770874444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098538) (lf 8781505937789120135176) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 837764092583575559))) (node (node (node (lf 4630618117) (lf 810733702887145500) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 1053941275965472820) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 1053968764695822438) (lf 7583965261) (lf 7583965261)) (lf 7986798679)) (node (node (lf 10134659219) (lf 1080949680529866780) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 100064014581814) (lf 132504104607917) (lf 132504104607917)) (node (lf 1567305452923486236) (lf 1130517865746268182) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3162411)) (node (node (lf 10470252690) (lf 1026913080728829992) (lf 10470252690) (lf 10470252690)) (node (lf 1126002723126591642) (lf 8634040102376557953088) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273252903) (lf 1130514568956166192) (lf 57731273252903) (lf 57731273252903)) (lf 3309935)) (node (node (lf 95119098552453) (lf 1035922479141044268) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436399625) (lf 1080981565830021206) (lf 5436399625) (lf 5436399625)) (node (lf 15906676909) (lf 8560226075896518934540) (lf 15906676909) (lf 15906676909)) (lf 918834384642424843))) (node (node (node (lf 581639) (lf 8855274910680699322396) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 8855473082258443518004) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (lf 1720444884563640382)) (node (node (lf 12147925139) (lf 810740297943646248) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 8855491097756464660534) (lf 12550824099) (lf 12550824099)) (node (lf 15034212566) (lf 1130525562596212762) (lf 15034212566) (lf 15034212566)) (lf 3178809)) (node (node (lf 87971467575444) (lf 1035920281325846568) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356162593) (lf 1008911878103760960) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 1130517868833275972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251)) (node (node (lf 56628540153895) (lf 1053936878858616876) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532535098593296392) (lf 1053959969005453398) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16175194347) (lf 8560081973902582349860) (lf 16175194347) (lf 16175194347)) (lf 105561169854475))) (node (node (node (lf 95118293049477) (lf 8412634117704157593628) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 837769594302578742) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215052822) (lf 1130494775330652172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 8855256902879259574312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 8633995063081749282874) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 1130494776941264932) (lf 6913040483) (lf 6913040483)) (lf 3408201)) (node (node (lf 53330676293661) (lf 6863008545114027376684) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 963882476483821644) (lf 13624729795) (lf 13624729795)) (node (lf 7584161833) (lf 1130531063778312272) (lf 7584161833) (lf 7584161833)) (lf 85769960259591)) (node (node (lf 22542605918217) (lf 8264979113515059462196) (lf 22542605918217) (lf 22542605918217)) (node (lf 15705137346) (lf 1080990361923141722) (lf 15705137346) (lf 15705137346)) (node (lf 132506789224625) (lf 7674728336952530599984) (lf 132506789224625) (lf 132506789224625)) (lf 1080990361923141643)))) (node (node (node (node (lf 1597573) (lf 8855211860285916020764) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 918833288083767348) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 1053965466563592288) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 8781695128555888640080) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 8634085118581622439964) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333661736) (lf 8412679167994082541622) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376087627) (lf 1130525562193559572) (lf 6376087627) (lf 6376087627)) (lf 3293463)) (node (node (lf 118757994430600) (lf 918826689000734760) (lf 118757994430600) (lf 118757994430600)) (node (lf 1405158271735988264) (lf 918839883140268096) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 130307497681061) (lf 1130507971483648042) (lf 130307497681061) (lf 130307497681061)) (lf 3457381)) (node (node (lf 1351717) (lf 8486367059599694495788) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8855464088253328293964) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023324234498250) (lf 8560172030501967134728) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1035922479140667403))) (node (node (node (lf 11074084997) (lf 819740900128636956) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380184383498) (lf 8412724202890844700724) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 101553901350691461298487312) (lf 126452293894246) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577650871)) (node (node (lf 10403111059) (lf 6862963506918730334248) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 8855446061760190873654) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 1130534358420930582) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 1286173) (lf 92367030534184) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 1008911876090445888) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 1130531061630828592) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 125905424130181) (lf 8412724198492798189612) (lf 125905424130181) (lf 125905424130181)) (node (lf 5973352517) (lf 8486511197877514797142) (lf 5973352517) (lf 5973352517)) (node (lf 62129856929895) (lf 8191291198819703324692) (lf 62129856929895) (lf 62129856929895)) (lf 1053942375476805643))) (node (node (node (lf 11342520453) (lf 7896071240443822080028) (lf 11342520453) (lf 11342520453)) (node (lf 1351104630041640972) (lf 1053941276905127988) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14497235140) (lf 1130512367248523272) (lf 14497235140) (lf 14497235140)) (lf 3187075)) (node (node (lf 12147925125) (lf 8633886966795087544360) (lf 12147925125) (lf 12147925125)) (node (lf 3557187621) (lf 1080963974583681078) (lf 3557187621) (lf 3557187621)) (node (lf 53332689952801) (lf 1130494776672829472) (lf 53332689952801) (lf 53332689952801)) (lf 3440955)) (node (node (lf 2214846491) (lf 1080956277599633448) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 1026926276210622528) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047274597) (lf 1130514570432561222) (lf 7047274597) (lf 7047274597)) (lf 3219847)) (node (node (lf 10847144912192639614982) (lf 94566456688684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 1026943867054456922) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 8560289139485441769508) (lf 1974385) (lf 1974385)) (lf 125351037190155))) (node (node (node (lf 94568470126724) (lf 918820093944234012) (lf 94568470126724) (lf 94568470126724)) (node (lf 1958065) (lf 864791190053584950) (lf 1958065) (lf 1958065)) (node (lf 122609976533143) (lf 1130512367516958732) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 117659959222418) (lf 8264979106917989695528) (lf 117659959222418) (lf 117659959222418)) (node (lf 855784546461073558) (lf 1053944574500356154) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772459235) (lf 1130512369127571492) (lf 15772459235) (lf 15772459235)) (lf 3260747)) (node (node (lf 10625756967207516225552) (lf 8412535047308448284716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 963882478497087564) (lf 15235375299) (lf 15235375299)) (node (lf 132506789404841) (lf 1130534362850115672) (lf 132506789404841) (lf 132506789404841)) (lf 810740295393411083)) (node (node (lf 57727649128487) (lf 7527136372163099492404) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 128650914381914) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367650955440) (lf 8781541996272953114686) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 6346436651858344083484)))) (node (node (node (node (lf 106663500726404) (lf 7084360458003596869660) (lf 106663500726404) (lf 106663500726404)) (node (lf 128104984289445) (lf 8486466143189543338036) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989323) (lf 8855473108646722584676) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 5436088337) (lf 8855464061865049227292) (lf 5436088337) (lf 5436088337)) (node (lf 11879686313) (lf 963870383869182006) (lf 11879686313) (lf 11879686313)) (node (lf 50033349713947) (lf 1130493676490096662) (lf 50033349713947) (lf 50033349713947)) (lf 3178785)) (node (node (lf 50031738724379) (lf 8633995053186144632872) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 8633995066380284166208) (lf 32439015923739) (lf 32439015923739)) (node (lf 1062977070778040516) (lf 1130517867088445482) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424615)) (node (node (lf 55528894341157) (lf 8633995055385167888428) (lf 55528894341157) (lf 55528894341157)) (node (lf 15436792007) (lf 1035940072535146572) (lf 15436792007) (lf 15436792007)) (node (lf 16175177963) (lf 7969930263337716285448) (lf 16175177963) (lf 16175177963)) (lf 819754091852234763))) (node (node (node (lf 13221601413) (lf 8633895967397272535068) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 1008905280631341108) (lf 129204227498147) (lf 129204227498147)) (node (lf 16107839692) (lf 131949852033136) (lf 16107839692) (lf 16107839692)) (lf 1693419988264484952)) (node (node (lf 1220629) (lf 8633850937998068514856) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 8634103147273783115830) (lf 3959840787) (lf 3959840787)) (node (lf 69825364451359) (lf 1130496975293464602) (lf 69825364451359) (lf 69825364451359)) (lf 3178801)) (node (node (lf 1946378261) (lf 8634085125178692206632) (lf 1946378261) (lf 1946378261)) (node (lf 106115691405495) (lf 1080969471202115648) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407277777095) (lf 1130514569895690302) (lf 131407277777095) (lf 131407277777095)) (lf 3391859)) (node (node (lf 125906229436549) (lf 1008900882987483180) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973254153) (lf 1008923972731666518) (lf 5973254153) (lf 5973254153)) (node (lf 69826572574799) (lf 8781695096670051434518) (lf 69826572574799) (lf 69826572574799)) (lf 864793387331960839))) (node (node (node (lf 352267) (lf 8486367050803601473564) (lf 352267) (lf 352267)) (node (lf 130304007577771) (lf 98964503199796) (lf 130304007577771) (lf 130304007577771)) (node (lf 14497120404) (lf 1130525561388253192) (lf 14497120404) (lf 14497120404)) (lf 3260675)) (node (node (lf 10537312389) (lf 7084369471799921393704) (lf 10537312389) (lf 10537312389)) (node (lf 12148162708) (lf 8265006138411358617658) (lf 12148162708) (lf 12148162708)) (node (lf 123710025113761) (lf 1130511269347491872) (lf 123710025113761) (lf 123710025113761)) (lf 3277119)) (node (node (lf 2080595991) (lf 7084360466799689891884) (lf 2080595991) (lf 2080595991)) (node (lf 12953452704) (lf 1035933475465379904) (lf 12953452704) (lf 12953452704)) (node (lf 7047274537) (lf 1130531063107223622) (lf 7047274537) (lf 7047274537)) (lf 3408255)) (node (node (lf 15503532199) (lf 819754094268170292) (lf 15503532199) (lf 15503532199)) (node (lf 99740291179273090748661770) (lf 123153356161114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662138960) (lf 8560262118987189125158) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 8053800971))) (node (node (node (lf 918828892453707908) (lf 8634040082585348653084) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564839) (lf 8633941017687197483062) (lf 1564839) (lf 1564839)) (node (lf 9076770979996205891734) (lf 1130525561656688652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 10805764233) (lf 837761897721184296) (lf 10805764233) (lf 10805764233)) (node (lf 1107989974220062870) (lf 8855446063959214129210) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15504007363) (lf 1130496976098770982) (lf 15504007363) (lf 15504007363)) (lf 3424599)) (node (node (lf 15101075617) (lf 819749698637578284) (lf 15101075617) (lf 15101075617)) (node (lf 6778626117) (lf 1053954470105006156) (lf 6778626117) (lf 6778626117)) (node (lf 1080992019110461608) (lf 6493992579054663139336) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 1035920280117379083)) (node (node (lf 3288670245) (lf 8412580087702768582708) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 8456699994) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 7969885260326791331908) (lf 974899) (lf 974899)) (lf 756690505345335324))))) (node (node (node (node (node (lf 548871) (lf 756690507358601244) (lf 548871) (lf 548871)) (node (lf 3288670217) (lf 864790092957876276) (lf 3288670217) (lf 3288670217)) (node (lf 114912724033677) (lf 1026943868799320160) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 7969930297422576746566) (lf 2056439) (lf 2056439))) (node (node (lf 253959) (lf 1035913683048022044) (lf 253959) (lf 253959)) (node (lf 35737416605737) (lf 918834385582129206) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 1130491477332590612) (lf 66526963769431) (lf 66526963769431)) (lf 3178773)) (node (node (lf 14563844233) (lf 8265006128515753967656) (lf 14563844233) (lf 14563844233)) (node (lf 4362526761) (lf 1035930176930496570) (lf 4362526761) (lf 4362526761)) (node (lf 55531981545509) (lf 1130514568285077542) (lf 55531981545509) (lf 55531981545509)) (lf 3277151)) (node (node (lf 11208532131) (lf 8486340038001930223660) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 8486511192379956658252) (lf 13758931077) (lf 13758931077)) (node (lf 61030076604459) (lf 7305703361494888349704) (lf 61030076604459) (lf 61030076604459)) (lf 92367432777739))) (node (node (node (lf 4630585349) (lf 8486313007608072929308) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 1008905279020679220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 1080989263351119972) (lf 1712209) (lf 1712209)) (lf 8523800679)) (node (node (lf 1812127763) (lf 1035913684658733084) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 1053942375477100598) (lf 16174817457) (lf 16174817457)) (node (lf 794701) (lf 1130511268676403222) (lf 794701) (lf 794701)) (lf 3227943)) (node (node (lf 85232590957988797898440714) (lf 8855401018067335692328) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11584834533905444192282) (lf 8265105220901695832128) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 125905692565667) (lf 963864886713696300) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294601) (lf 1008923970718351446) (lf 4765294601) (lf 4765294601)) (node (lf 16175177933) (lf 8560081960708442816524) (lf 16175177933) (lf 16175177933)) (lf 98964502642699))) (node (node (node (lf 73735) (lf 837755298638151708) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1026919679140855860) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 1130491476527284232) (lf 1728707) (lf 1728707)) (lf 69826975227999)) (node (node (lf 1220755) (lf 7084360464600666636328) (lf 1220755) (lf 1220755)) (node (lf 12550856883) (lf 8855473083357955145782) (lf 12550856883) (lf 12550856883)) (node (lf 15034212566) (lf 1130514567479771162) (lf 15034212566) (lf 15034212566)) (lf 3391797)) (node (node (lf 86322065875085) (lf 8855464068462118993960) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 8634085138372831739968) (lf 1581121) (lf 1581121)) (node (lf 8781695141208057757862) (lf 1130534361105285182) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375481)) (node (node (lf 8412526040113556504708) (lf 1035922480349102124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159817) (lf 1035945570093285462) (lf 7047159817) (lf 7047159817)) (node (lf 13503584177088541540430) (lf 6494001601647080685604) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 1080966172666970123))) (node (node (node (lf 80999653353768227677749252) (lf 7896125283639350624284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 8412553067204515938358) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 1130488178260787212) (lf 52232641372183) (lf 52232641372183)) (lf 3449251)) (node (node (lf 10256777031044682629126) (lf 8412535045109425029160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228309015) (lf 864793391090106426) (lf 4228309015) (lf 4228309015)) (node (lf 1013431976446263456) (lf 1130525562998865952) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567)) (node (node (lf 6375858207) (lf 8633886968994110799916) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1080969471739166784) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 1130531063375659082) (lf 66527500738601) (lf 66527500738601)) (lf 1008892084880637959)) (node (node (lf 1384489) (lf 8855256909476329340980) (lf 1384489) (lf 1384489)) (node (lf 128656552321218) (lf 125352379449434) (lf 128656552321218) (lf 128656552321218)) (node (lf 132507192074449) (lf 7969849220534656024624) (lf 132507192074449) (lf 132507192074449)) (lf 125352782102539)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264916049926136627228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 8486421107193269551156) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062962225558880396) (lf 1035951068054077536) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 8781695125257353756746) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 85770363420700) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 918834387998048310) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777879) (lf 1130507970007253012) (lf 1777879) (lf 1777879)) (lf 3211543)) (node (node (lf 118757994446996) (lf 8855301938875533361192) (lf 118757994446996) (lf 118757994446996)) (node (lf 8120705077) (lf 1053944575842664506) (lf 8120705077) (lf 8120705077)) (node (lf 1603336999258325028) (lf 1130531060959739942) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461)) (node (node (lf 11476983971) (lf 864785692495446060) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1008918475173527628) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 7305793433487435923464) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 864785690750451719))) (node (node (node (lf 2483200005) (lf 7084369465202851627036) (lf 2483200005) (lf 2483200005)) (node (lf 58827831861283) (lf 1080962874132348980) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192781) (lf 1053968765098475622) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 10403094675) (lf 85770363666460) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607913) (lf 8412724203990356328502) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 1130522263792844822) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 12483526811) (lf 1035920280117788712) (lf 12483526811) (lf 12483526811)) (node (lf 1564735) (lf 8855401031261475225664) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 1130517867491098672) (lf 61029808365639) (lf 61029808365639)) (lf 3375473)) (node (node (lf 125905692598437) (lf 1053936877918961708) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159879) (lf 117655797973078) (lf 7047159879) (lf 7047159879)) (node (lf 15906480301) (lf 8560262104693537964044) (lf 15906480301) (lf 15906480301)) (lf 100061598367755))) (node (node (node (lf 1122313) (lf 837755300651417628) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1035926878395613236) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352197) (lf 1130500272620437512) (lf 14564352197) (lf 14564352197)) (lf 1720444884563509310)) (node (node (lf 10537312389) (lf 8264952085320225423400) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 1053942376416755766) (lf 12550824083) (lf 12550824083)) (node (lf 1827030) (lf 1130531060154433562) (lf 1827030) (lf 1827030)) (lf 3211577)) (node (node (lf 87971467575436) (lf 8855491090059883266088) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362477601) (lf 8486529200181396406336) (lf 4362477601) (lf 4362477601)) (node (lf 1908841) (lf 1130522266879852612) (lf 1908841) (lf 1908841)) (lf 3473785)) (node (node (lf 10846928731713944436742) (lf 1053936879261270060) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12101532535098593280008) (lf 1080981566367072342) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175194343) (lf 8560181053094384680996) (lf 16175194343) (lf 16175194343)) (lf 1026932871938015243))) (node (node (node (lf 112710479093893) (lf 8486421093999130017820) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450155) (lf 837769594705231926) (lf 1450155) (lf 1450155)) (node (lf 122610110881991) (lf 1130496974353940492) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 12282159251) (lf 819747499211669544) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 963872580879171642) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181475939) (lf 1130496975964553252) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 10625612834976808796176) (lf 7084369473998944649260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 8265105227498765598796) (lf 14161600707) (lf 14161600707)) (node (lf 8121032745) (lf 1130534362313244752) (lf 8121032745) (lf 8121032745)) (lf 85769960259595)) (node (node (lf 57727112241189) (lf 8412553066105004310580) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 126451891093594) (lf 1679437) (lf 1679437)) (node (lf 1085498367919587536) (lf 7674737344151785357360) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 126451891093515)))) (node (node (node (node (lf 1335443) (lf 774704905868115996) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 963869282344288308) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376005711) (lf 1080987063925211232) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 8781695132953935151192) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 8855446047466539712540) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914660876304) (lf 8486466144289054965814) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6376087579) (lf 1130534358286712852) (lf 6376087579) (lf 6376087579)) (lf 3195163)) (node (node (lf 1269787) (lf 8265060171711282511912) (lf 1269787) (lf 1269787)) (node (lf 1405189058732671016) (lf 8265060184905422045248) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 125909316706469) (lf 1130511270018580522) (lf 125909316706469) (lf 125909316706469)) (lf 3539301)) (node (node (lf 29140078370853) (lf 8633941012189639344172) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362927298) (lf 1026932873280389196) (lf 14362927298) (lf 14362927298)) (node (lf 9224444023324234498218) (lf 7674737322161552801800) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1053936877918584843))) (node (node (node (lf 13221568645) (lf 8264961085922410414108) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 8486511179185817124916) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132506252353741) (lf 1080992561483350122) (lf 132506252353741) (lf 132506252353741)) (lf 135805122822326)) (node (node (lf 12013756563) (lf 7084324435803647606824) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1008906380142968886) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701903) (lf 1130491477735243802) (lf 69825498701903) (lf 69825498701903)) (lf 3375405)) (node (node (lf 18143888236565) (lf 92367433187368) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 1026926274868363328) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 1130534360165761072) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3482023)) (node (node (lf 99517413499013) (lf 8486511174787770613804) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094341) (lf 8634085150467459645526) (lf 7047094341) (lf 7047094341)) (node (lf 69826572574827) (lf 8560226080294565445652) (lf 69826572574827) (lf 69826572574827)) (lf 1080963973643681803))) (node (node (node (lf 11275411588) (lf 864776896402423836) (lf 11275411588) (lf 11275411588)) (node (lf 1351106279510409228) (lf 1053941277307781172) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14497235092) (lf 1130514566271811592) (lf 14497235092) (lf 14497235092)) (lf 3195139)) (node (node (lf 1220741) (lf 8855247895680004816936) (lf 1220741) (lf 1220741)) (node (lf 3557072917) (lf 100064014827574) (lf 3557072917) (lf 3557072917)) (node (lf 12986944728738332016672) (lf 1130496975696117792) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473723)) (node (node (lf 2214846487) (lf 1080956278002286632) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 1026926276613275712) (lf 12953567408) (lf 12953567408)) (node (lf 66528037642343) (lf 1130517868967493702) (lf 66528037642343) (lf 66528037642343)) (lf 3416479)) (node (node (lf 100616656707747) (lf 7084369478396991160372) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979639883) (lf 1035951066443415642) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 8781695104366632828964) (lf 62129856913457) (lf 62129856913457)) (lf 126450683035655))) (node (node (node (lf 112160656171140) (lf 918820094346887196) (lf 112160656171140) (lf 112160656171140)) (node (lf 1400999) (lf 8265006136212335362102) (lf 1400999) (lf 1400999)) (node (lf 9076798002144061571270) (lf 1130514566540247052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 10805764245) (lf 8486340035802906968104) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974220161190) (lf 1080966172667232314) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15369789635) (lf 1130514568150859812) (lf 15369789635) (lf 15369789635)) (lf 3293515)) (node (node (lf 12953329821) (lf 8486322023603420708908) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 1008918473160212556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388457) (lf 1130534363252768862) (lf 132506789388457) (lf 132506789388457)) (lf 819747494782369803)) (node (node (lf 2751782921) (lf 7896071253637961613364) (lf 2751782921) (lf 2751782921)) (node (lf 5167996997) (lf 128651317035098) (lf 5167996997) (lf 5167996997)) (node (lf 1085497268139327664) (lf 8781587032269226901566) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 6641584557038233780252)))) (node (node (node (node (lf 1089541) (lf 7527082315773431414812) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 8634040095779488186420) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731147) (lf 1035953266674679908) (lf 7449731147) (lf 7449731147)) (lf 8523817079)) (node (node (lf 5436219409) (lf 1026906485001322524) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 963870384271835190) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 1130494776001740822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244321)) (node (node (lf 50031738740763) (lf 8855355982071061905448) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 8855355995265201438784) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062977070778040484) (lf 1130522265135022122) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457383)) (node (node (lf 95119098552483) (lf 963864884297777196) (lf 95119098552483) (lf 95119098552483)) (node (lf 126458200121538) (lf 1035940072937799756) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726117) (lf 8560226073697495678984) (lf 15906726117) (lf 15906726117)) (lf 864790088797028363))) (node (node (node (lf 11074183301) (lf 8855256896282189807644) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 1008905281033994292) (lf 129205167038635) (lf 129205167038635)) (node (lf 16107962577) (lf 1130480481410842632) (lf 16107962577) (lf 16107962577)) (lf 2056427)) (node (node (lf 10182836931262867980292) (lf 8855211866882985787432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 8855464076158700388406) (lf 12282405043) (lf 12282405043)) (node (lf 69825364418639) (lf 1130500273828397082) (lf 69825364418639) (lf 69825364418639)) (lf 3211569)) (node (node (lf 1946378253) (lf 8855446054063609479208) (lf 1946378253) (lf 1946378253)) (node (lf 12953575611) (lf 105561170067520) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 1130517868430622782) (lf 128108608413863) (lf 128108608413863)) (lf 3424627)) (node (node (lf 6641602578041397330052) (lf 8634103141776224976940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7046995977) (lf 8486529212276024311894) (lf 7046995977) (lf 7046995977)) (node (lf 69826438324327) (lf 8781695098869074690074) (lf 69826438324327) (lf 69826438324327)) (lf 918836583665713159))) (node (node (node (lf 614411) (lf 8633941003393546321948) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 7084387493895012302902) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (lf 3285391)) (node (node (lf 12147990677) (lf 7527091329569755938856) (lf 12147990677) (lf 12147990677)) (node (lf 99517749035156) (lf 8412580091001303466042) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622460577) (lf 1130512368859136032) (lf 123709622460577) (lf 123709622460577)) (lf 3309887)) (node (node (lf 4228112411) (lf 7896017206044386557996) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1035933475868033088) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1130534361642156102) (lf 66528037642341) (lf 66528037642341)) (lf 3441023)) (node (node (lf 127005875314855) (lf 8264961099116549947444) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385855918090) (lf 123153758814298) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1657386792662138928) (lf 8781695105466144456742) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1035951066443415563))) (node (node (node (lf 139275) (lf 8855401011470265925660) (lf 139275) (lf 139275)) (node (lf 1958055) (lf 8855301946572114755638) (lf 1958055) (lf 1958055)) (node (lf 9076798002144061472918) (lf 1130531059214909452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 14563942551) (lf 837761898123837480) (lf 14563942551) (lf 14563942551)) (node (lf 9076653868811560468630) (lf 1008908579166224442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 1130500274633703462) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 1080976068271882316) (lf 13758931139) (lf 13758931139)) (node (lf 128108541542568) (lf 8560027915313891016712) (lf 128108541542568) (lf 128108541542568)) (lf 1053934678895296519)) (node (node (lf 26940786647049) (lf 8486367063997741006900) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323595) (lf 8486529217773582450784) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 8560181070686570725444) (lf 811091) (lf 811091)) (lf 8264898035527627112476))))))
set_option maxRecDepth 524288 in
private def p33847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349422f8eb91d2302840538e909d7f3adc6bb8cb5009202141a3827304f234dc692805d1d7b39947438ceb1d7738fc6b74eb7996a01240428641101612ec75b805f0936334409982790142349475c83470c8204bc04282731a6e39947518ceb012205146404eb9809219041a282e304fa03b46888695030a073c33186aa9d6f190431f8d69092e334475ac1331d6700641f64eb184fa0bea757c80b07ae19442c58ead8eba1c8e3ab872292b709cc1ae468b8d56022c33186848cf3190475341c982f2132a043ce3f1aed02160438ea919d60214668815d196a03cc4d580f703ce184c33c82dd0383070400981c88cf319043098cfb05be066c4b0811f12b502167548ceb010a020c07989ab0c8204bc0998143026a051400880170142325c640802900ce19e432d868b010e079c0e18cfb033602fa754c64102aa055c7544e97830a073a39aceab099635da043c0870c8209f413982791d56344469b8d251aee061426784cb08be1cd41a282e3039e1aa432f86931d2e334409980a1016a03a465a4e9782ba03c465a4735810a020c1a38ead0526334435e81550caa33ac356817b0462047c08c880c81e719040798345068e1cd40f3827d04e609e46888d371a4a012c0c2805d1d2e020c14986bd0caa1ab41188eab1aee132c7568cd1023e055408c8ceb02f62032756c641025e04cc0bd80b519d6055c65a4eab8c8205940b08ea9996a3344753c0b502653a5e0f383471cca33ac7438d6f1c7e35dc4058ea30122025c6408c611d2e3a960bb80749d470a4c750c08b0d7a3a763a9867c9d0f18fc04f82930d7a195433e808b082610543fa4e658c82026c14986bd0d86195432f867d0d42022c4058d77099613440b98135139a04bc66849cd826a04dc09c8c97190200e601c8074901718fc210841d0feb357c7308d688e6b03cc13e82731a2234dc0f886410c26230445988b9116a0c1445882dd018a03443fa81311d0d19a6732864c8ccf09f468843cf8cd21cd2079c80b079e275431f89cd01e60cbc74e8c610cce2304103866b84e634da333c54f0aee15cc4e889c709e2189c32687590ebe19ac333872f0e3a17741d685369d3b3a5c02b82211a6e0424675835d069e26621e7c54f01e6120c1978e99079e188431189c9134e15c474e4e9f9d2e015a74ec9d3092226f4218843f1add3a5e321860f006a00dc29143cf865e03cc241854f1d3218fc4e7863d0e8e1d3c33586690e321bbc74e89d30aee15c446189c909e214dc29c8e9f18c20f3c1d08e96879f3184321860f079e0de402b80350a453a7e1d681f31ade17b469b4e9d8a9e03cc241863d0e96199c39987470cd60cbc74c85df0bba0a1421889bd1d3a27242b988c3051e266c74f8c61075a07cc6af853f1a213a7e084835c9d3b1c6431f89cf09e214dc1c88491134d3a6630f864d1c5f38bc31e480b8c86183c28f851d1d3235e42ad856b0086190c74e8c6100ae391c40585f113893a760218d790c26183c30383b31abe39041b285451016061c0df8e9b803a031416e4e998c1e190c28f851d008635e474c88c100ae08346304e999016271c6bc86430ab227442f88e410436357c1d98c609017183c303880a81e7190c30786071aea03cc28f851d1af2010c1d783c71abe318472080571017077c2a240f3901618fc07989cc9d27005400d81be81e7153c4058d7513aa03cc4e885770ae2271c31384f11d261d7c333871d0a6e0ec41d18c611d2f354c74ac03700ad3a4e4ea8983865e1932079c80b136227542a7832f0c22181c4c185dd0e5e19ac39087590ca2193425784bb0bf226942c5847b093603cc748ce8b19a1260e6ba83a9076a0f0c6af8d5318c2390401b857300ad202e74480f11aea03bc7458cd10c821844244899f1306047422b80d310153a3e213840a9d1b06cc16d4e8b8c8204ca744c27d1d053a1e08e8cd09d07184c30382fa935726ac74189c0935726ac320834504e63a160be835c9d07184c1a08993061e26d44b14e8181e20bea73fc6210ab618f273ec61f0c9d1b1e3ab86c69cf7034473b4e798c5a0e442344e77857e0b7273ace5300391b8633586e09ce718ac3274e7181a60532737c445091e39b606984569cd70b044dac0d905b926ae4da84a113551cfe39f86048df71d6c37d46c98e9a1b222f1c5e30c8939a62d583850815399e3258e658bba1d643ad872e9cc70cac13c832c9cc30db41f64b91972239842a8855f173939865d0855317352e465cb8b950aae2e4272fce5f1b3a0eac6cc4e5f9cb2367c1d78d969cbb0a5c72dc6a30ea61af2196c6410659131e23a84c69cb30f041d48d9a9caf1cac3494e5585820b6a729c18b031a186a728c63f07d9393e2f782750bed3936304861508f5392e71f8e449c9318fc3208b0e9c8f086c02b447f843e015a23cc47f0c1611e2722cc5709363172721c1b30a4938f61b38e3c9c830d941cc4e3f89ba132a71ec3fd07c938ee0de81a9003938e630886449c6f1d2471ac7570e2138ce2d786449c63186430581df05f538be3a38e2d8eb61d62715c44708920072714c28b0bc1389e15c8331063d0f26242842b07913896244848b164d388e244848b1525388671083090626239424388e09c4338841858a73090e29da710c903090e241a70fc309062623b270ecb31090a2d2a70dc42d08622e321e4c3910791) (ReplayFast.packedGroup 6 0x3b9605080a71d1632f2771ccc51cc2331a770c049012e081c045867d0d02195432d866d0d223b7e029800101c911fe01a847e85330a640454edd806a015a76dc06705263b6633b8ed78eaa1afa76ac1771d813b4e3a286909da318fc5b48b610b7e2d6a765c09b069e3a8a761c34f19bd3aee3488e578e8a1a02362ce5701c90a6634282990cc61b1275cc20718893aa67548ccd02ca3262754c15d02c232c2002c63f05263a8c35e80050092013432a8ca119521ab473082330b0e32aa74ec05b00ba32f2748c09f012e3162743ccbf02ba328a732ccbd02ba328201cc1490071396e02482d710fb0c54072887d0d992f3637983dc90fb1d4c346473580a6022c74e866c8d3705dc1ae468f8c8208b447f85bf11ed19ae31f88bd118616fc45d40879cb60a4a003c66b010e001c32182850ce309e4133465f809619040458ea30d020d1c32d83450d4e0b8c0e7408784fa19c46308d11010e33ac3478ebc810f197c00382611a6e19c4630809704be3494688818500961a6c02e82470c8221f41a2834702fa1cd4043487d9a22012c309860705c60bec0e78ea90f231e4435140879d0e3a8c6b7880b010d19c632f800704be349468881850d3619c409a8ec119a221f402580fd196a3a44174815d1cc921f633881351d823344309860719d63af409b82fb01f2325a34dc65f000e098469b869b03e2344234dc65f000e098469b820710fa3182338c65f000e098469b8bcd18c2081c32f869b19d61b04668867105c62f346308047000e097c6928eb90caa1a343518e971a220bc465a8e9102ba039275cc6710cbe001c1308d37179a318404b869b19d6184c303866d1d523ac2360c1451d8119c632f800704c234dc5e68c61012e011c34d8ceb04be34941238641068a0d1c13e8d11040e061414986bd0d82195432d86a30ce2073c1748ea919693aae01180529d53011c07b80530046325a5e6c69b19d61904308860710fa34445e6834501fa05dc084817d196a35d426582e91aee11ec2318832979b1a6c675887d0c26181c07e82fa90fb197c37ac03b0422015a34dc65f000e098469b825f1a4a3aa404d827d1a22061434d82e31da11a6e0b48ebc8d1f197c00382611a6e07cc12f8d25030a012c04d8247069e0b8c1498e5b039d199e3a986a28cbf001c263c273010b190c040c27904d1001e13c8d251d8609cc69b8085049632041248cfb007601d40a28cd1026a021413c8d251d8609cc69b824b1902092467d803b00ea052464b807900ba02940408007196a01240ae866701ca1a4432d86810116131c4058d691aee104c75d40078102021413c8d251d8609cc69b824b1902092467d803b00ea01e400384c71ad2126c6bb8e3f1ade133c2388d75075211d46af44c78c7e398420184011abe354c1d08d6e800f34dc1258c810292325c052805d0c7e001c6b48e610802357c6b7804d082a07246bb81610246022c34b81278eaa19fa003cd37049632040a48c97014a0fbc02e86430c7e1a3c6b785f30826001c7558d77098e1bd432f869b024e08b45f9817705162cea263c05d07b60d8c6af8179098d001e09186970d36196432f867f0dea022c00383da8d1f0fbc71f84071aee354c40581611d95020676182731a6e027c6b78e3f1aee020465a8eb91a6d0206257808301023b0c04282791a4a017431f86110c0e038c748866701ca1a3c32c86970242048c116849b1ad239846af848108ce21f45e6817909662eda333c2e90ccd3b2e1b0812307b61a6c39586f49d8f1a740b84ec399d63b0c13c8d251d7a3b1c1788d11030a0b8c6758ea91d9619ac768c04b03e20d3c0e7816f0d461d4c34e4ecf82de3b360458e9d0d393b2e7638ceb011e02546408c61006219e403a8ec981f20532763ce891d793b1601880569d8704d476089cd19a13b06320812e9d7b19044ad83449d5f195433680529ccb03944d3c1cf0d261cac354479981ca014c34687918ea619b2079c7550d110216042827d04e634440f88d36810b021413c8d2500ba190431f80f30f2226bc4c2822f0f320d144c782e304fa09cc6888d37039e1a9c32d8681134e0d3c6758e6501e2267a732c79108be133c6bb880b1d72022a4d3cebd0f330d1c13c8d2501e61e44042805d0f3209cc69b8e871cca35bc6758e3f1aee202c75c8ea290330fbc1ed4799996a03cc13e83411a220ba44b840f3810a09e4692805d01e61e6440c834704fa09cc1a08d111a6e25f47438e651ade33ac71f8d771d5e0ba465a481984f234940798641068a266c1398d371d7a0d3c675881901e2269a40cc641131619e4668811d1032117c2678d77096205e44de4ebd8c8209f474183449d6f1d6c39d40f381e60d1c042805d1d6e35dc13e82731a2234dc0258ebc9d7f02746b74eb780ba03cc1a38eb7010a3aba75cc09701fa3182757c80b0c7e09f413986791a2234dc668804b1d46126c74380911d7235a24d5c40107d103ce75b808501e626ac320863f065e0d1417182f104e609e468886791a6e34940258185039e334402e86a30d4a1a9c32a86590cb61af43578681046613bc7578d771016126c0458d69013e024475cc3e91ade10046404eaf9a22012c3078607095e133c23a8d5f0a9a3ae41a78eaf19d6022c71f809f1add3ae602589951d0e0a54313852d1ccd3ade0428cb51d6e35dc75f8279099e)) (q (ReplayFast.packedGroup 6 0x333471f835c938b0174362867f0d02196432d86f30d4e0fe46828d0719da0d8c1ee803b1de5268e02e86c51a12355c66483f908463bec35349878c8218fc7788c2a845f05ac08c805d04fa1b14303860f0a9a19e4003807f03ce190c1178cbb030a0fe435186a50caa196435e86af0466161c66389ab0be6332404f85d913a508be3218119045608bc133816b00ba09f436286070c1e1534003807f03ce268c2f98987138a27242ec85d71e0e34246ab8d6d030a0fe4211821f0d4a3a4432c865f0d5e047c1198d718b6e2fc24e4c63f1e0a01cc1f449c580ba19046b08f011a0e027c2ec81850cbe2fb408f8b049347190c08c822b045e099c0b5805d04fa1b14303860f0a9a19e4003807f03ce26ac78089a3130e341c0c283f90d4a19643578233046227147828ec9102127160f385d70b6e359c5f8821f023e315c04b865e930f18fc4c349a38c8608ac13381e70c7e17542f8821f1022261e2c3849917d520466838c5707f2025c72e422f82d6046402e827d0c0e183c2a6867900fe079c00386430c8218fc4d68987138627244e2822f0b0e170c2f989ab1a0e331c08f811d0cbe204404d80971d92392c670416b8232017413e86c50c0e183c2a68679000e01fc0f386430c8218fc04289a3029e35c4788824b012226b44c389c3138a204411785f3023a3c2465d8cb7136e05ac32f4f1180ba31b46338c6907f2026c0aa868a9e13190431f89ad130e270c4e288110b0e10dc08e83e9198d35c631f8419084a108c7808c751aae356c1f4824b099610dc4e249a380fe001c6b889a3083210942118d571c7e356a6b8c097012203f461f49a3810a046413e86070c1e153433c807f03ce001c32189a30be627141258c7518ce31e42ec83ad1e0a3b2461f49c58c7e270c4e485b71389268e36286790c22181c71f8efd049626b44e480ff08ee271c4d184bb091235c277ec05d18da319c63e8efd07f1046613e86c50c0e183c2a68679000e01fc08c82791a32313421180971e1231bc01083ad07620e9c68e8d1f1a2e38f468d80ff18de32f474e863f029e335c09c8f1111420f544434f1182aa04e404580691e1f19f43a986749e133c2408c8279189a34641d683a71a3a345c786c4071e1700f403c4f09823209e46268d190cf2190c042826700760eb41d883a71a3a347c68b840700ee114c21d84df0299046613c827d0d8a181c307854d0cf2001c03f81e70c863a7467e8cbd1a32108c76481191e0a17c410f826719de06040e886a30caa1af44538c6f0122093c14b48a7806201d208cc1e70c8618fc2eb8d23043e099c677818103a21a9c32d86811e0e046445085b7114d046608c811d01160a344d64f078c8218fc58485b716053c163208bed160a04744514ec981fa3b22781c03100660542780c41f0846355277dc65b023e3bea77ec6a702c2196c77dc68101153be6691863b1a3d274e320863f18562c1411682968d8b012c0268d048cc7117c26743f9830a074203fc1e704fa001c67f83f913a601fc36282791a263bf43318d2f013a03f466c46638062061433c8cbf1df21a9435586590cc63bec3758d331dde012c4d58d2d099e3ba422f8d2b0a6a3bfe1b183929df33be417180fd1d793bf667f82791a26061433c8cbf00fe012c0f38c4f012a026466c8d2f1c7e088c699803b1df6196435281d10a4e14d46958e41073a34a423983bd1a613bee77786af0de626ac6968587093608cc1ef82471de70fbc03c49ab8c7e26aa362c27d19fe0fe413c8d13030a328c4e980830096079c74182e90d82073c65f86a9014e1b12778c22d16093a0e32086130c0e0bec1ae834493a70fe413e8cff000e3bf413c8d1313a63a0c77d49d3830a3bbc02581e70c7e19e465f89d303a2149c29a8d2b1cc23bc4696808b0b0e19fc32c86f31dd234cc24d83e106be0e624e9c679197e3bbc02586a70cb61a040458ef302c2274c66c4efd80ba3bd277dcca31dde012c0f3808b0d02196c35382e91df3012c74b8ef584f2344a741cef31d0e25de3608cd887f3001c777827d19fe012c3208c7104f201646898e83068a0fe44bb808b1de6336477a8ca31d0e05947608d331def05ec2654ef58cf232fc0b089d39a6638fc4e98d2e9de705540ab8cbf0cf2328a778c679197e0584775cd331dd311d42674977830a016402581e70c7e19f433f86810caa196432d866d0d5e1a9c0e8852b0a6a34d46958e611a5a161c119824d19e2087c627802100a50fe67418641068a021413c8d1318e209f467f80070c8618fc0478093011a33646978c4f1dd20fe410f85f11a6a04242958d310c7630d461685b718610fe66388cf1049a0fe4695853512ee0ba44cec0fd19450fe663886430c7e39847208d2d1a52103c2c383f913393ba630786070a8a15d40be843e9d0709f40038ee91a5e33fc13c8d13030a079c02582e3039e1a9c32d868118e2016477786130c0e3a0c045808f19b23bac17d4eef8c7e107c2118eed9a5a39846954eeb98e2016471f8d33084a022c04680fd189d3a0e7418679197e05840aa8d331c7e3362774ccff04f2344c0c281e700960b8c0e786a70cb61a046388059012610640458e830cf232fc0b081551a6633644e9c4cb099e136c23a8d31075234aa4e2c63f138a272c2df89d28e6b0124010808d0e69001602e824b01220012773ce611ab5) (ReplayFast.packedGroup 6 0x33b411182db0492259c16b81031911046613c811882b7341c29a8d548233046433c800700fe079c13e86430c7e3a740ad83cb0a5e05ac6838e610d8a341421187db0a6216d42df89870be626ac71e8c6d07d2340c125802d07de0a5c4e4ced900d5261e3208bfb162208b408f86ad9d420a5a298c27d00fe1f6c003863f1cc234142948d0f0d5a14c23edc09f012234244d58c6c8a63001c13e863f1cc2341421186c500fe079c32187db052e1af432a8531135e2fcc04289ab0be51f6e31f8e611a0a09241258ced18da087c4d58c4b075a3422356c63f0bb216ec68489ab010a31b412589ce82d7001c13e867902320f2c297815b1d3a01fc0f386410c7e012c29586ad1cc23ba40b58d671aca091c124824b084a058467b8c77043e00ec62b809701161a0432d86a71d2e0b8c1a28ea51d791ab60038535030a012c03f81e70c8235543ed898704661ab435786550cb21af43528e9705c60d141a38295052617640488d57135631d24c3c0070a6a01fc0f386410b8216d42df89c91356021463a89b3131602444c349c980fe079c32186410be6355c5fd8b11013e261e08f865e8fb7001c29a852b1aba01fc0f386430c8209241258cf518ea087c4d585f31aae3a4420c85d90b8a16fc1168b108b8b061402586410c7e2fcc58589c9023e195404586bd0d020a6c32d83470d4e0d141718e968a5f18fc65d8cc70a6a398466243cb82b619e474e81190a4e01fc13e80070b0e0f2c65d852b0a6a333c662852f049232e410f8c451c820e746618473077a332a297c6790a56333c0c2804b03ce190431f82330d5a1abc32a86590d7a1a9474b82e3068a0d1c14a82930b76025c4e785c518890f2e003815b023201fc13e832f079619e474e85870fb634347748d050a5e14a42c384990c8618fc4c381950492099c4d747db883e149c308816109361f6c6828e41073a11cc22a47db8c7e1f6c1b183e10de6196433f808b0136025c66a80fd189514c633e86ad046608d40c1811f19da022c10f809718950f2e003815b0b0e19e474e811900fe0cbc298852b07960c741248499130d272633e86ad0116047c11b49878c8618fc5fb85bb17e617c42bb8bf517c6142c73e87119c5a1c3a376cd571dd235aa299cc751dd231f224ece4b188d0c7629585310a660614025858703ce190c320863f04661ab435786550cb21af43528e9705c60d141a382950b76273c5fb8e4904ce06bc24e831d032a308c332c50b079b181475b870e8797046400385350a5614c40ad81850096161c20f86791d3a01fc0f386430c7e058424d8bf70b762fcc2f885f30aee109c5fa8be3130e025c1e589af0466099c0d586af145a196418286a5039d0f2e30882490a161c4433286ed07960f341bc848308a9261e025808b0cfa1a0432a865b0d7a1a9c14d83091d2d056e33c8e9d0232001c03f81e704fa190431f8cfd197a012c29a8d191cc23ba44c38d1b1a42107c0b0849b011619f433f86810caa196432d86bd0d2e1bcc353815b1392073c1718345068e0a6c2dd85b517ed2726123863f0a6a34647308d1b083e0024006818102460f6c677813500ca31bc4e2c03b00e9056e025841f011619fc32c86f30cfa195435e865f052e00342da83e0823319e4003807f03ce09f431f81191cc23ba40ad827919fa348465e8d1b084a1fce02f898700963ba4690864102c21fcc0458ea30d020d1c32d83450d4e0b8c0e949878136025c66b80fd18991fce7748d210936058402f804b0cf2091c338808b012e02446268c6f0fd33b244534671848e017c025867f0d02196432d86970de61a9c0e88009001a048c1ed813507de019403d8c6e8b8b190c10f867082b704647748679000e01fc0f3827d02b605ac2c3872919761714686472980ba012c0c283f90b9308cc35287550d5d1716003827d03ce01fc08c815b02d6161c20f822b00ba190c31f860f0c0e058424d87db17d626bc2a2857504ce06ac5fa8bf3145a17141878ea28b8b18fc1488b3b060a0d04553416b80ba3ba431f8e610cf2331c6838d6502c20614212865f0136025c67080fd18ad056e02e8ee90c7e398433c81e7048e0924125816b0baa1764145828d02b6331c6838d6502c2012c1fc84250d1508be72b86a682b7079c31f841f0b0e17140ad804b045e1f6a0adc1e7083e161c2e2805d0c7e3bf40ad865b0d4e0fe46848cbb19da126c01d843f167601d425cc17b06b9056e31f86810e52022c2e481610972056c25e8cb917b232dc59d803b02f601d22e2c05d18fa33e46868d6b0076012c03c83f907de101c3528d510cb20d845e6416b9dd219e40f3816b083e161c2e287290cb61a9c3f48d0d00960fe23f4c1e70c8618fc3f985f10aea1fa44c38bea8fe718fc3f98bf3130f0fe4117c49b197505ae1258249048e0174774863f1cc231dc6838cf71aca012c1fc803b084a1a9435386590cb61a5c34087290b8a08b431f8e610cf2331c03a8ee9026a359421281610116048404d80a519c200e464841198cf2001c03f81e704fa190c30786070a9a04640b5822f048e09244d189870be217cc4d589c50b0e355467b803b043e01e462b8407074e352a4e2cf010d8a18fc5f585c50e52196c35383f91976126468349a38492091c02e86c503ce18fc2ec8f0705160a341168b59185e2fac4d185bd13562714045811f097a))) (q (q (ReplayFast.packedGroup 6 0x4bc04b83d507b21b440508c8b026a1d6c01186b7079619b433787530eaa194c33b800f00d2060412a44bd897a0a04003832f0c7e17ec2fe86290c56187c32383210db21b9c381849f00be107c4a8849d04f208b47548c4d1a423a2c33c80971c7e02846508d4b00fd12f61408007093a18fc25e828b0b6e2434142863f0942129449e84b9100912f624e8279065e18fc25e8771056e0c8436c86e70eca193c2598773129e24f421b84a312391dce11684951a3512f6140800704f2184c16e81411d3a331c20f849d04f2184c31f800704fa0b6c16e803f02823aa465d8cbd188a253c125809718ce195425e8079086e132a3acc75b0eb239f23b8c49d04f218fc32088d5045a09f467e8c4d197a025c7458141025e02846458135004602fc1e5866b8d121d54337449d84f20a14309860f0c0e190c31f86411cae0a04003827d1d42230c45a88b9117a1dcc3b8866b0b6e170c2a688c1117e39842f98ea5093a3aa40a0867905f622cc18282dd1161127608f86ad012e026c24e4ea9997a161c6634ea58c22015c019803708b53a8613e8e5703e207f41038ced1dba312a748c1f11a0d39760f88cba9c8b391462244bd823e12f46664e57850a0a040024e4b81fa08a26b6c421083a0462631c1ff19d905060578e8a827704ec0a08c63026e319a0a0c1410272321209dcc87196e04ec6344d5d99c2055c6554d4b99ae05540ab8cbd0cf2328267cc0e5014e028c6424c6b8466049e04581270d5d1f6e3ed8c6b18dd197e211841f083210047628c768cb718fc68d8e611a311956025808b0d02196c353867d0caa1af4320863f030a0fe474b865f0a4e0b8c347834512a60d1c2dd829a994f18fc1f4840107de00840344c2f80963a5c0e985351a3130ae04b8091187d1f6e127824b19dd14c631f8c571cc231521e5c04b03e63aaa18ec5871a0d05ae31f841f084604666838e611a0901fe024808b1d7603b2002c27d000e079c03f8119063a05ac0028d06852b117c23384cf1a19001631f8e611a0a108c64f80490fb61904309860705f63a0c1a2834704f20f2c67e800500ba31b404589ab0cfa342432a85d90d7a0a6a0b5c16b0232001c03f827d0c8218fc309860f0c0e0bec741834504f214c473083ed0a9a00641b38e8b052a32a465383a70746310c0848cae93a7027c04542958c7e39841a381e70c820ba414a8d19197a14d45528a69023a05dc41d42958096190474b86a30caa1af44e9809f0122100429a8acb14d216dc11682948a6309f408c8e8304f21904303861305f60d141a3804b02d60c74003807f03ce190c655853105d206140e786a30caa1af44d189d3012e024462b8c77043e099c61749d38c820a4c14d822d0b6e29ba4d1c6430c1e181c2f8854513a6359a352c75b0da1196629585351ab917161b3841082d7046413e86410c26181c0b582fb068905ae08c816b0b8a09e465045c582d60c7408c827d000e18fc30786070a6239842a685c504f233f22e2c63f1cc2184c30382fb04f2352c68c453184f2346a0b5c31d023201fc0f3827d00ba3a0c0b58cab1a0e01240c282e91d2e1a9432c86af0466091c124824b19ee33e463b416b84fa04647418607045601741a3831d000e01fc0f3863f0c1e39841f6854d00323a2c2e289a3193e05ac68283cb043e108c2988c4a9347181c307863f1cc2153430982fb0456079c32189a30be6109c4d58e3f1d5230ac6b684011ab610940024d6d8c7e352e29a8cb385d22b12615c22b1952319421180049347079c31f8cb3195214d461587291346092c6324cb38c0e184c17d82e9130d1716303861305f6190c2f8898719660ba42e244018c7e39841f48c750802355a659c63f1a0e343c73085d71a0a14a46154c7f8136025c6234bcd8c8618fc30786070be215145e6828b185614ac63f86c1199d2f3631f8b591da216ec5b247359dae0a5a2e2c6430c7e183c30385f10a8a32cc2eb852b18550c7639a8007083e046403f81e704fa1904309860705f63a0c1a2834704f22f3465085c5000a31943608c99063a091c1248c9d19f300ec752431d8b0e017c0f3831d0e511716003811904fa3a0c13c8bcd1942161c32086070c260bec1a2807f0c7e171476086c102f6021463284cb049632c44e784bd135d17160418007023209f47418279179a32842c38735083e017c03f81e70c8632647548e3f0be617146564bcd84fa046474182790c82181c30982fb068a1cd403f80070c8618fc5e6815d05d23b547328ea90b0e38fc2f98cc90bb22b322e2c5d90b892f3613e81191d0609e432086070c260bec1a2834702d21cd40258007083e0f4402f807f03ce18fc1748ee1179a33e46268587000a3a5c5538c3f0d4e1b0432d8c450d021274748808a99f33a0c13c86410c0e184c17d8345068e107c0f386430c7e087c1338c2f020633e42c3800512f231ae1248c6a99f33b946778e5b191530be0bb88a6979b190c30786070be215144c385871a46274e2eb852b158d261e31f8ad1159a16ec5624735800e107c02f811900fe079c13e86430c8218fc3098607193e09e467e858705f63a0c1a2834702d60f2c2988005189631b410f86c10be2343c65d85d709322fca298c049012e022c75187350cfa091c6368655007219b47558c88879705740b28cbb1a1a3bdc760416b99fa190c31f861304ce) (ReplayFast.packedGroup 6 0xaf415b887c92cf18fc498895312a239f425784b3097624f4492849109c51a2631f818f0d121cd61ac890c8e530adc1904689998219e40c786888d7f0be447546898c7e184c30382f911d60c244a8418f831e1a2432389cf0cf22d8465286bf19b6055c0248d270c8204cc0978019015e054c6118d271a2a017404d863f07da34f44b3827f1a021ca40c285270466174c35785d50e69259e6938d1500ba259c6a34c238cf232940ab80490c7e1dcc039827b07d2351c69e805f12cf107c76546bf96c2308c33c8ca50092349c31f8641026604bc3608019015e04d46398c8f00b2024401480670cee1d5433f86bf12ce09ec1f682971a8e34f42ec841f1a7e022c71f81651a85259e30986070c8618fc134899705f20b744bc830112cd308e6938641068e0d6c099812f0d8202bc09a8c73191e016404880291db52d8633c8c2316c2184c30382f89847184c30382f9123b0d1c31f86411239273e323863f0c8233044e78c23068e2476370891d1c91308e3238cc1139e1a245b0c357117f18fc32088be939f191c309860703b60bda4e1c5d9161526fe31f86411312273c19989968b93012c65e8e9d030a172474b48bf8dc22b8a344c18f0c8e0a7434446a383be0bda344c6a319821a24309860f0c0e190c31f89cf06660cdc4cb8979055e272c17b820f042e077c667851f138615444df46e18c7e1b84198833716c91b8631f8ad1066629f2368c6e10da11a8e33c86411172184c30382f90d1218fc45f82ab139e25e44cb83330d46329245fc6130c0e0be4344860f0c8618fc45f8a7d16c22d9419b8ca505d2340410782170a3e35145b1855f16a122fe309860705f21a2431f88bf06660cc456848bf8c26181c17c863f194a1a8c4bc88bf043a06bc6a28abd159e157c56648bf8c7e184c16d89e5061e2b3a351c6130c7e0ba418083091a02083c16d8a548d1318fc320829d1311063e3238689031e1a8c45f491d866a29aa45fccc10c7e190445f82a315c522fe72486130c0e18fc320833514d60bdc10782db13e20c3c58646a38c26181c31f86410cf20be453588bf15c60c245864689831e191c34482470ee619e472486130c0e18fc320835705f22b8c53583351a4e34541a7824b0d46336a344c18f0c8e18fc3208cc1197e0d5c1a48ae28d0f0a6c2ea85d2831f191c0c743dd833a095a15dc629096a193a0c7c18f19823a2c0c783dd198219e46528049048e1dcc68a86891a023a5c35587090d2a1a1c15d86d90dce1d9405080e501d20594314864e8d13091c3b98d150cf2184c303863f05f21a246938357049629f4639834f0d82336a344c6130c1e190c31f820f042e33cc16d851f13ca067455e43dd831e0f74611891d0d11308e323867905d23292461cd3d083e351a3b9c63f0c82230a344c6790c8e329402482470c7e19046808c2319e608440c3820f18a2091469387711a2a025c125805318e619bc3818755191e1a24051877306020c145b14c239d16184c0ca82db0c8e18fc0578c8f05ae28041848a54923b191c45ac2a306ad1a8e3608c7287bb1a8c0c7c63f065e22d40c7833706622d941ee8cbd04de0d5a1eec63f048e190433c83dd11870914459c0171d150f761738ca0831f22d419786130c0e18fc32083dd0666063c33c88b2831f091c31f8641031d0f7645a832f048e18fc32086870cf2063e65e818f064705fc12242bb86460cbc45a832505760ae415b818f0cf2184c303863f0c820be44f2824f85ba02bc099418f848e190c31f8641197a0914009801b0312063c137827b07da32e465d8cbf19a2331c127804b039e017c20f8c670d5601e438483ef0d0a1bdc1ee83611986101c66485f3013e17640458339187122d619788b51186247419c83331846184c303863f1cae086c107821d188a0bdc65d8ccf008e29f474b8acf06b21aac31d870919961a5407f810519f2326272bcc230c26181c31f835714fa0bdc0ef821316b2333c2ad8b629847091c309860f0c0e190c31f8cb90492093465f8c6705b6308c17b81df042e333c28f8e571486292c2a98a549caf091c31f819d05ae2d44642803906b1308e31f8a7d13ca0d6416b803919092476197863f15a2247465c8249197e184c30786070c8618fc17b82db042e295c28f819d1845247619786130c0e18fc17b820f197e0d5c1a48b64918722d431f833706622d94461832f06ae083c1728cba9187184c31f82db14ae0c1461d48b5865e18fc45a833706622d9445fc64111730d640bb812e916b19e41978687066619e430986070c7e1904459c2f9154e29f41ac812f02f6128455946878c26181c31f82f915a10c8e1908323057a0ae415b8686900b19e417c46a38c8e3302343c6a30c8e1a1a3c2c0f905f51a1e1238cc118a21e146398679194a229c0a28cdb02ae1c0c647804901ca1a3434987530e561a1c35487731d2e00bc680821119e51e16126824b19e6086c69346a38c8e33043c28cdb0d8231cc04686a28f0b0254351c771008e014c336866f0ea61d5435186891d2e34043b98c73049a092c679820f1a4d1dce3208703191e02fc09a812e8e07190438147718c8200840118c73191e1c0e05781470261194e0bb81528c8f0a0413980048bf70ae419b8320897b127413c832f0c7e1904140800704fa12f43c3878512a608b47548cfd189a346c1918e8b0282)) (q (ReplayFast.packedGroup 6 0x32946558f499e560f82779c6830e561c1c33f87550de6345432d8cd71a4234941ed864907de130c26884d5087634724e6c6491de523e66758d47139a0c6c1238129001208c209bcd1519ae04dc6908d250c92130c0b688f916813d1e658849b19553d166bb849b0fe93d0e65a841f19553d0632d841f1a491fd631f87f49e7f18fc69d8d431cc2126c69e4f3d8cb6126c6904f3b88ce039a79cc3ef07d104de66b813719153cde02380e69e6b080c754cea919a10f862c383e09e670e9c6614f3188be3cbe05380e69e5b161c24c8af49e570c6c005800d02520f6411b4f299cc23592793c63f0b7216f45b24f019e02357c20d8d689e4b19f40454f23869a0c6c4bf4f2181161ab433e87530d7a3b9468a824919e53c7e74e8cbd030a1a2a771c63f083a10847714d359a6a14f46954f1d86362bc278dc63f083a108469e8f199cc234ea773cee71ac93c5e68e839d087e17b42a24f158c82192418d849715f53c4e2c38af48d171a2c0e84ed98c7e107c2118ed89e231d5c39ec73d0c093c3e033867b8cf61aaa76dc6411db60cc419a8afa9e13190453a8b41066e2b6a012c04703da00940294f0586360cea77ec365072d3bee04a81f30f313bde6928e8919f53bce2c38d649de300840118c6d0e0632226b6c63f1ad93b961a6829a9dc30b9c69e4edf85ce34523ccc04710161c2435581cf0012000c3cc480b808e19cc34a8ede884b1094405422f845e074a76dc641155a0ccc5314ed999c2398466f4ed58e561b72769c41d01153b4669382eb19453b3648e8ae29d731a1411886b58e121ad275bceb719a13a260c48e889d6f0c6c6924eb184de33f2755cf0f011519ae33580be9d4b02940518cbb0cf2327a750cd130636349a744c63f0c8209641224e49807e061c0df4925814e039215ec05d0461080e25e870104060af472444c7924a022a15ec6790c26181c36084c705f1093e74580af02a5080e12782030e0219e425e82bd0c26181c17c8273040e33c2127c701057a079c30986411d1222cc12781be9d13190400881328407080c15e4e578c8609b4137826a9c931c0402786790282042a5e6c75d0da71d5c3694b61808e02540ab816f01ca3b4c34f4701979a32fc3808c85057a2d840818eb896c32f3465f8701190a12f415e863f196e392472b8c45020e03e472e835d193208241a78ccf16c22cb272bc2bd179a081c65f4e4981e232fc30986071cba09f417c4cf98066015a61cc6130c0e0bda5e6c273097a184c303827105ed19ee384867a96c3332c22f8465198a14fc1ce4701897a0af431f8701061a0c445b08bcd18720d745b14c39817a0af425e870106222d845e682d71972053431f88ab0276308e13089c4979b184c303810901fe311417c82070efd2d8605e861108ad273e0bb814c8e0302f430982dd0c221c0422b48b982fa13a2380c63f057a29541898a0114ae187c51684bd0c26181c2418701199a273c26480f111720be24e7c63f14ae28b438084830c3e136c1ac88b9865e15bc7178e7c8e0312cc25d8a390922287a35fc61305b919863848660897b22e435f84bd066e1c0415e86130c7e0b741818a56917312f448e88bf0c7e19045688aa7117205dc0be812f156612cc2658ccc917322e425e4967802200c40a981308e0312f43208701015e04c40a188b8927b3b340b949258e561a0a45cc91d117e0cbc1ac4701897a247445f832f06ae12f4197891d117e1c0462282bd03ee09c465d470182060d6235fc4bd123a22fc19786bf1172326438088f981ee0d6245cc1410e03190431f86130e020b744f847018c7e1904535830305791afe31f864114d60b9c25ec4bd0c7e1afc15e86130e02279416e814104fa39743bfc273197d1c0631f86bf057a0c4456744bd8c7e1afc25e8a7d0c8222e466046bf8e020af430986410efe330412786be8eff079c75e827304fa1dfc72e8cbe8eff09cc30981411d161b0416e8017002202140df47018c260b6c35fc2bd0c7e0c2c1818a548d13128451c45c98eae1c0225ec2bd0c7e0c4c1838ace857b184c31f8641031e1afc48682bd026602bc25e88eb06020b7446a44bd8d12038c3098607124a0be215ec63f031e254c32088f90d7e243419982bd1262190c6608273068a32fc171827904fa0a0465e8cbb000e1724123828b0492092c5e6894f1972319c2f9847f135612f235fc689031e18fc35f877f198224f447582e904fa32ea49ec6bf0efe3304492c6070c261a240718eb08eff0af431f818f12621904097817b094224f235fc68901c618fc320818f11f2254c3098607065e0cdc35f474b8e9a1d2a344c63f031e1a2446a861305ba02f43bf82bc90fb1a14045477f81ee1dfa39accc10cf23292344c2d3057a18fc320818f11f2254c3448c990d8204cc0978017002202bc64182d7193a06fc0bb890d0666131c6524689857a184407f80f708ad0af631f8641031e23e44a982bd065e0ccc39a42bd8c7e19040c788f90c260af465b814112ce0b743ae88d50eae0adc3698320857b1a2431f818f057a190447c861312ce3af43ae87570da621f405e82dd0e52235243ec63f031e24c44a9877f0cf203c449284bb099e33323bfcc990282320a3b1c6ff0e1a1d8a15ec6890c820af41a3834501c63a2215ec157031e259c3ae87570da618fc320818f11f2254c3bf85fb0642) (q (ReplayFast.packedGroup 6 0xa047b8cd3f09b235027a6cd3f1c7e336a685c2711a153cc624884e89a17046c24b805b008e09d46a38423075a340c37487450d02022c0aa8d0b04e6336a685ce3f04e634fa681c4cb1a160d7c1b18e511a05342e21184cf08be132c0238393076214d4685494f8baa18fc3208b0f0b7608d248ec94b129e16fc4ab42358c823c1c582411b892e184c303863f0c820cbc08d8095012e023404c8d4f1a9a0c6c11a82710802247471f8ce119be3354774827505fe326c67582eb0b0e29aa48ec32f095e184c303863f0c8235843768f931a120bfc175827514d6161c6b74235892e046c04a808d01323cc404b8d4f1a9a0c6c31f84cb04e208d44d583e919c6100c26d891c9e6331e471f8c68846b0e3c30786070c7e190413a854d046a38fc6708ceb19aa161c7b942359ac235bc2c382349a9f336471f8d2e9a9b272471f826f19ad27261378d1c901309bc6924235871e183c303863f0c823dd4684411b892e190c31f8641139208ac18d823507a2398408d8d4d101209c46958851080209fc7ce806104961fd42e182691315214620c827f0fe9202631f849707da0d9c7308d49099608ac08b86430c82214413a8d2b077210046ab8061049638fc1348cdf029e04e440448518c7e0fa473083d1022e183c30386410fea153420c84011aae018471f84371e9a053c4268f7110a1353608d8497046a10541e9c63f07da0d9c1e984ca994f136448ec3b1074e353a08dc497046a132c31f83ed06ce0fa41f78e611392057c02d8047011619f434087530e8a19d4348891d1a92009c08d8f9704e234ac1dc8401049601aa08dc2350c7e125c1f683671cc2132c1af84cf08be272402d815f008e022c33e8753123a3524013867f0eaa195c33a81851ef2003c654811b08e2329c576c3c31ab124761d683d387620e9c6a784d91a9908d64e4831b02be125c02d80471e62133c265845f09a23dec11a8d551dd232ac05380e70d1a1a4c3a9872b0d3a1acc1e9827f1ad210646b08e3f19c205d41a682711a590f4e655832f0c26181c3208d0705fe0614175823714de1e642e181f31ad209d46964235892e27247988f7b0996134418d815f00b618fc320841f08260f4c1eb8aed123a09fc7cc8d6f0d1a1a4c71f84370ea61cac6758b0b0d3a1acc1388175046a0a2c69b491d8c7e1904265832f0c26181c48e82751e023e346888ee905d60bfc535491d865e184c303863f0c823e7477482ff123a2b8c7cfc17d06b53e76197863f0c82355c6958e3f19be0d6c7cdc34d15c53dee265841b1a053cc60af849700b6011c04586810e8a1a447bd84991aaa3ba47988caa9f33133c22f80471e5e3e327c9c6ed19593e3e02385270d1607cc0fd8d349f1b357c7748cb49ef3057c02d8f789ef7125c24c8d638996340e1d883ad1ac613646b04b61876235d24e4c15f092e016c31f864116c20f4473083e907da0fbc00d83671a063bec13b827b048a09bc1238f7b0fea34146958d49083207cc013840113923e4a7bdc63f1cc2108c7b74efb8c7e0fb41b383d10cb60e9c68b4d03899e117c31f83ed06ce0d7c73080471df609dc13d826f01161a043a286e91ede340c7ca8d049a07011c1c983a70a6a340a77dc3d11ef6196a5b0c15f092e3df45b08f8d08463c0420c841f1e823ba46b082771e8638fc0b582eb19c23bec1378d2c9f1b057c24b805b008e022c34087450d223e3413b8f8f1a323ba47988ca09f1f09dc7bdc4cb07620eb47bd4f8d96c2016c0af804701161a043a28691092e3e441378f8d1f2e12646aa8ee91f1e32aa7cbc0471a0a3ba464f8f319e62133a075c0471da203ac6514f958cfa1d4c35e866d0c7e190469581f31f26091c1228189004a33d27c9c293052e0d342ec8cdf1c7e355a7c6c05b02be011c04586810e8a1a9c33e87530cda0e3c7c68d0702b634b40f981d10006014a7c6c05b1f1a132c1d883ad1a17342c26c8d089f1b0d8c023808b0d021d143748f8c9f23016c0af804701161a043a286e91a3633f47c88d191dd23e3c6504f91808e0d8c7c6c5350cc7198c1c94b61892e3df419786130c0e18fc3208d251ad209dc6888f8d1e02104c1eb8ee91ade0bfc65a8e3f123a029c1758ceb14d604745b04f8d9a4a09dc688815f00b63e346af8ee9196a3e3e26780a705d6117c03f4f8d87620eb46ba8d6f1f1713642654ef78cfa1d4c3368d2504ee34440128ef69efb09fc0af82751efa3e14774827b19fa344c6508f8983e63e1e17587989f0b3dfc7c1c41b1ead3df67be8f7f1f03133c22f815f00b63ba413d8cfd1ef232827bfc27b1a313df626583b1075a09ec7bdcd1d09b2347a7bcc0a705d601fa6a8c63f1aa13dde6868d770c1e181c31f86411ab63dd62a68f738a6a2c0a7b6c3370b76074a79cc24b1e723db27b8c63f0b6e16ec783811d1141351e0038d469edf357c1d38d529edb00840354f63812e3d8a584cd690c1e181c3208b089ed707cc32a4b098a9a056c5844f6985ca341a24bc63f092e3da46a8ce6107da356c1b383a71aa13da624b84991ac93d9e04b808d18e13d960f9868a9ec709cc6964f6198ee09a47afc24b1e453d762ea829a9eb7092424e4f5984f634727abc27b1a353d5622f80e69ea735dc2338cb49ea334846378d1d093626ac68d4f4f996a351c053831b02513d366af8cdf1e02106409c84009e97) (ReplayFast.packedGroup 6 0x11c321863f0c82022c33f87550d2e04642fb854f0e7a0c6c57a8afb0252002405580a91e862bcc27886270a6e3c4438d4f438a7a3e3c682473d827e109c32181190bee0eb413d8d190a7a0ee41cc83651a2d046602d8047075a022c33f87550de61a5c09f811b0c7e19042e9873d063604a457b800b001210b47c783db02311cf61d6863f0ba609ec7bf853d078a348a2c4c5b3027e046c02d80470c8618fc3208d271a56057c730827b1a5a09fc6898ea119fe061457a8afb1f1e022c2c485d315e619fc2fb86270eaa153c29b86970e3604a43ab80ab01521cf26b8cd7117d53cbe2ec8f129e530e3c303860f0a9a349c67f8d371a66192429a8bf09e3b34f42c38bf29e3318fc3208ea11a6e2bd457d85b715ed3c5e699846719453c4e31f8bfb17e616fc5f64ef78bb2081c4994ebd9a4e356469b4eb1994634c407d8c8c827f09c409f4d598c820c6c3248afa9aa3117c0238d1908ea3cbc6504d0b8c7e19046ad8d211aee398418d8f131ac933d608d805b1aee34846a88d6518eb0d8c1f04aef8c822bec57884b515dd0d7e0af81611a8504fe139813e845f08bc045413f823618fc09f835f04ea230c4e68f1886bf0d7c09f811b00b6011c63a8d431e9a055413a84cf139a117c0458d3b0d023ba43a28ca50d223e9263ac13f0236016c023863f02c209d46a3808b0cfe1d5434b86f3139a34ec7308d3d04de34542c383e107be002c2558122939b351c680860f0c0e18fc320838f0a6a15345f58af317e216dc1378bed1a2a0a8411689ac827f0d7c08d86130c0e18fc0af813f139a132c13a84d118ea329c7308ee905fe3d0c76d8cf502d60bac55685c3154d33d66b78f991c7e1a3467587531f4d329e2658f011aae38f426c8d49077a356263ac4cb071e108c7808d6f16c338f465349cd8c7e09d42128d770846107c7948f1c827f057c1af805b008e04fc13a808b0d021d143748691139a340c7cb813f06be057c02d8047023609d404586810e8a1ba434889cd1a0619f43a9869d0cda132c26884cf08be12bc30986071ef23e4c71f8b611dd20bfc64d8edb02e92d8666f8171004a04d409c8cf5184631d24e6c4cb1ade3e6426c8b60827f046c32082751a16057c02d804706be09d404586830e561c1c08d863f0c8204fc1c78e611d623af418d8af5139a2bea75ec8f702be09d408d860f0c0e192426284c308be13441378f169d63057c02d8047011619fc3aa86f30d5e1a5c08d8ef70fea0c6c0c28f2b07b6049411883ef00ca04d4123807b190104fe08d860f0c0e19042a68f1d027e14d45798bf1063623e632488f6827f19fc3aa86af0d2e057c08d805b1dee0c6c0c28125025208c447c80a5048e325c09f803919012bb632484c507222fc232acf2b024a12ac1ed435f95da19541af805b008e133c22f83ad1ee9195632a8aed882a106420982750fe919560af835f0236016c023863f099e117c13a808b0cfe1a043aa87450d2e1abc3798691075a19547cc8f971cc23ba47bc8f4b04de3e4232ac4cf08be0eb46828f79195211c4576435f8236016c023863f075a3a0c32a8d431a7605847308d3d04ea351c045867f0d021d543a286f30d223af41af800b07860e5c6a0845f08e6039c6524e838c7e105c2098ee68cab0eb408d864104ea3c7432a8d0b9a1a34443248afb06363ac232ac63f1cc2016c0af8047011619fc3aa86f3023619041e18f8d1a160c6c57d8e8302be016c08d867f0eaa1a5c32a8f4f01fe35d2685c6830e561c1c33f87550de6057c08d805b1a163bda7c6c05b02be011c04586810e8a1a9c1af800d0732149c17281d49d070f847414f1d8c82356c6af864915f60c6c1378d189d7b0f8424b4e838c923592685c8f70c92130c21583db04de196a47bc26f1a41131632484c48cab109c272811b0c8235dc6758ef709aa3c7224bc26f1a2908de0af811b00b6002c1b1812906363d5a08dc497023608dc04a809701323d341398d4e846f08dc13e823711ee046c31f8d3b1cc209fc4618f8c846f342c47b84970996133c25782371f423e8c32a8e3f09b23af47748e829f4f1a740ba4fa5814e3cda75ec6070c2211f40788ebc8cab16cc002805b0c7e34246978d571f2607cc730815d1ac2107c32a82791a393e8e1398fa1846e16cc47b811b0c7e34ec7c68e61118508de08d8d470502125c08d84cf0996342c47b84d108be016c31f8d011a763d347308ee904f6055469e8ca51a2a3e341eb80a7030a3cdc34686930ea61cac34e86b302e2047411b4d0b8236342c13f8d47083209f47c64f9d892211f2685c42711ee125c267845f0236190c3208d0b1a8e10647c682730be6001448e8ee908de09e47ce85d91f42057408f8c9f03e623ea7d0c41900b6011c04586810e8a1a447cb83c303e6195468f4f9d80b6045c67f8e871946029c174807e923b109c32185f30c1e181c31f8d051a5615340f985d912393e3647b8497099e117c08d805b008e3dd669d8ee9194a029c0ae8f7181163aec0734d0b850223dc24b84cf023634ec23783c31a8123de24b84cb02360eb447b827d07623dc247bc3ad1a160e3c08d849700b6011c30786070c823dd46a3854d0846340c37487450d02022c0aa811f1a9e3d340028f8d1c7e335429a81f311ed3e36303838f0c1e15343218d090be614d411a4f75875a125c265811b0762))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb4341872b0e0e1a043a28691023611cc6888d051f2e342420a8d0c88e708dc05484c300b6011c0b0808b0cfa1d4c35e80eb027e046c31f864103e61c6c32a852708e6171c39e8bf70b6a1ab412383990036091239ec63f0c8216fc2dd8af506660a6a2e3c1f30cfa1d4c35e86130c0e18fc7ca8d5b0c922fdc2da85c688e7357c7208d53077a0e742398d748e37058409f82828cab022c33e87530d7a18fc320822f0d160b8c0bf8edb048a091c14942378152130c02d804702c2022c34087450d4e19fc3aa86af0d2e03ac1c782370caa0c6c6808d4703e614d41fc46558c0e183c2a6811b00b618fc3208af515f604a40928af30012029409a85bf0462325c7b78247049601042c4c075190108de30381610c1e0e3c2a680a9098603ac08d805b008e18fc32082371a0234546a381f30a6a2fac3458bf102fe16dc191c245048e1ab211bc11b01520584303860f071e1534261805b008e022c341872b0e0e1a043a286e9046e34446818aed1a1908de08d80a902c2181c307838f0a9a130c02d804701161a043a286a70cfa1d4c35e80eb0c7e19040f98589046e1754356829b048e3b6c12282e302fe073a11bc6070c1e0e3c2a6811b0c7e08dc29a8d711e2508de08d813f015208dc1c7805b008e022c33f87550de63dbc71e8d6906c60c8a2c4c38f0c823494617853515e60cdc5f842378c0e183c1c7854d0c8618fc68485f31ade14d46b88bec82c302a4261813f00b618fc11b81610caa162469d8d01030a3e3c2e98e410bce34e41df8d448b13016c023808b0cfe1d54357869701d604fc08d864106362bec0948125001204d41188247049609242c48687808e022c34087450d4e19f43a986bd0c7e07cc74b8f8f066a1a1a32ac0a90986016c023813f02c2022c34087450d4e19f43a986bd046e03ac08d863f1a1234fc0f981851d2e3e3c17185d31db63d720b0c161098b09ec68a416182c202a4261823701d6046c02d80470c26181c045867d0ea61af413d865b19fa07cc26285d50b8f0a6c17b8eda898b016c023808b0cfe1d54379813f023618fc2e98f8f087a003440c44c382be05547a6835e846f08dc26180eb0236016c023808b0cfe1d5434b86af098a340418d8129024a002409a8231048e092c124858998da271467644c58d021d14353867d0ea61af4023863f03e63a5c1fc82e30a4e14b42e985d50bce0a6c76d8d44898704fc054811b0c26181c3208d3f06360bdc1ab8edb15b508de08d805b008e058413d8d1502be022c33f83b3074e1d546918d170d2e1bcc2f38e3d046e3d5c191c3db07de10f20b0c0a91eb103ae054813f023618fc69780eb02c234dc13e800519fe0c8c05582791a26161c0fb8930864709f467f8d370c1e181c321863f0c820e3c29a854d17d62bcc77a822b0b0e08b469689ad135609a20b0c28101d702a409f8d2f0236016c0238d2702be058469b808b0cfe1a0434186850eaa1d1439587090d2e1abc37986910e0e1cb41918d2b015603ac13b8f491a2503ae6938d3702be046c67f80eb1a661056262864908be130c268843f0baa171c293839c864704fc693815f00b6011c0b0808b0d021d14374867f0eaa1bcc0548d2f02360c8c13b8d131d7a0ec467a8f8b1a610c8e69b8d031e51058609f8d2702be046c02d8047011619fc3aa86970d5e1bcc0b080ab04f6344c750865482c304fc693815f0236016c13d8ea102520ec405280a71d6102a608d86130c0e18fc32080a9082a10642098e830fea214414083231cc23ba469e8d0702c23df2191c415082618fc6aa83ed06ce0ee46a4416185fe32ac08cc31b05d6298a055c63f1dd902a6213813f0236190c05485f30156001c0028ef7075a04fc05480ab04fa001c002891d084e190c2f9805b022e011c08c808b02c23bac74341198cfe1d543798ef50c7e3984696811b00b6161c1ef842d17e502ae213813f0c8602a42f983ad0236016c0238641023202ac13b8eb702be022c34087450d220c8c2ec871b15ee342c18d8d51099d0c8e05480ab04ee016c023811b075a109c09f86430be6046475b815f011619fc3aa86f30d5e1a5c08b86410e7902ae08c8427027e190c05485f3075a046c2c4832302be0574055835e864702a408c8427027e190c2f983ad0236016c023863f0c823c646a38d011d6e176479781f30a4e1ab4345824706453c66054805b008e022c34087450d2219f43a986bd0232109c09f86430be60eb408d86411e32176438d8bfb15ee0ccc14d81f31f2e343278cc0a902360eb4213813f0c8617cc08c85891a220f0c1dc8d751aa60d941cb847388be11cc7bc8cb49d6f18fc6a38d3b1a2a17647308f1c8e7b1fd46928eb71e562bdc21683da8e3717643248bfa8b13183c3038d5f0a9a3cba08cc427027e190c05485f3075a046c02d80470c7e349c6958d371e32057c13b808b19fe1a043a2869101d634cc32481190b1103ae267847508be03aa2c4c15f00b6011c04586850e121cb4341872b0e0e046c32484c30862171a08ccbf70b6a2fea054c28104fe0eb4054815f02ba0d7c69d80ab9dd23292054c3ad084e162409f811b00b6011c31f80a91a763404730827b03e634f468a808b030a19fc7c787550ba61a5c37985d50d5a091c125824918e633cc01d807900ea0fbc09a83df045a0492054c427075a16cc09f811b00b6) (ReplayFast.packedGroup 6 0x341c65581850c920bac53780e5045a1a4c4be872b05421aa456a85b503a919c63208133014219e40008203008e017c20f858719fa328417580e50d261cac341808b012a023466b86c118dd046e000800d0c8204cc0508679008e34946bb841500ba1094349872b0d06046c0454421800218fc3388421099e117c265838f04ea181c30886e50cf23e72372c38f1e0200040238cd11976331c2e3853506c63a241c98cb90dd606040f687090d560742210c0010c7e1084338c3ed00320d9c7458f328843181c13a860f071e153400082030c26184478086550cf20bfc240826f01320174331858702b6359465586490841198e3208133014219e4000800d196a3d4c68882eb00fe046e04a808d0235195613785c780023cd2210c46717910266303860f071e153469080a9013110560238cb5027e344218ec163196a32ac11bc587194104fe17580e4823733ac3608c808153349429a8cfc8133349467e8ca10c920bac565405180020254046809919c631e43608cc8801b058c0b38cb10cf23332000c63f0236000404b8099001a02a47b38d2f13563d8c1408007000a09e4689858700a224c2054c273001b000404c8097012a046c054831d001a353c75e8d32801b09c418e811b0002025c0468099015204fc04a860f0c0e18fc11b8c731a8e26ac69e858717ee0034498829d054a0a8c4d78bf3167616ec1a88beb0dca1514373854f0e7238a21e9cd011a8e183c303863f0a9a34ec29a8bea846f190408d831d0636184c303800d046e23ca18ec11b0002025c04c80a9012a0c746a78d1304ee3ca469583d31c8234a41ce83bd091e34c21e9c001012e0c7469380a91a6e026404a8d4f1a66192408d813f1ece344c13b800d126e336430786070a8a15d421f843d09be101c69883bd1a510c7624b82710002025404c8d4d0152202408d86130c0e23dc324800d126e08de15182f708e505863078607071e14d42a688f917e104fe30786070c7e19046978d3f1ade272418d8af515f6161c2df8d6115e63984138854c815309d400080970236349c210827f187100360288001823604fc000800d0152001c13e800501d6108c0b582791e8207cc11b40a985020032044cd2d083a34ca006c001027e046c31f8641001a022421280eb02c202a418d8af515f6170c6bb8e3f06b633ac1a68ada815300040448425015218fc4618d471a8639842118ca6811309fc20a800d0002022402383d30b8e3c6c6808d431a7607cc267847508be32940538f370d1a1a4c3a9872b0cda1aa402983f9004e149c18e45c7823604fc260cc3908430d5c23943d3898210540068001083610841e98d431a7a2d8426543d38002108420d80a9027e046c18d85c707a63dea2e3c22b0c8619046b289ab04d231f412589848983003400080a90236184c303863f0c8234fc13f831b1a1213046ab8e611ac210747c986ed05d60bfc53144c1800202a420d84211ac20f4c6b5441584fe04fc69380a91a5e000408d86130c0e105469580ab083a34cc71f8ee906b60bfc239cedb1e11105600080a9027e106c2108d2d07a634ca006c001015204fc08d86130c0e18fc006842501d605841ef8423083e3d0413b83e11c7e329c1ad8ed91cc23ba417f8d3d08030d3478443e18c7e3b9a1efc6130c0e351c6928d7704ee38fc1ad8ceb069a0bdc784416180021094054863f1ade35ac211841f194e39846b040eb9dde34da006c00104f63454006865b07a210747be8d20801b3bec7c14001827e046c0758001001a001c13e800502c2081c11bc047009e183c303863f0c8223cc49b89310b7e08b42c385b7125e2044730854c82c304fc000800d04fa001400380eb0236016c08b80470c1e181c31f827919fa07cc49b89310b7e16dc497854d071e196c3f98e65011619c4356400d8502000607580a90236016c023863f0986000413b808b0cfe1d5434b86af0de6058411b84730802351c69d8e611a7a161c1f083df001600341f78123046604d4123824b00f631ca200c4c300b618fc320831b15ea04a40928009014a029c09a8231048e092c1248401082a3d2c6ac85871a163ba46aa4473846e058405484c300b6011c075808b0cfe1d54379867d0ea619d408d863f08e634fc6a38c751a7a26ac79c8c7288e708dc0b080a90986016c02380eb000209dc04586810e8a1ba433f87550de61abc34b811b0c7e190418d8af515f604a4092800b0012029409a8231048e092c12484151ab216fc3318cf4882b325c6408cfb007e01d211bc1610152130c02d804701d604fc0008277011619f43a986bd0236349468a863f06ae0d241038b3b168216dc14d416184fe000605484c301d6046c02d80470c7e0584045867d0cfe1a043a987550e8a19b434b86af0de61a9c11b8415000234ec6808d471cc207cc69e83f907c2149c1b0831d9c8234e2000c11b0152130c02d863f0c820c6c57a8129001208c4125840100020c7468840018152130c02d811b063604a4000804703e6014a20ac2370152130c02d804701161a0c39587070cfe1d5437980eb023618fc20a8d3f1a76340468a8e6103e634f42398e411a720d841ed83bd07de0e746a0843b08be11bc26884c11a8511ce045867f0eaa1bcc31f86410a4e1a2c0bf800d048a0f6c12383ef0d5a175421e4415846e02a4261805b008e058404586850e12)) (q (ReplayFast.packedGroup 6 0x3404028c2771a2a161c13f8d46804f017c00080030e6a33043208133015e323c760813501d202543b88d27079619bc3aa8677004e05940ab8d4319b63d343608c7307ea01a2013c0e90006349c00087351982190409980af191e02541e5866d0ea61a3433e805f0142011c04580e7083a117c2678d428007000c012c63f1cc20004728801906ce3a2c66183a71989000e000820300a2000c13b85c70cf20c74028800304ee171c3208133015e028400c80e9012a19e403f8047009e00946aa8cab1a360174013808b10a210946b080991ac9009e02386810e8a1a44013402580a2000c13b85c70c8204cc05780a1003203a404a86790002080c044807f008e013c02f802501163c0420e841f082635dc6b78099899e38fc237810c804b000410182770236011c34087450d2200942c38d19004f039c22f8396804b1a043a286910cfa1d4c3368047192e357c011805301ce082c22f8d790a7e0e6a001c07f00a203a400080250cf23b04001816302b200340e48c9a800703a4028807f004a025433c80030e3602aa001c05101d201fc01286790c26181c17f80010406009c115800301d6107420f83d708260f7c6b740038ee6091c02f8641026602847608135012a19e4023808b0cfa1a043a987450cea19b434884150132000c778806718da014c12f8c628007017c023808b0d021d14353867d0ea61af433a82470002080c0f982971d4616d476d868b03a60f54001818105d601ac64e825f18c902660238ca3027e33fa013c6410266028400c86790ce21bb2012c00119a2171c65f8cc7198a32ec02f841f004a058c0068ee9193100960f980970002080c023863f0c82022c33e86810ea61d1433686a7004a3264175822f039e16d40bf8322804b07cc04b8001004a02b41e58c84804b0004023802500a632e400f8027031200741b28cc280ff01440748001040601fc13b85c70cf2025418e85c7071e3c0404c8d630c8204cc05086790002080c023805f0236022c34087450d223d5426740998b8e190409980a10cf20e3c78080010406011c04c805f01161a043a28691023608dc2c38f5301cd08de0238f3b1a41046e11b8cb48133011c68d8cab1aca01742338f70811334b468985871a6d01fe1c7805101d2022433c86f301d2014404486070cf20e3c30886e500a203a40448679012a190409980a1071e3c04023849501161a043a28691052a014407480890cf2125432081330142184c30382ff012a0e3c780809900fe1dcc123811a892b1844303838f0902183c2a6805f1ad232ac6b2815b08ce1f4a08dc1f3071e181c307854d008e198c75186ad0a6a3c1c198822e80ff34b47688ca31e2e017c03f4099811219e404a838f1e02011c32b8099023634b402e818502b63d92044c38f0c0e183c2a68f010002190c6688cbf198e32ec29a808902b2003465b8e3f0be6332411a85d9067230ca044c53500be000465f81f3012e011c172822e80a309fc32a80e90002125433c805102c6059c0ac800d0de6326c267846f1c7e32bc1e18f9280a303a432a84950cf202543208133015e09ec05080470112133c22f867319fa327c683805d01ce1a3434987530e5619b43418051011519ce0748655092a19e404a864102660064339868703e60e6439c4687873234aa339c089099e117c0748655092a19e404a8641026602bc13d80a1008e149c34381f30e5a0fe402e81850d563e3c38486730d2a014465582eb01d90146309860705fe03a4000820308260f5c02884731c7e0d6a343c0e91da2328c69a81fb0f3102260748655092a0254320813304f60064023808919fe33f46828ef11a1a01741cc8d6d0a7a022c687867d04163aba044c0e90caa125433c80950c8204cc13d80a1003202240f9872d0e720e643438f8719551ce67c38ca88d0f061402e80470a4e3e3c1fc841d0d5632c438482eb101502260748d2d1a563b44651808900be01fc343845f073d1cb67c38ca08d0f344c04481851f1d12560008cbf198e331465d809703e6125426784751932058c7c34495800209ec65e81850406017c65f81f3012e011c31f8641001a33347718f8f0d0e174c2ea86ad045a125457d465584fe0e3c32a86790de603a404a827b0cae34b438dcd071f1232aa379c0010c0e18440b18159001a326c26784cb09b611f204ac095012e25dc7b3465786c6106c02f86410266028433c8047011619f433f86810ea61d543a2866d0cae1a4435386eb0de60a5664f829501cd1bce3208133015e028433c8047030a003c0118c8d190607cc1758e968dd7190409980af1a26322c1e58cfc8dcb133c7ce84ca8cab0004663827f01d2000465f865509960ec466584d9084119560008cbb03e609ec65e81850836017c04b80470c7e00341d9868b199e149c2e985e708430eb4664405180a2342464983cb1a5d03a600082030c7e190413a80e91982351c09980190842161c24bc3ed1a79108624b80e984e2000431f8641084203a473083ed198a006409940e9884209d40008203008e184c30386410caa19e409982ff0032028413786e5099e117c37686f30b0e341c6aa8cab030a0bac37580e88de719e468d8ca102c619c2376c047196a34946888d5f02c60bac0c284150dd71a4c39586a903aa149c1cc46e584de190409980a10cf200041018047001a046c338865b07c2) (q (ReplayFast.packedGroup 6 0x4662098f8107523462041c04b02be020c074831b030a03ac6b5841300b634cc04f808b0cfe1d5434b86af0462029612388a7007204d464a80a5024103a60758d208107190c3208269081a020c18d80ed01d234bc6b5824b09362612076cc7d01d7126c26040e98c820fd44c08aeb0496126c69940838c26181c3208c6f1a42347424d83f515d62e0c19b82f7150d01ae004804f06b601ac04180ab89963cc426740838096057c02d808306360614055867f0eaa1a5c3578231048e229c3f48135024a04840538f46815702a46978ce31ad6026c76940a98826022c04f809d19b1020e2728d1319ae348468e834d0936135459a406b80120d6c30986070c8610340a780830996133c274847105fe01aa041c64304d2190427280a90636020c24d884715d62bc456d898500ca05b463440a989ca344c6378cd71a4234741fa834d09aa2c5a027c15f00b600046258c59189a313c025809f08260c6c0c2808b0cfe1a0c3aa872b0d2e1abc36e8231048e092c1248c3f189200ec0278039188201d405281350241013e18d815f0002311c027834d0996133c78284e905d611c462140998c8617bc6b78c811af20fd45c840958b0e3b32035c6430c8210340a780950636009404c82eb1a1233540358c6c8133190464d8cad00d6319204acd1d19ae33f46378ca107ea04e417588308107190463e8ce71ad601ae09c83f51089013e27280010c82391462e8c59188e135457840258c7e19045358a6307aa2982004c26f0011002e755806a8013183c303863f0c82002413a809702be05741af8d3d1a0234546a38ca51dd2161c2a68d3b07a614d408f8b0280133a74309860700120bfc13a8097004a002c0278d3d1a02351c652858705d2029c025800118a20e3c31f864114d62a9c08e8f3f107a133c781845f01da1a4c39586a91d2e079c02b404f8c26181c17f863f0c820c6c0278d07195635a40258185014e0bac5378a6b0c9216fc6b281d5099e1aac22f87090d2a03b2027c6130c0e0bfc027802785ca009a031c49b1e8e0bac686404f863618fc32087a914c629ac1eb849b0236161c1ec80a71a2235dc0c284cf08be3de407686930d221cac3a2865d0d661a6400782310242007c0318247026a1622005c02504ea184c303800905fe183c31f854d001634f46808d3b1a8e329429a85871965002e30382750c1e153401280970c26002417f86410636002c6838cab1ad2056c1758a688017009413a80970012002c30386110dc9009e1738c9e8047088402b400b8636184c30382ff0c22120400580270046126c0278d76804b09d404b86130c0e002417f8001189a345468d8cfd1942349402580a705d6107c012838f0106133c22f8f7901da1a4c39586a9012a38fc66b808f18de00c402b8e4703ce33bc0c081ce812b133c23784cb0002313430786070c863474274809318de00c404a840b1c82015c1108544812b00c40bc80768107348479e86491559009630786071a32153405484991549008e239817d0c82298c5778d0d05d632c2005c6130c0e0bfc00086411896310c6288e45023100260048275012e008c07e800904ea025c0128ee9071e008c31f80831a7a336c79f8d470b0e3b240058889027231ca041cee9071e025c04180951e2a0f8204ac31b0c7e1904796408386363ba41c7864119d63d14764800b108e04e46404025804603f4303860f0a9a008c31f8641004a34f46808d3b1a8e273429a858701290096303860f0a9a190418d80251a0e35546b48b090a6a192411a8d65054e133c570833501e229a2012c31b0c0e183c2a6863f0c82009c26584cf08e213a401280830b0e2c0c32c8d050a52343a041cd5f1aea0ebc6bc4027863618fc32080270b0e2c3c3248f76804f181c307854d1abe35dc24d8027004a13940418d6e812f3aa438040959606047476488a08107190418d8d5915e21354675404f8b0e3dda013c641063635645798d110a5a35e2012c2210bda3a7c2be40238002183c303863f0c82312c6288c5718c20c6c2c38af51c8a3ba42a68f7318a900260008c4d01fa346c13a8d25083e33f40258001189a32f474e8cd70012022c0478c6f001700c47648057053a229a004cd25083e33f402586810e8a1ba40048ee9099e346422f836301520e4a004c6830e561c1c33f87550d2e349420f8cfd1a2a348424d8137024605840058ef2800708c400481850252341c24d8d0c8003000c13e863f0c82008c75a80030002009413c8cbc804b009c0008cbf197607cc31f80231cc233141e880030406183c30380e9000e00142a6852f0d1e22ec04289ab0841008e00182790c8202640998011002e19e401380030002080c0748007000a022402786c1010a12743ed81bf05a6008c2c3824b18ed008e320813301423b0409a8141004e00940418c8b0dd6008c335404f804a00041018d4b0b0e3572012c025000609f4001804f012e09cc04a4097812e000c000877e809f000c13c80ab004e000c0008203008e013c32080e9000e00140448423083e05ac2e085b90b86196c0f988ff045a2042074c281000502ae00182790156017402f8d1a8157000410180270006026413c82810112001c3238047011619f43a9866d0dd6161c7b58d068133000c13c82810b8d009e1398003800218fc3208003198204cc00c84970002000c101802700ff) (ReplayFast.packedGroup 6 0x2772091cd011a4e012c0008c5100b6048c0f8812702ba05c2093c4cb09a205a47a6809f0826000462881250cfa1a043a987450df21ba409386ad086a05e412383f50391048e6938d0106be350c1ab8123098a184c30382f709361074680800118a2016c0c281d3021235040ea85e71a8a18ec0e88aaa83ab2aa459e830917f1074e68081f100960004628863f0baa174c293868b052229d40e8c2e902e303f465241239a860d7c0008c510096016c69f806b014f1a043a2869101fa329405382e901c904860018d010012349c0258d3d00b6336c0aa809b0242351c461808b0cfa1d4c34e86bd069e07c414d85d50bb234fc091843e827f351c693860f0c0e190c2f885451a8a175c78941219a4e336c04d815506b63404025805b069e07c40e88d430242022c20d8d3b027e0614262413f809604fc2ea81708243026c33e87530d7a0a6c09084c483a3016c31f8641083a126c7518adb167608b42624171813605540008c510996133c77484d108be329405380e70d1a1d4c34e86bd02e20a5c09a8139048e07264538c72827f0554025863f0ba6149c2678ee903a2117c65286ab014e1c2434a80e682431a043a286a70cfa1d4c34e809b02aa048409184ca824f104c31f85d50bb6174c6a285270a7a133c69d845f1dfd0486025863f0baa0a3c2e9852707f1000e02d80090002057c0018127027e38fc0908c571a0e34b46b48d610096106404f808b0d021d1434880fd19563da44924175869207242ec81751a1107263208ae516d20cdc53f4175917e16dc0b9c2e5150500960128333151d025631f8641063602520b5c6411a3a31e418d824b069225fa0b2cac70b7e261a0b0c0010c7e19046268c590636161c4e1413f800600243098607027e04846968d691aca192417b8f6906922a0a0adc001189a39146ac8c5c827f00241ab41378c7e19040448ea11d9904a631f864115b62b8c24d85871aed049e004835b0006057c02d80010242315c6838d2d1ad23384025834d0136049c6b2812900c2132c09186a10e561a0c361808b0cbe3c9c0f38ee4825334b4670809b00b618fc63b814f0272219442f84cb0b86134449e412799c235a40af805b0c821094324808b16822ba433e811d0ea61a740b7412389a205d2090c0090932130208cc1390932215a076c5db1af103a6000863f0c8231846268c470b0e0c6c7cd400384f6000a055c031014b15d402b40038012184c3038641000634b468d831b05ee0d5c7b480938692297a035c09f082e022a031c5591ccd013e68d8d2d0c8619047b040038012013c0358e3f012602ac07480ed098202ac18d8e3f02be126c00187550db60d2471f815f1e0a03f4031400380b61a5c35780a5000503b671f80090002391426040e9863600240af805b0c8618fc320826901da092c04889850f1a262424d83d71a1a022c0c28eb8815738fc05540939c7e03a2035c00902be016c31f864106b601ac67e8cff19aa0c6c1a6809b0f7a2b8c56d83d70936022c686867d09961d4c2688fa680d700241ad804f02be016c025806b0996133c26884d908be024c08c831b030a048409180310982049c67283490c7e190457183d515b2101c21b8cdd0ba60eec1d18ce90a7a337a093c04b0c7e19041a6809b15c60f541eb8ad9086e174c02b852703ce1a2a091c4d9000218fc3208c4718b631fc1a68ae315b60f541eb8ad91ef2101c6218c531dd20e8c62a41218012013c025806b06b6133c26584d10126046418d84d919b234c4260834b0c7e190457183d515b2101c21b8d290ba60eec1d18d348233132c26c84d106b618fc3208d1319ae347c1a6809b0982046457183d507ae2b647c084071a320e8c68b411982be016c3098607023a05cc350872b0d06022c1eb8f850dc203ae77482fe8127117c025815f00b6190c31f864104d2053c075831b030a0464049812118d2092c048898904620f5c093412182420c6c049814f0c7e19041a6809b1e462b8c421824b07ae04ec7bc80f918c904860008641188e3d7c61f41198636190466c8c7102720d2c42140eb82be016c31f8d1318de335c09c8091069a05cc42f88570d420f5c26340838d06022a035c04b00120d6c0af805b0c7e19040358083063602ac260849b19ce0d3404d8ae307ae022c341872b0dba04a2055c0eb1a65020e03084271ea21302035c6430c8209a40a7806b0636020c049849b19ce3d7c63e40938c822b6c4c2834d049631a2041c64119b231c469981390936211a035cd1318de335c6908139069a126c42b404f8012057c02d86130c0e1904027806b1a1233f467f8413013e0c6c0418093099602ac091824705ee0d5c1a487bd1d46297c1858ae6815733fc67e8d090c861904134840d18da0fd41258980812703ac686408380d633f418d800919fe19041ad8cd5069a2b6c24d80ab1a1901ae004804f00d6020c26584db01260464090812282530b9478241258826274a091c179114d04860c2831b0096057c02d86130c0e190412382310d621abc17b87450eaa0b9435386db1e0a3a5c1898a6c8233344c68e8d1f013e0462049c4cf08be132c26d84af0c8618fc3208269081a048418d80931a5e31e41258989130a0f544c040938826024c6388c7b013e3de463283a90a65024e209831b0c82024c1fa8f791302092c4ce41219a2631bc68e8d1f0122)))) (q (q (ReplayFast.packedGroup 6 0x18440128ec102a6101c22d406b8006045c33c86130c0e0bfc25e8643012e09ac381806b1aba338467b8cab1ed232441a580a31cb5027600186790c26181c17f80090133015c019c0330c82259a012c47302360f5404c802480d700ac02f811b01d6058c04e8587192e01ac05180a6813b058c67e8cd71a4a34746778d2305d6027429581ef045d029e015805f023603ac04586810e8a1a44072809985d633f42c38d10812f0d6400181170cf2184c30382ff097a190404b8ce11a363da41a58098812f11cc33c802b022e12f4321805f07ae0f5404b80a502c60b9c012840d0e0603a474b86ab0e12029a074c2e702c633546448ced1d4a02ae1a58e5a814f1a1434a808b01ca028c643809d192502963208c9f19360d2c172809994be08b44b740978c1e190c28f802b19fa335c6a58ca11a3a33bc69182eb013a0d2c0c0868b1502154c53c404f87aa013c1738024812b0f54012c02514e1024e01a8e46809f327c64d834b05ca29c2015c0490096327a004c117097a000462b827518c2161c1378c4c8007000c13b800904fe025a004c00304ee002469e8d1504e2013c13f8d470b0e00aa047c96113620c3c4c7404f8012000c1388d2704ee345469e86430c7e09fc6a38587009e33cc133824903fa22f2027c0011dba3142004c04f0636029c004800304ee184c3038641011e026407e82f904fe04dc0528095012632aa052c641196a0d241738a5e81273b840494099814e0d5a047c0a70012000c13b827f0002313c62b864318c2056c71f85f302c1013e0018277014e057c0048e9d0002184c3218c4d1a26346c02781e7043208441ab826719de0b6c1a4808f0072322c16b8a0502123be2047cc6f0fb602444df898f0f1e0f5c751404f801200040018277189a029c68986130c0e0d5c1a480fd19420be40818edf05ba2a0446e831113ad013606886be8013000c13b80010c8618fc053800918a234f46938d1504fe351c2c3802b00ae00cc01a80311e06099c3ed813b102500ae6a382771a2a349c0008c510c8618fc10c82110be2351467982670bae09244e54009814e0d6c00182770002190c31f86410012315c6968ce11a36013c1a6831b00622ba4571827f1ad216dc2df8ae515c202942f84009814e0d6c00182770c26181c32186410156023c0158099063603a40048057043208442f88267087a01344538ec905f204dc04a8ceb024633ea026c2770c8603b4207809503be3902004c003014e09dc1ad80ab011e026418d80e91e02013432181210422099c453814d0012181c3088ec9020e11f4267412384923c8a090c1210155046607780ba809b0c6c0af82771d3a183c303805703ce08641088543009a049c076c64304d2190469b8ceb0fb63c8a04cc15f06b609dc74e86431a26349466b841f01360d3404c803100ae079c10c82110be2348c2eb87cb1e41026666b814f023231ba015c08f0006029c1ad80ab04ee190c091821104ce03ac04c802a81d7104c20f8d6e813339c4453402b800609dc053835b011e03ac18d86430c7e1904206802b0f821f141ea87be8057190c0018277014e0d6c05581230422099c10c81e7011e03ac18d815f1d3a026401581df026e0254076816a8133183c321851f081a0264093c02b0b0e253a091c003014e0d6c0558277011e03ac090c31b01d2015a075c6430be6344c6928cd71a3a0d342ec84991679023e13f8002805700ac0478cd9012231a2047c09b011e31c2026c641009a1ef47618d2a8057022c33e87530cea03ac66c8cf118e204e4015824d00cd03ae3ed86ac81d3190c31f8641006600c478180370276103c423884b07aa2112055c2770002313c13f80e8814f09c4001406b9d7e33aa004c00919ce348418d834b0251002624d800906363564094834b19d500266928cd70c920d2c5a040038c26181c3218009000633046638cbf014e01ac71f80ab19a217cc17b835702e902ae65f8e3f199200046228cbb0096017c66080ab024a058c07e8c9880d7029c0018cbb198e017c0048cc1197e184c3038ccd00d63344324835705ee0d240b9406b999a00046228cbf1976330430986070c2201ac1ab82f709820d241728a83097612cc5398a7709be03f423d406b999a33040068cbb009632fc664806b01571a043a286a71976012c6608e5d05ca3a5c09340a7800632ec0258cc700be00246608cbf0e0218fc320835b196e05641a6809b024602ac04b8cd1083e022c33e87530d7a029c7518ee5048e16d4122817f0d1502ae6608cbb0e02184c30380ab08360f5c66280eb080102ae04d815900be02ac2ea80a7024102ae04d81590096022c341872b0dba19f43a986bd069a3b9414c80ab024f09ec65e40ab83ea333c0008c450e021904116824b06762b9463381cd01562b82091c009000632fc65b809b19820d340ac835b1976012c663805f0c26181c31f8641199a3b8c045867d0d021d4c3a286bd0d4e0bdc72e82e51dca297c541822f0baa3db429385d319a10486025863f0ba609ec2938f1e814f000462281e903ea32e423f8cce80070024000864300b6000c6288d3d1a02349c025812102d2048c0938e3f1e9a17cc09f80a7024904fe6a38d010c1e181c0ae8ca51dd2153469d8f2f0a6a047c11a4127824600046288d010c26181c6a1849b027e0bdc23f810319e60b6c64782d703a2) (ReplayFast.packedGroup 6 0x1fac3f1834d80be01741a6437181be0b821b1c74b0e490d7e02f805d0b4a16743f187eb069b13bc2c84339802206fa195c03d00ed0ca61f485c507d90c8e27d80ec801f21f4007833a863b00c403b42ff8b5e103a011c03700450bf60e081c305860b72019c50300650bd61b8836f0c350bae222845485d30afc16d42e78b42048214ec4f50a390a6e1328644817f169c32240ad815a03d2017c02f05ae02fa14cc59d02410a5e15b831e852b17ac322429180360e32126ce53038508de0b78ec684670d941cf42319ca6071a0b0c791024d04ee0b0813a845f168c134422186d60da430d421185ea183417e400b80b2002a101c54f1cbd07563208e6283a7389470e400180023912029c3c31cb1011e0238052839f012c0e741d180ba08ca0e6c05f07b501a602c806883931d3439f418f8e9a1c720bac74d0df905ce3a6871282e31d5c35c416f8ea63c920b5c7530de105a637386d882cb1b9c35d41638e1a1c2a0b0c70d0dfd057e39b872682bb1cdc38f415b8e6e1bba0abc7370e2904de3ad813682831d6c390413f8eb61c6209dc7430c0904e63a08604826f1cec30241298e0a12b2093c04b1d2d049631f85968247190419541218c7e166208dc63f0b3503b631f859481d7190419440e987a20032073c0010a6103961b683968157000463040a980023172053c00118b502960008c588147000462b409d8002315204cc00118a5025e0008c4e812b0004626408b8002312a044c0011891021e0008c4680ff000461f406b80023112033c00118a101460008c5e809f16ac322404989ee0dda019c501003900ae2d08644804f16bc13340259dae1aba007c7090dbd00361398002801312d44cf40038002184c30386430c82000c08b867900120d5c17c84bd001a315c69e8d2d19563b841a48a5f001e09dc68d822d009e09a437a8266801f184c30380030cf20be400483570c8200346558ee11a5a34f41a48a5f02c601240008c57022e12f46838e91014e009467086c11d8204cc63b814301420244648800f1cb6346c67b821f04f6268c6b44025801a00246968e911a0e0d5c3098607000619e417c8cab1dc234f41a48a830c82297c3d581630092045c25e809b001e346c3b982471d96170c13d8d68801f3a5c1168086801b000c08b86130c0e19e417c84bd001a0144001800f0d8200346398ec10286323c01481170e6a01240048d270002314409a805f0c26181c33c82f90c1e190c68082e903e200940138d150ee6395c13d821f1a8e17c42a28d450bae059456a402781223a5c1258f0e804b0034001800100563142006c00f00063b040a186c1022e184c303867905f212f400483570c86019c23983d707aa003413b8269004a009c01982110fb60b9c027c64112de25b4199897c8067000c004800f00ce00ae32081330022015a013c0030cf2002408b86130c0e0be425e800d04ee09fc04440258c8609dc134805f0c82328c6418c6519420d240148091049602744cd897f0672002a006c003022e184c303867905f212f4004835708e60f5c00780670c8204cc0508ec10d82017c32186110056009c035840d1c7e0424006847b02f200cc07286930e561a0c045804f0122009463d404f9a6634c42318e23153900ce6518caf004b0d247118e1c801f000c08b86130c0e19e417c84bd00120d5c04c81e7001e336c693807f069e045c39a81570092017c25e864105d229d452f83d71d96091c11687731a29003e04c81e70006002404b805f022e184c303867905f212f41ab847307ae003c13b8211004a3a2c0b181170c26181c33c82f9097a0d5c05080af009e00cc6698c8706920b9c72d403382c601241738032809f058c66c8cf1191a0b9c055402580be19e464d8ca301460d3404e400f8006184c303867905f200241ab8099012e003c10f80248067190404d834d1d46022c52f8681045a1d146458691009d009633c8117097a0094013802b08e60f5c01986130c1e190c3208ec10266005c05080af02a60b740398773038e147420380a502c6039475d8094814b029465040a785d207c446e40998006002404b80990005025e000809718a1003e1ad86790c26181c17f805f03ce045c0c7847307ae0f6433c802b0146190409980a1015e029c66a8cd3190e0bac0c0802f039e003c33086aa814f190409980af1d8204d40b186790056029c04d834d1d9d029e0158cff191a33c47688181134e013a051c6791936328c64e815901360d34751824704921dcc650406780be3b040a181350d8219e40008c4f188630ac61f8c410092058c01480a300ce19dc3aa867f024a022c62c841d1c7e3172051c001048e092c3b98c4c813b09dc31f87c904fe046a04bc6790002313c63f8c43188e058c1a681411882028c00086791886012402f8ec1026a05bc34f86a10e8a1cac348868301ce022c22f841d099e317204ac05f0152022c697809b19c5013e05180e4801309c400186790c26181c17f800904de3b040a18117097a1844027810908ad01ae04a8472809f000462b8c4d0b0e09d463040098006002469e826f022e19e4309860705fe12f468a858704ea351a004c26f0011009602784728013000c33c86130c0e0bfc004809d0442183c13a854504360b6c1ac81e700d605040128d0719c235a467b8c911ace0d2c16b852b13fd009633c8117097a)) (q (ReplayFast.packedGroup 6 0x254a3ecc5570d051f4e1878b5a8fa315ac31e47cb8b76155c74c47c9816a04b23e2c33513c91f0618489de8f7f157c2ef47bd894228c23d4c30f16a51e661d185368f2b1c8c3c9c7310bb91e4615481af04d91e3e31385bb0c9511362db85bf1815080e226861a80a7080c029478d8616277a3bfc4bb17691df62df86d68ee716fc74c4771861a0c3c4a8476b86261fda3adc30b12191d6614a851c815b02b40894757872214da3aac5b70abe1b5a3a9c6730c7a188c512474d872e15323a2c0e308d51d0e2db8e988e832d541808ac08dff0c3c37f473f861e2ca2396c72d16ad1cf61878b2c8e770c244f0473987121cde0dd85228e6b0c3c612472d861e30a2395c31311ad1c9e2dd82068e43304c1878b468e3f0c3c5a1471d860a2aba38dcc13060a2aca38cc557084a0d8c341471586222432389c30514f11c3602b810a8e170c2440d4709855a0d5a383c30913c91c1650189e706122962381cbcd0c991bfe1828a7c8dfb187c31289ea8d770c244f545318aa214c235bc6270d75172624785c88d53109c35446a787661a9a1e3c6b7078d1be62a8857c8de7016c31f805f198e3984662805d197a09dc65d827b19a2183c30386f28843167c21046f58076071a1e5c05b00ba0f2a379c5350a9a0d32378c6f10f26167c3cb46f18b5a168c3f246ef858e0bda2ffc19b0bfd1bb6142835c8dd7005c00881c483cb061c0f246e98c2e1522373c4f50b3e147a08dc11b02491b9630c82fa815b02b408a4181830207ac0e746e18c5a188c3148c348d6715842ac856b183d1aa61d683be84071aa410140538d52367c0298da08d531acc35444758c6a11d417d46df8ada15ac4a446dd8a2219942ef46db8c36088436cc4ff00391b5e30f8e2f0c9514f629e83988d9702e409946c38b4214041f180ec8a6313b42be85bb0a610f1601e8074877f0f141dc83bf1c110f166fd83c51bfd1b0628e86bf8c2a116a353c3ab0d4d1af61168e268d7716ec29b46b9875e0eec6c743c78d7237f41e38dfe8d730ef41df8e0a8d6f0e9c1d983b11c091ace1d883ad0766384a2e4c6350b911ac66cd83a31b291abe2d486448d573d6c04a40e981d2028a354c6a907860f1470546a99c0e0f1c70446a7874a3642350c4f30a3d1a7e30a860908f91a4e3498d828c07160c2c084f30a45152e27685088a8f152c30485468bfb180c2fe84688d3b111426046998c3e192a34bc5af00e6104234ac19d0a211a4e0f48d8a86bf16b40dc835f05b51a462798548827718b409d8e788d1f185430c819282b305641a58ece8d1b0dd430d468b861e2882343c1e105ed1a1632086448d07188431e4681888a19fe31a861a8cfb111c1c6467989de142233bc37d0aca142233ac281000d19ce30f863c87b716dc27783db0b15033616280cd05bd19c62da84f10b1519be2d7807304d119ae2d686448ccb05cc39946638b5a06e413546618df611aa32fc17d06b119760cc85108cb70abc7424659871a116a32bc5b30c99195630b82da8c93055c365463b891a125a302c4ef0a1517fe2b1850a808f0f542c840218042011a2f5c15f0dad176e0bb83588baf169432245c981e2111422a8e4108f9171e12d8078840f189c32641f7840e362c0fb8dd8840f08240f882071b0517163ac87468b87156c70b8ddd0a6a382a2e0c4ef0a1d16e62ef859b879e1d3a08dc11b0b420f9224dc49b039916662d08124816f02dc09942bd80860072149c4fd0c66186a012c293004a0af22cbc5230b5616b403e4595816a03d22c7c33d058e03aa2c4c07302a5104e0be84128afb13b428545318a7204fc38744ad89da199224fc0d105b911ce2b3863c88df16dc32644358b3a19121b6c36d0731104e1ae827306b10f6e28481730e490e4e2d285f686bf185c291434d8fde104c25683db0fc60d343a487f10c3e11ba1a6c3db0fc61c8c1a683930e460d7c297439387b61f8c3f6855f0e46172471a84130fe2187c02c84350fbe11cc22d845706f2120c25385090c7a1f44275874f07260f3c2bc84310bba16cc076840307fa36b221ac3db0fc61fb42af85c91c6a104c3f8805b00be11cc22d845706f2123428487d30bfe10d43ec44738fe2016c02f8441088a1f643e984358976127a1edc41308e61d241ed87d10a621c8c21a86448a630e1429844358fe2017c02e85a50b3e10d43f6453383720b7a298c61108b514be31f86448a5b0b0416e44c1870a116a239c7f10c3e13043ef848b0c7a153c2b5856f0fda1df42d28473094e0e143e8452b84fe0892294c0f10c6a1202293c63505f1131e15785f088e7147423984f50fd513063f8861f098218f42a7856b0ade1fb43be85a50926131a26dc4d50a3d131e20984c689ab183c32244c788ae117430a844708920e2c28f84c583460072260c413095b120c24487d3092f111422b4495857e0b7a239c525032a1474275805f00b201740d7879504aa16440a086b68827104c3ec447189261152237c5650c79119e1c28522869b0d343f54413894a104a231c63501e20be2196c23f065910d63f584258b6e163a210c4f501d9106e0bd8358882b18d4078848f08f5104e069876a880313e400e43f9855e0d721fac0dd08b50f8627c84f700390f7e06f82de87b7128c3ec43d9855a0d72192c6a506490f5e16080ea87a70ab42f943cb856e0c921c9c5a10b56) (q (ReplayFast.packedGroup 6 0x187c31286211595328e7858150994328c42438a16993f13c42da858c993b189431189da828b0514638c2c1093d289664d8a33096228920a2cc71028a326264dc4b50966285a475c8eb140932666498a0a992f15ac2b788d695db15ac5294a0795da281a64ac5b70dad324e25384a11411048e64381229923129c5904c8f990e007409581d4991b18946394c8b894226c2643c2cd059e007263ec4311c5131ce25384a1150d311e477830d150130461f6840e9527188c3128a9296fb0e1463a43fb8b6e1a620a2c14507f52c267378bae828b311c0a28b3318e212845be8b090b6e31cc2538c110ad61b5a608c487182131ce25a84a7182339bc5b64b09894e2dfa450c61f0b76155c733465381a6194a38cc63303be13cc2b985448d4712d45924145828a0fee6388b82828f18cc35141459666321c0a28bdb0b6e051c1c28b77085a2f742b585dd0e661d2c33984891cde2e9a0a3cbdd18fa2ccc4d48bdb0b6e22841878b1716ee2c245ed85b71392163c11582770dde182c319845508b6174c5eb8483028e1c641fbc3fb07ee36a2377c33d0ddd22862d58e69081e109c030806f1142119c28e81950a9e1774398817104ae0954145822b166a163c60848a18c2a13e427b88a108b505160a28c4798e2319a0a2c145070a0e2c1828c4709462a242c7833d01a605dc0a985c706a9051663e8c8b028a0c1463945db867a176a639cc73182905162d5840f00de0c14188814511ca034c22d86151c56068c23341459392163c19e814504de0d52645cc71188d322625d8698990f2f646388b88990b16ec2ab85dc9907268c182830f14ed32060f08c7f872e152263ecc7107d131b61828aac98c712ec3254c159542128c5444c1196122f72604c2c718c5298e19e858f0c6a298a1bac3750a391b6e320801d059a1b6a600c63315492ede60889b9180230540ce855f060a1c84559833d0b1e09dc10886ef01e218cc5db8c0908c313b437c870f02ae38b409f874f0f1e1adc23087d890e321c46364c7b867a0d6263ccb7d17122f6263ac36707d52e262518b8898e7163c19e80d304ee116c30586ee98e316ac34246898d1228b25bec4a709422df2444c4a9111131be41484ab142121c625484a710e131b65c484ab112931a61528222878319041e04851896621425bcc4a709422de2633cc67094612845c64c6797ba129c5c04c658c020b62631ca6301d5318631984ff0c35317e5f384a11809268e4d18b4a98bb12ec2598bba91e723cc59f4c5b98b22f74252889898b31284254888c9417282c2518a2698af12845154c558626232a629c14708b5314651484a11469313e1848e228d771aec5034b8f971e208c2528a26971f1284254882097072e3c25084a7170531361828aaf09422a8a625c3050622239a624c0d308b5311e1878b16971f2e3c2518bde962f311c58b84a31669311e25084a7162931162b2848b0a16310e71b863c8d93034c360468190ae128442c43c1858e1a021ddc5a70d090ebe1e083bb075e37ea287c6c902e60b645f9850e98832d2c2548862987f13e40d1851e9867169427985710a3930be06b801c985718c430d4bf386f202f422d4b99947a12a44164b6996d221d4253889896d312ac2548b8c90db2da425384a910d92e465c88b17095621625c8c4a70952214a5b4cb850956224243bc877171e12ac44d4877894e12a443b4b61980e129c5cc49cb9396282c25588229397129c254881e937f16944df42078b7e272c756820687a716a41e94b5b855609b25a6c9cb1d5a2c3a4bcc19d12f12cf62d48684966716943424b1b833a066c45b488989422222587c5bf0c4e192a4b9c30512e52c261828aa092e30c144b84b03867a270e0ef89c295f7234418589e095eb2cfc186893495e70c4c4664aef861e2d32576c31311b52bae187890895d312d43254ae5861e21022fec3a50bf92b8627885bf0ead1006292851f0712100256dc2af06ad2b662bb85f695ab18cc17d4aa58b1e0cf45314a8f8c6a03c423d44e5886e1392537c43709c129a621b85ee94c709dc3774a61861227f252fc17d09c5274e187885a8d1b0dcc34649cd861e26424dfc01b002a26fa4e5c4f10b7e162a4e4c2c7067a048a4e1c6330ddd26fe1ba83670a4614742bb81be934f00ec03b46498c920b624d1c301156d26762a98682931f0c4448348f7861e23da3b5c30f0ed526260d78266930f142471b8672930b188c5994981884e13824bbc30115191c2e385881c92cf0c2c4634715861e1c524a9c30d1241253e1878b1a928b0c44480493d89e615c428f493186262322492c8ff0c9924762df820711ff0cbc1ab48f9861e2c623e2c7c514ad23de186894091e70c0455548eb91b20c1c4f448c3861a201a45fc2810be522f62b7855b128922ee2f982ab0afd2286065801c86c719c41b187d890fb0c1418888ec90cb0c4447547418e261d023b8c77116c5214625a8ba887eb0e1c1fa484b860a2afa422c72502e619e2421c48b09122eda383c707140120665b3830d12a9204e188890490230c3c1888912901700540e24809861e2d02389c30f0e251fd65a98309157d1fce1828a748fe30c3c59b47ef8f7a28f23f6c30913fd1fae31583350c991cee39d89fc8f831f044fd47e9861227723f1c305154d07ae0f585388fbf181c32241918322062428f47db8622) (ReplayFast.packedGroup 6 0xa041ad45c79c6a1e4a2b3c6290c562a72194c32908190b3637685de828b13bc0ce82b519e904e609c8145059a30142b3814502720b34602849f146a0c3c1828b430bb62aba2b3c2c1058e1c7451a42cd8272051416684a117c50b362b382c705820b3409c8145189a31422b3c5670272051425085c71546298c2b38139028a12842e38aa30b1e09dc5bc83bb17ca0b345d486ef17d2121c319885117c2155c64a45c7859a04e40a2849f060a31422b3c2cd027205142b382cd027205142508b37093e0c3c6284567858e0b041fac7130e750b3609c814518bd04e609c82c1058e0fd4166871b14710b3609c8619059a120c73642cd8ace0b341fa8139058e25cc0ce83051572305430f83bb19ee157c55a4567859a0fd409c82c1141628fa1fac13907ea171c16682c70acd171e1fa8139058233922b3c30508e7128455343f59cde0fd2226c19d0c9217021fac2cd02720b1c1fa844d0942267c4d984870fc511362508d0b060a30042438a9087eb04e4160896102720b041fa82c7059a12845128c9d194228cc2b387550bf90fd61668139058e0b04167c4a10fd10b3609c8619059e0b34633817587ea00741bf8c4882732024239813917b2304c0a28bb707762e2209cce6f027213bc239817510122a4c2c7822b04ee1bbc30e8633089a26844d489bd136e12ec2df89770c9511360ba8139101211cc549858f04ee1bbc319860b04560cf422680d302ee116c0a98355007a171a226c19d09de0eec226858d0e4a05cc2b28604952725cc0ce83051526157c55a83bb18292a4e5498cf70906034c65541399cde202423989bb033a2f745dd844315de2adc317813895df11cc0ba8bdd101226ec0ce858f04ee306c25186ef18ba2e3431983bb181a305c2a8857d0e222c3a09cc4ef056a04e46338157077618144e6c561182d05d640484730e4239bc0ba880908e627340ba880915de06741878b0897d718542238c7e9613389430f8b0895df05d4404847315dd05d67378174934718c430d86d989fa1b620bac47317ba20244dd819d1776268c60d8c5d0c5205d424180d308ae117430583790b821c3c7168c090c9d05d62398bdd10122eec22189bb1346306c62e8629033a05d43278b0f065e340460641758eba1d7c71a81750c0a343c2e04b098aca33da4cec4ff03b21522404c4731012127c51c4809901211cc24f8b0908e6127c404899d141739bc5138a1909761d5451d83bb14152c2673789ae954b318400e49af891228624cec473093e28fa4b8c37f08b52026239849f1479070e021838d0036070a235c76308d511ce25084728acf06642b3477d81c60842239ce6f08e517f64668cbf145d11ce23985fd093e2024584877d0906121c069830508ae2a443058aa48efb1f8c19e858f04ee1bbc319877d135e2fac0ce84ed0aa6267471b850a8efb187c188897119ee0674004877d135925c62a9855f125e2b6c5f647e38fc6187c4b88c01833a0c1467b855f15520eec6394b098bfa122c24f85fd08e620244d98bf7176206743118cf7060a154c5568c0117e120266508a2d146628943aa8a2f0776324a239ce6f093e023c239819d101217f430f830f167613bc622480988e620242fe4473961217f424f8641198e32845168c9b142e324c23983f519e61d1c7168b0f14560a4c6308c8e99e715943a944738c3e182c239875f18120aea330c6610e8d11ce220874b02ea11cc4ce846b119a28ac0718e30998f127c5194b098bfa127c3f445fd89422c242fe849f13622fd45d784ef17fa28c40ce84b5198e2aac2c7822b04ee1bbc3198bef0b7e25dc5874cc78c5213bc15a8cf3198e319c1dd8bf88bfb17f4584c45f161117f66868bfd093e28c44d88bf5175e067427784b50c52034c688875d0ebe33cc71a81750b8218141bc845d090617f2688cbf50c9e2c3c1978d0117dd33ce3ae875f19e63c42687c3a508d1343624f88449a17188c3128a909a1306840d8801c9a0f241418488e29a0b236c18288f08d771aec182830f150530261978c089a070a0413e85469a0318cc6044cff94ba2dac1808ad691e723cc5904cfd8c6a3a0267dc5a7082125de756858c8e3f1c7c51a47f3934628f23f4c7f3061e1fa23f9c7f313f123ce4bb8a14908b23cc51846ad908a339a04fc09f0bb21ab22b3c56719ef18f471b860499eb04dc3878604922f245c251892a981f01bc0a9444d889a303c60c4cf38882143a678c2b50c5e0722677c19505bd33b614785630bbd33ae2508be4975b12cc25a8bac801312cc0044ce9894226ca351c4b30d45339e277858c99cb12845164ce3833a1a5412a8ce182ca1c5a66fc4a1145d2586250896099bb12844fc439f85ea0e7a66dc5b10c8911ee265847a99b3147402181be8dc70f3c3714cd7889638ea66ac3091569334e1e88e8e99a3112c30d4ccf87a20de42054ccd807a0542665c28b0bbd332613a8356981f16d46074cc78b6e18ac3254cc5990a166c3ec4cc386022cc2660c4f30a4132fe0bb83f8927b169449e4cbd8b4a149265dc07902a132e62db85dc93af15dc0da852492cf0e0429148c5918a0c244b348c5918a0c4c4eb4cb789f2068c2914cb58c561932659c28904a132c618288e4995f2374623cc4706020c0c48848dd861e0c4418288dc995b321c0754cab82ee32a60a68595021d329e1cb8546994b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159444c452b855e15dc29585f09ac7084472583548e231c9c38886f89ac309dc1124d5f91a60c144744d5189de055c0af8d510a150b362db861f06b20cbc2378761079e0b323cac6a50641162e3ca858a9abb010c2604123824602d400e4d5b95922d741808a4e9ab313d409243f18bba0fc433c4d57874e380a6aac6d3063d354e30b860905f535163a483791a89354667381950456099a6a7c5a9055a17c21f8c3f10e35353614283569a9739dc0e245318c4e14c26a4c07305fd1ce62d7873888cf16ac2334d478b5a1a126a2ce350a21350e0ca85109a83124c22b4d3f85160d4241ec83d094a2a9a52fc49314bd17162e286729a7b0a7c13646c9824a09dc2a6404d8b4a01342bb86c90366195264dc4371c9d298e1e38d9319363682101cb7d04051b26531804d0aee16941c286c89a730b3c61c4d3781de0bea293c0f1151e18642934c4784fe08a259ccb3909422d12531c5a5009a15dc53181af09b5298e0268c470b4a15dc61f89d71a26298a69ac4f31a65298e2498a629a6718cc0ef8c7e9923324461c4c478b4a01342bb8aef1a2219140068c469a5b0abc6234d1389ee0e0c28e4c91962e0c24639434f8212054a0fcc1f91bce0d3c6e14c83845a0a5a61ccc830f81275e2d2838b13ad2ede30b860905f11d660eb81928eab187c3aa414b820e08a20a4c6330a9101360a485a5009a052c0dc8c908a270e2c5db424f83c631fa0c8c6cb08b5052e0a4824f009a052c47585a50a2634cc134826d04ee06440dd8279042203bc689801c8a27052402685a5054209a413682770a2614643ac82791871052e02681490b4a34cc0a58d2c9a670a840264ca1859604ca5d4cc5d17522f725b5cca116d534c61f480029a5f007409581229a5b09a413d8b0899a318d466849a18dc22682648c2a104d9013602681490b4a32441c2840f137e31242d28385081e394430a8758992305242d2814b0b4a05241278d2d11ee324425389529a5b34ac47b814b8d0a034c0bc849302961b2c22b4d2b9a560c4c18784a7119134ae2538944936f06f44db4d299ca2175a4a9c953142925164a289f49a4f2bd451849f9837e061c67e4813902627e2692c2bf0525348e2e681249a4308b41284d1f8916233a3acc5a50eb2104224ec097093a01fa68ec39117a534662248e3a9a2f0e0c223845a9a2b034423c496d866a0ccc4b646ab812e000c35580889a2713dc1c0851c994f2584653414f829e1912688c9bf07cd343e137827502493436021851c893b09e424e824b0129093e0a485a5049e19121adc17706b509160c4824499b3185c0c58cd88673005c19c424f82ee053e127814e89830d9c00e435387d613dc1b3852284c30ab41364149829201362d2804d0c890526130814902ee09842d286450c1e148c01e846707b201e20a4c2610b4a1914762814902f634320a4c2610b4a19143088ec5098234341a9814908b614641c28c469a1b00ec31f8d0c89831694322863f0c220d64001814909820fa2686c3d906ba06fc00d83ed01d1342e0bb83d88d5709e43554cab9ca2000a130c2611956340606f8cf588b633ce30c82dc99572ccc6554ce581a6335e249845c998f18542914cab84c2169465585230c2a3122655c26101a6116c30c803b11d6098422d845d0c1611247158187192b0bec0998c948cff19fc1018cd68eab1b843aa4ca196260cc456b467f857e19fa478c313061223c264ecd891bda0e9c6f74c9b874a366264ac0ff029931562e785f0936f38ec5f189b6989b18cc5be861a950310ec2fa41f783ee2a02623c43b0bed31165f189b700392f1e5e389f70622240a604c9f3045a29524dbc0c905b909867628261007a26dc03c840301d2175a101c63504053006458830f116d195632a851e936f09844db8bed88063c2a5f1c2c3058a00725dbc383176d26de13085a5136e3c342f94b7d85922fb24dbcb070c890986130899f16f909864db82610a3216945f14bed859600725f1c6450be22c1e14080028ca3192c3288627160e0ccc5ae49b780e62bbc63a89b6978f0c3c62a4bb781be2c32540cae7066e2a025d4c4b5175d26de2d289b70542099a5c4c27904212c3606682df058600724dbc5a504f226da584c43b0be526ce58685bf160d23de47b89b295df169429749b780061912408c9b7102225641868b6a9527110c25d8e7894c738ac00e80cb08ad28e62ad88d288f304cc0a8439981e22a3c23c844b0731282e039840c940f03c4108420d8c320bda104cca50c7907e61a4834b1b8107de19a833314d902ce0fb820d041207e46c040b1816202cc30d45678c3e159a4dbca0714b9236e4f5830b11b5263e188890e91ef23dc4c78b4a936728f4467831313f526863108bc891d7231462388ea91bb281452c828f11b1231646e88c4933f168c29749858b6e399a4bbc489144125ce3ae8e350cf10ffe1ff864492c318c42a2485189de19da404c6730c7a0c3c4c247e38c3e188c5e847718b2a05322c8c22b0b211c7673781390e3a05e43b847939422128c516477182721d5e26784e28eab189c5e3459187a2164239dc77114a9066e0ce819b11811c960bc84e88e3b124c09c471b89de162a389c55518611bfe2a78e4e8ddf1bbc184830f13c91bbe37f8a008ddb18cc2a246499a120b6a2dcc5b70b7219ca30ec5b50ead17f611586ac8bb7) (ReplayFast.packedGroup 6 0x2cd25ecc17701a6162239bc5ad07161cda03bc07704d5225627c81a708cd22264448895094a2f626c4c1ab04cd360e2a680e501d935fe14083569ad709f414085449ad30c1455d4d65886228826acce370df135462b28a1a8f1b0c443c643cd879a1422002c00511353536203832a999300c408a4987854a076c114498389f60492492c2851aa1247613e854c8523004c14846938b5a06e4350461d8b5a147a101c38508a907fe101801c83e7156430e41ed83da1a4c6bf41ed83fe07cc0f68dcc83ff372c0ff8dd891ff111431a80f108f922d6259869888d718a4235864e806300c403c485999560d9c0014415888a1052411c63b091a010422a47d9866e0ae418f47998b5614923a5c5510b76189c73346718b960c8a106c60b041919960ef82248c03252446c819d118116f60cb8199148d155e2ab89490ac225522abc56d0ad23092120c5d1048204921b5c36b071901ae760806a8aa700442a942f185720c82124c2f106a9060e28b820e804b060c12480248aa700641c64527857e00fc16e45158b4a35aa286c59f1ab112de2798d6888c7154c29d44618b52099a1fbc5bd096e192a1f9c3f314e20c3c4ec43f386120c144fa43d5850a178218cc0f1022504fe09f8b7d19f9083e02181c6840f07840df418b97c63a6a09fc4fd072a152207ec5a5036630fc721851f05be0dac0208083818a007203ec6210b7e192a007c5dd0cca1422002c89901fa224c3ff800500fa216400788970106167c2d5889510d604fc1428357065e1c9c1038761079e0fcc642413f8aae16ec2ef87310e4619c41ea8882810703f444987ff10b2001403e8891001e020c09f85a3101e06746c1400f8b5216942ce880f112222542a985bf041e1d7400740fd8ffe001403e885901fa0abc2ba81dd044903f63ff88591132001403e818b09e615cc07e8d8883171ffc42c800500fa04fc2d0886b0b46203c44c88971122157c30f837d085a0fdc2f0828506ae0cbc0c5863d130e1d243008e350da61a5428888230492395418f88488317226418c8823060a062c41b43f78abe1cc43998e350e961a5431e8319104504fe44c88971122157c30f88950b6e04fc2d7880f041e1cc43ae87bf07e33534237420f9c6a1c8c3028ce7033a08b44118e55109104fe44b88950b6e2264448855f0c3e21ac2d882a906ae0cbc237875d0ec238d439183cf07e103f60ef8633041d01f642c813f104601f444c8305106e077c31980fd112215cc28a820f8a8a09d40c540fd827e208c44c8305106e03f444b81df0c3e06542af818b050a087423185df0e5e38b44c1852683170d041ab40fd8c66077c2d482af0b4a0fe42ba8229006a03f40e3818b05f501f642c8195112601f444b85a51122020c44c407d912606542ea85bb041e0cbc388872711221d742d6859f036a16ac28d8723112a174c435807d07ee19c2107c8b510b104fe44c81b31122159418c861f036622440ca867319ee1d2444a8e350b4214441be886a8107154c2be870f1c5a003c44b87111a9a0cea007c2af0b3a247444a400590b21ffc6c5800f104604fc1078083112e2b6c2f885f3000a0a52041c7ff032a06cc448889908c2224c29887110106072c19782e510f620dc31a82bf05ed11863ff81b311220654107813f08c216dc44a84fb0a1a0492230c8990abe1182286c27906ad083e09f81b311220654142821d055e083c44b88990676224c28685b7112a13ec13781248a1b0cec449855f0c3e377c3df87310e5e38d4716850b0c9a13ac17285450c6620da19dc5bb0df219943df413f8b6606cc44881951aca04fc44988990c3e173c44b833b0c9a0cbc66443198906122443d80d9092d04fe6b2813f112e2b6c197850d113104fe3138d6509da15f4387813f0a6e38d439881570e9e17741d487d91131003e6c588590ffe003c18c889711320c1441b876986822b6a286c4ed0c3e193474c875d0ebe38d40c787990a191d9e15785770682076c6b1431990920adc0ca87ff11320c1441b831908c61d9c44881a3036a1da419781db11320c1441b821101de344c00e47698c3e19343ae86c70ad60b6474c80bd0906122424b887a8ecf0c64231861f032a157c3b3832f067619323b3c1950ece0c6423185278abe187c19d85270c951d9e0e581df0a62224a293ca0710f612ec44144638b6616ec2db8893112a077c31984fb0a890c660ca854f043a084c18c88930ae618cc44884610b6616dc44a84fb024a0c8c2a680e504f2281a230c61f124a0cee3ae875f0ec238d43a583cf0a2218f41da85dc8633087c42482b7032a0c643ae875f0d8e1d2c16c87d9017a120c08880f1091221ea18cc21d11fd003e44c8859063206541828837067a163c163822b15b6225c4e188930b76155c231887b010622440078da88107155c230400f8aae16ec3b48767035e203c1468083190a12243e586d702ce105c0074083906e1da43b387330e5e1d2c71687d90e4e1e3c24184af02ce149c19d887b1daa12fc0414da9832a177c3988e3502e21be444881af04a2203a6c5c8590ffe0a8c42c87ff1132362c0ed8d899b1220da6c5c2231b1635d441b4d8b913236261828d83904635de06c82e09aeb0d046b8c21101fa0d526b7c5b31d3135b60ae87609a9b0cbc6a648ff91fe1c9a6b5c2af0aee17c26b4c5730a3d359e0d982e89acb)) (q (ReplayFast.packedGroup 6 0x1f163148ae88f270eac6ca41f58c4207d22a1c6310a851276042849c848313fc1204183831a060a230c2ad08c1098624788fe828716a413040af828602ba14ec59f053919c62ce86708e8b111441147078c7e181c30785d30a92398458346519a76000c31f8e6088331a64328409f8832027a380c61f13411bfe1648c608dcb159445e442186ca0dbc22d44038fd221121e1c03f1ce90ef601e836708060e321d8c60b0dc90e9e1de83a707620ea41d18d90877b10841e183bd076a365a1e1cdfb0786363a210c4211bf91a2630486170c1e0e7a33bc0d91bcd14de2728138873311043a28d98823b0474344434b83c2064a08ec11d14a9085e275850883f3256c20d411d823a05e429b411d892604742098a010612279418c84cf0731047633b80d700ae04744f283090826280208ec67701f2124c1cc84af023a2bb40fc8341042907e652b8a0103f2122450f8635088a11f43f98e4108a907e62e2832f069607e410882171b8919de1cc863b099d198606981148cbf198431e45ef892639b229bca2d094a20a2271c3a10a6d0e662f7811d14a6295c33b865f143e1244271817d14021bfc52583990c4e16ec3e286688dff280452a830913ca2a3c0788e310e29197e32f8a548cef04745768a548cbf197c3838a570c5217bc08e8a5302fa138c2418a550ad61f443a783cf023a0f54529465f8cbe297c50043d587aa0d7232fca57023a17bc3148a550cee1d1c716865f097628b232fca570626193c32f88d48cef295c314811d14a612243e8465f94ae294c197833313e2270c4508a4a8bdf109c24984e089cb16bc342411d823a1e4a26cc39b1c15047626c84e502f220a42558a11017e20a43208ec10e0227c408e8a2c8a7b124c27144d9899e14f426c84451cda14f421b8c6e8a7b14f42418a55091230da29ecc310dfe17bc2a78a55137a1d2471a865f0aee15d45218a4b09da19dc50887df0a79197e52a8c310dfe17bc2a789bd0e8e38b42578a571cfa0cbc32f87148dff295461884af0b6633a42418a570dfe1b5a674cce9186f30dc50f4ce99862393c2a785b314aa12bc67486d714ad30de618844508aa30dc2f9828110b2191261bc2a7186d33a62448a548a7b30c47278c310a7a133a61bc2a50e2914f6222863b091a0ca422a84e906fe00e407b8e450a7a11f229bc4ed0aaa14da618c5a70f2526f63398a568843108470349898b5a0aa44c4473b99d226f238ac73b0e2a23541898a008e0b1c146188a7f061e2b4a618c301060a2d9a563c305158d30b66168c310b7e30da616c5b70b7630b235dc6bb19fd30ee61a8c3d0b6a30ea293c5270315398e27885bf0a71397e276878f1ada1ada2e3c5b70b8e19e272ec12104f603b2007c5bb001d31ae02e8c6a9cb7090c0c942d9856e0b6272cc031021519fe15f867e9caf1684342497f8b3e25fa4fcc0f11d2600d45be89f898cb067471a86c718ca142a32bc4eb0bf2195c0924e53890e33da20bc4170a89392e1bc8af09c8f0ccc15d429980660a622f2c5e50c89126e2db8ce6883b107424d4215842a0842717c1db0682281a713c17d07b1359606c84571a4b186422384491a120b7a2f5c58d0bd60c7a552c2bf1a4a2a9261cc3e103723762057c0af02591fce31881df1d02281c07886190c26185c23e83951c5e3132368cc390fe5046e13a826f02350d466b28a1886630cc471386d106a137065d48c1a8e271acc38985650ab63072389c6b3184a14143598712988737042b28c429c8b10dc15085f2885f10bc2ee4b5b8b5206b45ad40b5867a272405a82f89c8711142238d32886b18fc21a4e3b8a42185c16f4e37870e116a293c52705d1362615f8d889c5f015401a82730445150e27e83950a8500d601f80350221387615f8cfc9bdf16bc1364d3f86ce0fb2371c28b1a7e1b8c2ef4bd189622f425d5cbab096a2f5a5fdcbdb175a2fea650c2c719413666305861905f110861d383b91b31003e2a884ed001d0dae2ce842106d603b26f6c4450405379e24784969bbf16d42ac85dc9bb316b42914dcb86f20f446a44dc7845a1f626e1c2df1a870de46a14dc18aca14426cec5a3047e04826c9c1b71b13038416f4d81803a38ac4b84a0b8b5e282a6becba90c95105e30b860905ed05be2d681af096d059e20b816702dd35ee2018c7496d700f426043238b420c8a580c18704412bae1fe843c931709e41aa497f89ea148a10ac21506a90af617a83968443088415e496d87fa31d21d3c3a71b260eb470043a787420e9c6ce472d8e5a2922463c5a905563622231cac316ae0cc45804205840a29e419b8ade840b0cd41998a6683f707ec4b7897f066e266a0fdc96d12fa0cc44c541f783ee2daa0fac4ed08c507be57588d083db07b40f781fb03ea07b40f781fb1af908064638b1b121107be0f68201040a07bc6c041f583ea35ea6cac3ad074236526d4c3b71c0d30ae2228c2a8f2316b43c84d8b8c1a185c2a143bf83be08a2105c54f07660efa0fdc1fb041608146e3452b8b4a14aa374c60d0dd110062d5840085a3006c00c82d097bf16ac28e4b3583560dc235fc3850d7e119a578c5650c4624922ffc81d10c217fc3fd4925988619e2424c5b70abe187c31e85b9124a1d3a423c84915e212a44234849894a1284424488f911e12a45ef43db882210341bc83d107b51a0634084a9094a) (ReplayFast.packedGroup 6 0x33f2071c3590ec6227439a854f01c60bd45528d5103be2cba071c3590ec62274071873589061cd2071c3590ec60c3c50d885b03be153c0718a528e6b077c31982cb0a9e1cd23b1c3410ec532ae2a2854709fa0e5a44ec89d03be0bd45528d51195633ae2b28a349957153c2438b2f81c615945144aa58aca292250dc56516512276187885b0aca074c0ef854f1652038c59b485b8aca2d5a3f9cb430952216a3b1c1df0c66153c17b86618b9e2c1a17ac1df0c660b2c2a782f4871f05e433042f5857e362417b86d905e9038e221863301c612ec30b838e8e6b36546a0845501ae1b64699836502910d662b283588d331cd451d468b8c8e32aa234c68b165d0e3e30f8633029215141c785b308d21d8c34c47a989221fca1acc56b06b222742528be4882f0d040f1841706a911ae31981df0596362455240e38976110c17b82fb065e038c23544178c6609cc13a841685970b2c69b435994361ea40bd834106b11ea62b58e7b0f52291250dce7d0ad633aa39fc73f1435274e4e9882485eb191c0a482f51a6536260d88d889cfb15ac6014e75969e0c3c520442f8b6e10ba2fac2af098e17d42d3843a9acb124c6b24a118b4e2842739c48d05d539a621b84e89c0b39bc711449b845a126a020c04100e63812732c2a91d09398e30c849e83f305ec0fc4e5f82f239660a68ea7021d394e0bc8153029a3b14753810c9c9b05347628e409c8b127c05bc0d102f202dc0a641c580760712721c0d302ee054c0a680311c833a9c0854e31808638aa0eec0d903ba15224d1c4451345384e06c8e769c0f38dc5be418b9aee0b740db81a50c3225c40c54e0588ae112423c404188ae11742248447026601026fdc0d302f2124c0a984e91e1a1172020c041071937be21086e89b3f1b44250840285fb010c17e4d958c2a390a6c8c5ef01a605e4365814c9aaf139472b871c9a8b065430242bd857e0af2394c32f0e511b2627d86c8999b16bc039826a997700cc30d4c8d861e0472324c0c50c912a161bf845495030a8435446ed83c21bb20f9c4f103e527562f0859b0c7919560dc85ad0ca926d60dc826c87bf037c6ca83de923b08b4356457b8b6a332a0f6c57b03d91aa60398dee8abf16d42ee455189da15442844041808233320eec9b505c20b146848dc509260b844da8619145a06c44b88cbb123a153c35481dd13aa21cc2af886c93ab371424989b50c3225c417081b1145a36420eecdc5055e0fe408481dd0451247651682e1036226d430c8971197637142498b6905c206c451689b50c3225c465d8dc5091e39dc48e86230c4a2a142558832923b0b840d88a2d136a18644b88cbb1b8a124c2418195150221b431e8d4516611aa62a7871313aa0abc1fc8109045115262a489b5058a186454080d905c2116c021801d1a2e0bf2306c6a91b3e355c7044549936a0b1454080d905c206dc00e842101b20b844da86130a92098c3224549936a186430686171b8a036417081b9145a24746fd8e770a9207941628a81036e120c6a0835d02ee3b7405983570c2e32342d18279024932366a785570c3200744b8819518ce22244368917191a33da6fdc29f1afd152630b860d0a9209fc6c5491d8b0615fc38482811239371606c8da9936a365630c84568f270df462146a98d521e4c6cd4d9196d232ee06c8e771cde32ec0bb81531a77165472c4a81858626d2360c5ab070a1b02512c1091d2a11724eac27f04e22a02228c0b108a20f0a4a3c4f9030e147a351c81117521b7c18786a28dbf28944ea8a268aaf155c2b286df0ade251a668cc1709422fe21d2c3a51b511a7e7028e0b0742384a23ec8af111a12ec44041ff8c6a11f434f86110c3207fa4e8c31112450a3e143828f13a1256e311895a966338ac22d41ff99a207fa481cd3b1b222cc418589029b230c2418389289a77238454e831314e533fe450845894f3188c729490992122b04473831314f124264848949060e2d52484c30b06122422674cce919fe20bc185886299ff0c1c189884099d31fe440383090ff532f6461882c92a7254c5904c6f92aa230414589108ceb19d40014c61894e12ac0024c3b84ee088a0e8c18503a12e2e2d18503047a0492516c1ab05c121ce516887309522e2a61bce4d12c1275651f84bb1431271e4e089d113aa1c444e34c2d985a30ea618c437078930be30c8447089234241ef4bb19d1600647284b078c1a185c2a243c5881a0f142054aed80e616bc6084ae98aea17c2461c8c310c51d6611e85030eb12b96101861508cd04ee2428443096204ea56cc5b30f892b5e2228de7091e09844508a9f86ca1152411c1af055632f44118d4d04d92a3e13988be94af3a5418c4a558aca2422529c565166d244e541830b1225292e0f18a0694872b9440d408d833e06b400e4021811a0082516c4a70956225a40cc81914b123e647c8a0c80170244005494592922d541868a46926325141878930943f30346098b0f1835284621b85f691e70fcc4794735861e2d22231cb530e6a2912102c20508c5212e4258a449403122c4ef49f1860a04724f2c6170c1a09dc13d854493870cdc15d49bd866e39ca4d0c48f072d256e312861f153d23fe2b3862f15ad220e255888291ab188c30f8bb0917b2ea45fe48a1818e30ba422c6271cc514de72b85369053154472f40b5859602d2411c5a515b1))) (q (q (ReplayFast.packedGroup 6 0x6fe22586ed037e153c2d28d13127a30cc0d4864514c2020c303863b080106fe2d28c330a9e06fc2ed8ada8bd312ac2528a868bb71cd40be85e90bb506fe619838b0a9e173c0df4515860a272a225c6ed0896153c2d28d1318660e2c64384f30c8230ac2e7839709e6153c65382771a0632b2225c0b50dda112c2a784f301c630cc1a28c750006175a225c3470dda153c2d284f301c624f4026856f016a1fcc225848b000a2464696856f060a233a0dfc93d0b4a13cc28a8961128e06fa48cc4ab1511112e22586ec8fe706cc2a4444b8a9e30cc2d2844b0b9e2b6a228c4a90ff1112e49e8c3309e618c4222848f08ae153c2d28d13018e11442258e95014d1bb63f984e90fe61bb409c89190aca02d41028e6f125a27d4184899316a22d0c5948adf05762f346e3492d827202d41028975157a2abc5618a9514ce127c15d822d056635543ae4919816a15941fa47f391a21fcc2b2856f1aca0bd448c84a312591fce37680b50aca1fcc62ac83909522aba468c0b50aca0fd4376c1dd0dda15942b78c55197e234262ac3050dda159465f88e68ddb15942b78c550dda196c2b28c55060a20942548cea98ab159405a88e7107212a432d8aae94d3243c18488ec8e4b05e45348724969333545a44b5791da0c1464b4a43948620ba5a9ca73061e276a56dc5f104e2151e77e854694c309c462a47f386121fca2fac5f515b51d8e184876293cb06ac46389e505b5292e1828a6091cf02d42b788e694730c245a945f5868a196c2e785f493eb0c245ab47d39caa0d12376c30511a1145e4fd84a713e9113e28b844e8d2300c40a9467f84ea08a22a2c38117bd00fe01d803f02a51006279869106ca31fa1f5c56f147104662d5840081fb0e0c64640e3870a2f7a05ac0b5023203f4071854f1ace131415e8d3507060faa262c56b0989146e0d9867e816b15ac05a43eb8a9e13cc0ef87191b2a34cc22a87070dfe005459882750a35085610a810a825f112422540b58ab6151407e80e3016a0b4c1f583851736104c2538c0a817712ac5cd40b581fa151408c80e30dda06d40d18e2b18921f4c05a85ab082621ca05ac6ed034606d4715854f1a2614745be844b1142182407780b5025e02ea376c54f0a42185427b84f91142116a2a2c11901c6153c2798719057a3654699838304ea116c22a851b820e0efa262c55b14990fae2ad83ea889706d426242bd83be1c641408a06823303f412780e301fa04643768e13092615142d684f30a9e0af4225851b1c9211722a2c54f1a261512376c0e3088a12343a2824f040611542798383189a18fc63a80030a9e1bb456b41159d2a045208cc0fd0232093a4dac0f9076126862d689b48cff153c2908e3b0c3b13dc27c808288f70c4452643eb8fa62932127c56f0ad6156c4a5411981c613cc319854f023216b41f58d13049d0fae08c80e30a9e13cc30e81bb0b5a344c2228c4d0a3a0e1431f83eb000618cc6b542bd89e618cc2a7851f1982190c1c583831902038208cc47b0a9e038c08c86430cfe18cc2a28e93057a292a33fc0e3023211ec28d864309e619fc749826113420baa646c4f30716038223dc0e30a9e3304319847b0a8a0d94525c1e30d2115162798633049d11ee23d8281149511ee071854f09e618cc23d411981c6153c35084f30a3a010c31989d7023239ec0df8e930a89275e265841481fb153c07185a501fa393a1e1c01107160f0c6464545928e31fa07ec0e301fa15142d2854f1a26275c655cc3f154b38ac48dc8a11a81151607e843701c601342a2891a8787153c689851d0c2a183c30483c2925f14541408ada923715bc2ad88030956246a24ec00304e612722a2c54f09e6151242ec21104ee09fc09245458c66173c23dc1e30a8903f623d892f01c62a94655804d01fa156c42e8b45861e272a42ec85d09522d1207ec54f057e03f2655c5a50a9e34b2227c44f0c35326e4d38268925f11ec552892e806f00dc088492f8ade156c49784a3123532362a785250a3e0e2c1f04c378c2e30da200c54f0a4a0e042004c3799b2147a552c0e30b4a2a9259ec54f165f353c1408708954b153c68983850d82147427c88a0953f123c6f6447b81c601342d28c33127a11ec08cc04309e618cc2a78d1318fe2df40f080e1003a38ac4508ec1023111ee31980f1088a123c23d46ed85021bb2274c0d302f2124c6c8845d09d22cf4534cf0d02a529562ad8b4e94a732345ac43598d1e2cc2071c55b0aca038c1ac8e131ce9286e1878a1c8dcb0c3c528435986b2038c3b486e4917303dc108489d946a0c4449c411399f2044a39ac49311710a9e0858e9508b5038e071834101c60d641538356807b00f40a9454381d21272070ce2b1899020e070808281c70d642e780e30c66153c0f18caa8a83149c294c45708aa0dfc4504527888e38ac450838708b913f627f84fc821b3a5408644fd8c2a13f44508456889718cc63f8149088e2a7a0e2c267038a09a2071c7350996038c2a18e1d03c21504294844b0a4d150e2a7854301c622740f08526913b3874071c0e30ec60c4c187856511a11cd61ac85cf09221cd242dc5a714d11cd62a7873503c6216a330c7450cc1216e2a38b0708e91d8e2b78a548e6b153c07881e3186d0bd62a7873481c70d6417a80e28e6b169c64d4661871a0baa1e1c3c308b50bd60ef854f0cc2) (ReplayFast.packedGroup 6 0xd1400147719cde04be184812e821b03640bc877102191a9e5ea84a5112119f606c85130586127a01cc5ab022a2b94101815b070a3a4c01c845c8c07122c2448bb48beb3b14011826c807300e46084589903e128c41043c9905612945174203912a149c10141158b560e141018cb70a4d03d6249845d01ea289408a412f825e21ac1e44533834a2c32097c305025e145e40e8111894a1fa207ac49308ae044422480f4879b13bc1e643c9825e1a02066c3850bea144c68c845a815b06e406685331a2e0e2c5f140398072229c056412f82b604ba086c179092611746b2810c864b05e40a9806d0b1217bc249867d08b90b3e2d586030f31056e0bc80d3092632a2097ce2501a602ec185812f0da2241c680820505ba39ac51686a719460de45a182b315ba264408b8679045a0c94387412f860a02ec31280d30c7a1d243a7815b059e345c10288eb0a2e0e1435f812f18910b3e71a80d301760f2428982cf06f219e442642cf9a020b3a426ca4b10770b0c16e43c9860a0f241bc8d0119b90f2605d86791652292c4848b19004a0f245a7483990f612945d34831837203341c1838b105d0bf610282fc905f2f8c16d48238a321a5a292c6030a491fd6354826f19990816680838304091fce1c18be28197037406583e087af09f413b83d689831a5c2608a0a85fb0dc406f82fd1a01080658d8201033225723bfc82f095629c235ec5a50aee30c428d83ec8c9308b42df8ce68c6b10c42af461d88622e122f4c5e91062128c41a45f588ce187435f4591907621a2066c0cd1872376430b8d9289c716d42718dde8587186416145458aee208a1c7c493071d14b631188fe83bb1fcc0ee451b89ee1512289c44712e104fe31a813e876f122457842c18a36356a0f9c62d03e508164db80da83f715cc28941d5999a16446a441ab894a2822096c0e5081502be3098e32804b00940d58d76804b00940d98d76804b07ec012812d07f20814160852d015e0752102c5750be904b60968d6501b219dc10288390176256c31e87491c6a1a9c3248c551a4a116c4b883b68d4f30bc4b881b08c930c2434043b78586370a102c0bb004a15d433b8839076e19dc4ad863d0e9238d406c849f06e230bc62481b1032a0de421085111b162d841028d6e892b2c74255885e85f701bc022402583f6009215fc4891c9500960ee80250cee359473586a701760afc3fa863d0e9238d436982fb0d7a11ae1b88d431a010bee2548b48857f036424184571cc61dfa012c02503f70afc31981df05ee0bec0fd849504e603e411141fb857e18cc0ef82f70c8e0b2c6c4846b1a121b641b782810a99009633b81dd004a04b61608649093e006409681d4804b21340f380bb110a00946b280bb12b618f43a38e2d03f629ac5598a7d1c8e2a62426c1dd12b622146b280bb0c7a1d3c1e7884d157225f463e8a82910b359441c41fb86122d1c59689c315c5009633987490e46187c3a185b70b7208140fd8ce7051a33dc145822d004921fe44784a1094a226a43ec4a109522212435c0d919e63502430c61912e20b0a426c3090d022c5c0d8837f1a0120e66278e2485c320e42528aa28107020c68482e085870b0c0418e3717c50fc62db87310eba0fc42ef483f861621f44f3481581b218ea35ec83f1152205443086bd10991926324852c83b30764715483b894221aa3f6c93f090e249a3bfc77f112e12945ed477f890e12a443f470b895220fc182882a8d4f188c3128a9a83b308ec0ec456f80da2d6a230c5a9193611822adc62111cd12ce5d584b30efd14561828a508233145408c43b7876e2e4228dc51b060a1fb228dca7b061e278a0d8c0db0362068462241d983b21a3a06dc2db05c2036c5f143eb861e29ca1dbc309023304642548918849f23c448941bf89561c2a08cc831094e20da05dc3b7037e0fac389824f0ec615ac1db855b037e228c1f58713049e02ec0d9851b02310f0e46381ab055635821dbc55b0ade0fac0df80b50a9e0edc2d28d1307862f8c468883b036630fc35348e78c46189454b48d19d1a1522353c08305bd0ede2ad856507d606fc05a8abb03ba0eda28dc2c51d190fae0df83eb0ab615ac0df80b5158e1a9c28d484b8946129c5eb483b91d20c24485451b837e146c41d83050b4a0f0c2a78d130ab615bc05a8cab11d120ee0df83050ab602d441d84a91561208e2d488228ddb326c13346a7809a146e2ad8565037e02d46b444c584f619ba1f5c3eb098a156c05a89e30aca2904184892f13fd0ede1848a54837f02d42b581bf0a3615bc42583b71aca1c12349ca13095620aa28dc413076d144e27980e2876f06fc2b5856f016a153c1db851302de1a4c5ab4513837e1a9c2b580b516921a9c2a783b709e6038c0df856b0ade212c46886ed0366144c28d48d18ad606fc35380b50e09212e05a8a688ec706cc1b846ed8ad602d43768309163e12ac43046ed894e2a2a353c1bf0a9e0edc27980e30ad602d4439844b9cde034c0bb81531a7605321dbc565037e15ac05a8abf147206fc2b58565016a077442541bf837e02d42a783b702de1a4c22588c4876f06fc468844b0a9e27942b2876311cd082e10586a71b1e0edc6cb45db891e111454288a11bcd112e59e81bf8a9e1bb42d28c33127a344c1c5844b037e176c0d48aa48bb702d4462854f0b4a344c619838b1955)) (q (ReplayFast.packedGroup 6 0x1a9e41f86a68d931e3465888ce8d731b2418883050d711b2668f830b14011afe18589d88d73122c47246a791da0c1446b469f89121afa33fc4d30bb919f601985e98bd20c140d5465f891626ba32cc4a70da118762cf852e8c2f0cac69e460d83c20d2c2f2c279041900ce17480328bc7148429185a50b01172e18583130efd15262a786e701750b6e2ce85ca80670b6c01880330a9200922d8c63f19750a3e1478c6e8abf188c32f424d80620932235c4fb1b050a3e1478b67051e11aa29cc19916a9094e144825287530ea448b4497860e2b2217ec03105f911ae144899887bf0c2446f43c386261a021dcc939095220021dacb21060e2482019c03312fd0ece4d2806516e90ebe49084ab100d0eb625087fc87570a4c1d4c4a1094e24521d3c9410952201a1d1ce2b1a810a762a7829d01750da643e86a686cb32741dc860c86c710b430e434f81f20842192cb970956227a16ec6150a021962162c6b90956128c446427f8aaa303203bc23d00ed07d61c881f48063384c01841f78abe334c1b141b389da14e20d8c427064903b62578980816f0de42a8408388ae125c3058bea80670e2c3f94031810631c4041849f006202dc0414031810631c404181b101da0b141e181dd01060b1402681b301da00cc01c81f7068a34041b28369069e037c22b87ff05ba328c1598117006209fc1d583a90aaa0e9a13fcdf91bea0ecc6c640ed810609fc04182c5166a07740d98033007203b42bb85750a9e0d14680836706ca000c06f8371052a0b74651821f0566045c1d183a9075730a460f85bf18410ea61d4846b0f2a1c3a1d4c9b316250e9e5ce84a718190e8e6fa8df7075a3632019c01500321b0c2ce803304de2c22076c1dd03ee00942ce8501074603b213fc6c904fd0d3e6c5849e858b020c33e80830ec6020c1a781dd068a0b1400180df145a336a1d2c6190eb50d3e00a80190366020c28082c501da168c03c8d14858b0d9c13fcd01010506ce04181b303620d9468041b383ba0d141d28003010606cc322827f0812127c06882c508f109fe04183ab093d06ce1d28083093e1d8c30c861703660f7c1d441b383ba020c1d281b3068a2cd406880030bc617940188c468367020c1b8876304fe10e41ef81b284ff0e9c04180d1166a09fc018c031069d0eae30b861907530ddc0d843a78106077459a8763068a0e9400185790c8a17442d8427f84fe19fa1d2c08303620e8e1b38d0083670e9c10f83a3075e06cc70183a91bfd0e8e34f83a51c020eac6fe41b3876a0e8c70441a1863a30ea092c4fb0249020e6e2849301b235dc16e81a1058a06cc041851316d106ce06c8d77036606540ee8da90906123c4ad802519ea00ac1bc8c4310d900ae31f802a907b12942548b768d7321d42528b80843b087410988b906a906de5d48dc1117a12c45e941a590e221cc5b485b910ed036e06d81a5036e311226bc43109ad1ac61a087088cc3123473983650cc112062c186b088ef120407d84768d63155c02843c794c60f1c35c86b09077227c2528be687730ee41d68dea8ee318fc27d8c2a8d93037c3b843df8522037c1ef8e3108ad172e2e586c8872f0e5c53141258b423972019c033024920de1408b0690670e741bb482f9b4200846d7460d9b0a0e846c3420b84161832358c3c70d6120ae052809907420272410cbcf17f212ec61e48158b6e19a23ffc4530ee30dfc41d47278b6e16d45e446ef8dde1c9a3adc61706ed10ae2158ba08e4f2ee460c84bb17f51bbe5d68bd117f507760ee8d768d7f2db425288668a2f145c35f458990962dec2508b868ab7129c25188828a6718d40f98b6e8a2f0e142d58d17182200ec598889500e912562678a6e88e72c9425288548357162425581aa8693208458a84a510a50c9671a87230cf2333c38d41cd81a60c920b5c12902d6073215fc893094a2f5a149c7ff094a24aa086c2930db2313206ac6210c462caa012c0d5004a20f401cc15b01aa00942398ab2804b043401280d502b600e406685e880730354086802502b600e454f85e880730094086815b0926035401c8a43095623ca0adce6f02b5043601280d5057e124c40a80d908ba0de408682e1076e2a442528832821b205408642bf87ea009406a82bf0223044452142bf892639bc0698b53057e1172012c0d506920094066838507c21b4447581b5034612a47158c491485119e41b84a515410f8635f8467018e035c1f0402581aa34e424a8d390692035405d867701b20094289867d18aa33dc1618cee892b19dc71140258c46240c012855a869303546398c14825f0d2469040d5892a04bc06680d506122c742518b3a819b03640664495861203545a884950a2d149e19b8726892b03543128495132e04bc06c867709263594596845d121a0de40cc84891885145e06a8b470a2e12a442f4517825e19f406a8b1d025e145c06a8d650eb5145e2538b46892b1254097851701b2124c6a085330026149a299c0d90926350428985330a4d145e18480d50a2e217c2548b46831703640c544958612125222cc61508b1125628b80d5092903d631d80f48a2f0c2406a812f166a1d6a097c6ef01ab0c2409786770a2d031616f80d5018a30e41c0882e85bf06e42d782df0ee2185c4b3477183720b7c58686170e71145e3b883050a2d0bae24782ea904312ac2518856903f) (q (ReplayFast.packedGroup 6 0x9dc133459b8c261912299c1910a0a15e415584e9086a076c235c0310e7a034c06a80b5072e33dc492819506f2088c624845d02020ec21cbc0b50e7a1d4c1cb874686af168c23541918b620d5c29981df0c660b2c33085af1cca20240c8880f1112212443f41919cca16bc15480b5090618e40d288430d46023433e832f0322203a299c5050ed215e21abc5b1037e084c28287690af20aa473280b5105e168c1ab832f0b3614ca417ce65105e166c4398c79109221da417c63308d520262d7846b8ba211aa3a9c8090ea50e5e1cb811c8b6300c42d8833f0bfa205624986a303be18cc27e88150e9b0a043a6481583be051c10682c9123517f6340830f171d16c62828579067e12542d88031171d16c61878680808b01c406b8387008915961bf83e310650e96715801d0b620dfc1f1839d074914a67158529020208446a98854872f1bec716830f0e7a03545b287210c2e2d6415d84b507220cbc3be846c867f00c40d542178c16182422a819306f217f20d8c2391999014e02983971e1a20ba087c1dd00af1594087811102ee034c73786531ce21654036810b103a015a087c111089604440fc810e832316dc237881503621d72087c11101a605dc06785131096043c19f868c821f212c0888e6f12b6034c0bb814d0b2a043c241863d0e9238d432985a10a0a06441bc83bd042e3972425c11101a605dc737814d0b2a043c241895b0272212c1bc8190909718f43a48e35124a144408e830512f106460c8814c88131024629481d85521a6a067c0cf181d202e14085988fd3006c40540b7816e1152346c68d1a5d0eb66ac8682849f093c01886ba8223212c088803119d20eb41858309094a24121d6c3ad10d6044642587e902220c1418484a510390446088884b83ba212c1828413171d212e20983ac892b124c24a41f183e214c241ac11d060a219408e475b8eb6209a35accdd13f5074635a81d08eff10dc45d885a8d1b090c65644678d1a0dda1d6c46709521dfa149c29309520eb2407c80f0942129444b480f97b612a4445480d901a1284252880e901b26a4254880c8eff128441a46bf8522083a330c575165d17a630f837d0916310a2e5c1d719f906fe0df85e9035506fe17481be87bf198413041eb89f631320dfc5e90b9617a40df81eb07be24020f5c5e9037e12ac67441bf8bd207ac2f48031037e23ca1f5c6bf060a0faa35fc9f70612276a0f5c305061e1dfa0b9c4ed02e6063c0f5857c8cb31afc188830511bd17a6425865910a617a242bcd050622236a42ac59d04f2348a429c2e90a55214649d8311146d21365c384a910dd212e0f38659068e31842c846598cb205f42f48a5f099e124c52b8e728cb3196c32c4665855e15d4332483f98962bea35fc6bf119117a60ee85e889c7138c4288a0e8a5b140c72d434b89fe0d2a22fc45f0a591a8e2238a84849b1a8c47b4231849a08c2230c2ad08c120f649889528207040c512435988b601141ac480186f22cc21a4c3e51b3907b613b81ec85a312a441240fd85a21a3201cc03301ba0d243ff816f007203f43ca835d0355178e130853f19f90d7606984931ca503f62798dd907061cdc32085e301f90d4e1ae82750e310d261a487ff06a618fc33547ff806603741a48dfb0ffb2c5c1878c988f2b34ac47b44db9bb2183c3354353809a16b4335835309b6000c3238580807b033c01e476392160c444ff4743968a2e4239ece25061e197a1a4c0dd006606ae1a4830f03551b9666384548d5711142478cfe8b2320f42c8469f931e280a30bc73d02390356311862114360352217c6e516bd0c76188895c81971854065845a81bb10bc14f80dd0906149418e45498706115218ec03901ba0c7401c86ab0c2d10be06e8483085e15246a380d302ee39622a4c0dd0906149606981771992194a217c0dd00723a1418ec9d70b350696245842e81bb069418e804d01ba16b41548d470a4a3a5406981771c8239c206ec1a50a92187434f40118022037423c469f8272390a07ec34b01f915260d2804d0cb1069634f831d0c3a24f41428549034a1a7c355c93d0cb310f439a411382fa03c432c849102251a7e01c861d063a185c1428549034a00cc01c831d0c2e0abc29546178b92116218ec69b0639178e320823b01c10c7630e831d127a15247428357065e14ce43988710e8621da1aec5730cc90d2e164834a863b1a6c1ae85ad04da0c7413382770446185c2d6826704f21c221aec61d06ba00e41a385491d0a172438085e30c7a079c3a7874702ba0f3c716887310e221dc63085b70a662dc43e28b868bc700cc295435d80661874688835c8a57272c18883aa88b3133c52f435d8a560d74355869f1d2a040c22c85e28d57042434fc6ab0bad19f66b882228c2f185c292424984460924085465982fa1244078810e8b37156c34f442f89122ef2091c33d0486048c10843f38b1e272413b87c9042100e6019867d00720fcc0ad86588073166c33e87631c0a18743b180330cfa00e402687f30d4e166c2a4842f06221e52217c42f02391d8e0fc867c8b371d8c182830b007219f4019859b19221fce4c482a902ee262a01cc67d0c3a112c01c479591ca129c46f478d9cde197a3b1c15b0cf910be4ec842f13bd1bf65828af715fa2c442df88b48b37232425388ce885f1bf44f5863d0b3610ba3adc4a9146d) (ReplayFast.packedGroup 6 0xd0407fc355020a03fc6cc8e0705f102de3198212816703ec29540718b9203ec0468037016a01c43298ec500a20a6c34d4071816603ec0468037165e02d40df8701020e0a1403880b70c7a1d3c3a3815d1c5a1bec08484ed02960c445108a5b152628ba0a5c957124e24fc1c882bb096a14ec197846d03961df2084c47b129502de32f83110fd901c638085af016e18f43a4874f1c6a0f3c3df85e10b66109c08485510b7616d41bc819108222e2c36188a100e22cc2084c75b0622052a05bc7010906197c0d286030b760cec27687bf05aa1cc47888e35088202da083c0b301f602340df8037165e14142d7826d1d8a099c0f68292816700dc05a80b304c6024e04980510c8902ce28280fb0fd202340598bd902ee0d6c738803f067a0e343658c48816703ec0838edd016a00dc29587010c7a1d2471a85af0a0a06542be8109030e02cc0a5c803095224ea084c1c504ee02cc149410781f6197c188829281f700dc04682a901f6077c6ba83be81f700dc04682a901f602d42e4870102121504241863d0e9238d415485af020e16c41124107855203ec2a08195035a142c2888e2b09d60de422d8105020e052c450835500a20bcc176839f08cd042615480fb0a0a04240bb865306b6034c0a6806d067a2cc42a98132821317245978873037e065438082a9016a042431e87491c6a1be43c9884c8213069430185310e22072c1978d6281f7075c0cf8224811b00dc07d8109011a08863a281d5827e078456b408d8212023407d803711ee122c05a8445091e35cc37f84a70bb620f2084c08d178e03ec01b810903aa086631984930d46084e27e8c7f03c215020eac4890c46141441e8793032a07340df4109811a23dc69581090fea17f2084c08d044603ea046c0fb03be00dc0468a07106e33f2046c505011a073404680fb102a0cfa046c0fb0c66077c16580370bfa02343198d95189205d477e899c811b17f407d80370a0a010631981df059636540698c490cfa0a440468041044d02360468def044103ee2e4810903c62f1c07d8037016a0e7424483910926382a084c0fb021213a407d803702120aac50881bf035a067c2d485f10502261c0ed834f0745042607d81090a0a0732084c0d501f600dc05a81d5178e122408481f583c60e4424986a309b1078e3b1830f0626234a084c1bf032a04220eac1d5035507661bc8c4283ab0754022c1ad0089075601b80fb09261a8c1cd80b5154a2df40eb819f0eb2089411385d3050a04dc1bc81d509120edc2e18a5283ab185c33c8e350e6211a439387be826f11544da845c81f7172409b81d501f623dc5e38487016a035431e87470df638b440882bb096a0cbc1cc8c490f2a0de40ec89250e2904de07d813683b316a40ec41d581f614143ca85af03aa01cc06981510fea1bac745864483ab035407d88f7178e121c0ea80b50c7a1d2471a871509de12a43b585fe83b320443e282bb096a16cc1978b8b0d860e644508e37003a03bc5db885c83ab03ec3ca81b38c7e38ca09bc3c3052503ee06a80b50bfa034c09b82ab0ade1cf431e87491c6a06cc07d846b0cf2075c40041b38bfa04dc15581b3047219ba0d9c5fd026e034c2b7850505ba06cc0cf81d516620b1c1968d9d025635720d9c0b501aa1cf431e87471c5a1d3c0ae82ab0b5200dc282822504da072c0eb8b310aa62dac1b585b3036610bc259864a83ab15bc0cf8b310aa6357423c825f053104de06980d5016a1cf431e87490e9e1d1c71a872302ba0f3c4cf80fb09de181433c819506f207541bc837d0a0e116c220813705aa04742718a12821318f43a48e350afa1e4c05340fb816a1cf43a9874f02ba0e5c30b811d03960c3c0fa8b5881c30e940ed82ca808b015402240a7929e283a01bc0a70212141401b40a79c2603840848505014e3a141568582814f04245e3862301c202d42828493042613f42c185a909d212243a987470df603ec0df84370d4629bc73484af02062a3c02280a70732313207dc19519ee10d438a40c981921302070ce1302121414070803781e2123c130857f0bc60e541648b7d0d56228401b40e18212076405a821304321ac45e388f70e7a2044311863d096a1b5c3a385c50b661bec197839901c21c541db837908b6115407d81e30421038631f84fb17161b0c07088a11c6d088e28287e9032a02d45e388f70e7a20443118a790c7a12d436b87150e8e17142d9863f09f62e2c37d832f01c222841cc8e36843308640df8d0b0f2908660ca86b1107a23dc2f4881084271414084857e83b30424282858283231f6c08e41098a0a04240c881d9055615d42d48219042606fc133827b0efd086624881790b360c6410c8cfc842716a4109859b19f90766282857903221ea40844191832238bc0844191832204241758261082a17241bf83870a7e2df423a4191832239bc084419180621d0a084c109032214142d780d30a2607641558a810cde084c04680ef171107662bc867d0c8904260c8881d032214140e6853300621cf40ef8633032202d428280d30c720d5c33e804104461d4c322874904ba099471a835906f219e408e830f0e42129c58e410180da0042020c1df0cfa18cc165805500820b1c0ec810c8083034c020810102122b546508e708cfb184c32381468c7300c405a8195033e06b459883790a22055c3a787528b63))))) (q (q (q (ReplayFast.packedGroup 6 0x16642d98418806b306c2508bfc8053034c289806916fa00a438e8c8f03ae14b2014c0690052055c71540299cde023409f81b70062034c22d802906f200d409d875d143e128457c8bfd167e391c5d7406981a601541c382fa805339bc046813f036e00c426480d30a260fbc09a81e705c6116c71b837916fa0384304814702fe075c0c9822b0fde067434a8ce31b9236cc38b802902ca094404880690cf6073a0a3c0d31c6e076c2948c6881c318fc070861a811b39bc018808d028d055e0eb85e50d1d051e2648505036e15e46ea819d14ba296451e8a4f08621d2a01aca5d023a293c604803481c3140c070413d800a319a029ca2b198a28ba004c1df15a9001602981dd00a6001428280f708b100160048005007f0a4c1888b8e800b141407b8009000a00fc2448838807f12a4250848710f100d62df86ac800b141401a80f70012014c0ab8b8f016a19cc3a48347000a0cf44e487c91b3204ec4064005816a19cc3a486d31c6a079c4068847033a04ec632857d0882186401f8005057e04f43948146807f02d433987471c5a12a42508879007e221a0abc87f0013014c0fc8008826705dc09940098012014c0bb80350267042c63d8e42821705dc069814d0ca6033c2898ec502163a9c19e868d027100fe0ef80d4801300d40298413007e120c004403f8a4a150401ec017024500260bb83f9082604cc30f80d3029a194c73780b50a0a19cc3a487471c6a38b401f803d02a6048c00b80ef08922cc410a840906f20cbc13c89250a12171432b8009137100f63298e6f02ee005402a806f007a390c21c8b03073615e4105403f882605dc09980b50ce61d240b8865301a639bc01f8153024603bc224821502760cbc36f85c482a701e4329403f80c205dc02a806f007e092464c828507b904ce0698e6f02ee2e0c0678123002e2cc41bc873b034a04cc2508a3f177a06743118c4282672354519819d1885048e069851302ee033c0a68d8103ae04cc2c78123027104ee71a8c6517e61a52093c31d116d014e28280f700a503ee16485ca81ef03dc2e485db0592078467e40f787be275a072c10d0db21832029ce1300a5035605a82bb096a0cbc3be855e80a703ec029849501c9023e24986a30d1602fa029c053178e188c04780fb006a02d428285830912035410c81f481ab18f43a783cf11ee041c340405383ce023c07d850501ca124c2a081d7102a15e40828195031203dc029848908e5014e351839b0a0a15e406a8035016a0b8c31e8ddd1bc61d240938e350cce14443368379026e014a07bc0fb092615040c4818d032a1a8c1cd85050af2023c05a830f02a605d409d837901ed04ee09b83c681ef124c01a80fb016a144471a873102ae04ec108820d05ce03dc22a84cf15d6139a0bac0b5006a0c3c0a9845d08ae0de410685111c6a1cc40abc80b0275054e1e483ad104e12945154105844a041422b8273041904ee187811d12ee122450e857b12bd0416112822701f209cc10840e58bfa023e07d8035016a14140698513020a13a439e808f03822f1c3118153027633dc38a80e503c615fc1cd83911b9d0396319867101ca0b6a0a9c4e911ee0c3c18984a11199023e07d810509d21cf401a80b505c6079c09f80d50c7a1d2471a8153011e15f459c408f8e7a035431e874f02ba023c4ff89f7062a13b41c886cd0a76199c0c0408f833a2654276808e82a70c3c274873d01aa18f43a386fb02a60c3c274873d06f231242208175094228640ab8a3682eb285c51581578dbe39e20a9c63d0e9238d42a5814b98ae28da09fc0d30a2618cc0ef85751b2a34cc16584ff02e904160698035016a041409f8179071e3b140a9413f978e1224311863d0e9e0f3c2828583038223dc083813b099209346ea413b8a0a0802083c30f0626235c63e88b0820b03ec01a81070e7a00d407d81070209023e0ce82d5132a26344c8813b011d041e069849302f217bc2a0845d0c2a397c0a98bed0e3a090c173410581f6034c2898035016a04fc08385110a1615f41bc84eb0bf2312431e874f079e052c0828b388297186430581df0e9a051a084c5d10b31041e07d80b5032a041c04683790a0e0354624863d08821d243a787471e220f3c37d82d50d6a00d405a81090dbe39e40824109821211a209fc035016a055c71a874f0e6218f4311846902122c9c2508b2482130c3c1a88e2912bd041e07d8035016a065404680d50c7a1d243a78e35079e152c0828995033a27fa082c30f146e259463e8a4c811b034c2898633011a077c1c382cb1b022df40a38279069503ee01a850501f6124c082803105d203640e1845c820b03ec01a850501fe06fc24986bf08aa117422388a1030e0ec407b875681ff05e40698691071d03ee70987fc816f129c3e28ba2811b077c3198c490c2a111c3a6820c80e318fc0f540359c26023401a829f1d0900de0bb8bd90ca6034c036869b04b60d2c7158b311d8a0a9c2a9838d00a2043421082ef0dd100d60468071006a00dc0bb8416812705dc32980d31ce201b412f8d4b1166163c36586fe806b03ec282803700e2024c01a81bf05d60e1c0ea403584c20e5424780f10dd600d400e81e1027d024e038808d006e024c0df829f016618cc1a0835501fe041428940b38d4602da049c037016a02cc2d78093006e01c428280fb0fd202cc05b8633011a) (ReplayFast.packedGroup 6 0x1c6408680a7198a02bc63e8b22821b16ac1c28cb707c206d47158c490bf9032e01a84a1000a018e3f88c50806b001425480350196018c7378b68819739bc44f40638b5631641c283e101a632dc0da8b30806b030401a80630c6615cc27981df080205246998bdf06de31245b440c1800a317a057c99b061e25aa029c0c10862040c25080af0f7a122c51985d500a502be253810301960434057811b153e2e7a08dc48b016a39fc3a7811b079e18d2057c10d091602d421887010c7a1d3c1e785dd023616d4057411b816a10c43a783cf0bc20a142ee85b3021a128443f8bf706b609e4286410d891602d425484a1086219cc662874f079e17840868a9f0b11043630f848b0ce61d1c71683f70ea2058c1a684b3135a1f5c2e284d7051a0562065c4a117fa1284081806317de10c42ac85bb0bba1cc436384a7094231645c0869d070a032c2d580bd0a460f040ca82d915f1018e25084310eaa06dc0318bee82070a8c6bf87188183275c00280c10c66077c165836902462de2060c43101822efc5e28bc309163312060c5d50e26128421886e117d212d473385bb17c102ce34482330a3902be2508bf080c716ec03140378b56053a009c38107122df2004c18d0c661d3417b4005800a036473b8005806e141400981cd002602bc2d48005001200dc0868413105a141408180e4815f00140048037021a297441688d90a0a160c52c80af149e12ac0598a1480270014004810d11b200dc28281c112d2066400980c1140a0a1c274811a818307e401b4013800a002408688d912d2066428281c1006e20b40608a05050e12ac50a801302370ac4079410d806e046c27480050012030408d8505006e0734086411b800a002406088c3094a2bd2081c493086e150472782c9151e15fc31986868167124c11080b281cb12ac41e40138926169c21b8e690a82040c7278013002e0b2404480e50afd04360cd850503820ac414780f38aae046a060c0370012044c22c80378012001401b80c10ad22362060c009018200dc086800900da03ca086c037000a00242b483a681e714142ab4037806e03cc00488f7000a1ef2079c0370012030647b80050181024e460830d133100de01b800901e601b60bb83d9026500de086806d006e04c4004800511ba296451e84310bc2129c3988a151c6a00ac3fa8d450e2900de002806d0a0a00240868a5911b229740578a4f0262024c2c18036826300140368b988183128457a406d801201b447b810d01e61414253883d0b5e1fd476e84810c8901b608680f302ee194c7388bd900da04c471580c10d9504c60698009000a141422d85830522024421c8d4b1b6e0b5c6e9410d800a002408688d912d2066451e8505038229745cc8e6f144612d42c184cd1ba904360028505001207040cd810d05620a3c08dc5831b990436086858f067a046c137835a82370cf41f9410d801203cc069865302ee3932079c00518b503be2e38dcb0b1502be2b186270b7605cc39985df03fa07c2046c4fb072a0f8c1bf837680ab16dc326856112e5011615780310c6619840ef86650aea0114165805480d305dc06740458aea0efa014c4b5105100260048029011e0014004802909d20b12014c009000a00a4046804509261a8c5be854100d203ec0eb819f0a0a20542e98c2d0e2615e41cd8e0d1c2e089c0378d41015e03e410b8dbd08ca2f2a046c005001200a428281cd058900a6004800501de14146fd80f3092615040eb808d0d46031c01887130af204140ca8189031a043411480f9026e08441bc832f0a22271c38786a5065e0a041a18599026230b41f680291b7e1264707410d892615040eb850501e615e4082818d032a1c4c07d86a3050a09cc13a820d023611542678c2d06f2386436e882081e7124c2a080fb102903be00280e100110236249845d0c7635046fd80310a0a03842a088150e2615e40eb8105041a06540c4832f138e09cc11488a7011a174c6168db11bca092c6f940e19bf60b12060c23b0b1d015602a81c70db2006c69940af81ae22845be81d70f0a089a050c4470ac9024670d842b182d01be0cf815680d3067c3ac403d80ea103a004c0050012316a01dcd1d186900be2ad8590803f01a46064009801204f4008c0d300e605442d786450fbe02bc3238804801300c428280110ca6007c004803d0de90026069801f0a260044329806f16fa00140f382e3068e0c5c36780f3197e39bc09a8505099206dc09180a101de00242bc87131baa00bc6dc401f8022194c00f803b02a5007e00880d302ee0534329800503ce0b8c1a383170d9e03cc65f8e6f026a141403c8f0b003e312436584c9036e2c0c2bc87131baa36e416b80c080d312845f740118022001409e8091094201a2048ce6f139a04fc13f40699cde15842aa8bf9027e2fba014caf91462320c5fa40118022001464589ba802304f429b8005027a00a403484490c32182c01880d30a2639bc282809108ba00440eb8c94812306dc30c86150c22182c0ca83791602144410680350e1e0cbc716864f0e9a1d52008c6f5002238aa046c4490c321854308860b041e2c040c4880b041901a601881951cde132406985130a0a116c71b83790306083c0db8511002e075c0c4870f1c5a00d4034808d0eaa106450f864f136612841998b3e811b2df43198c7f021a087c054406980e2)) (q (ReplayFast.packedGroup 6 0x26142538b92815f0014008886c802701842bc871301020e441ce8e088023004c00481cd0021004e0088815001200442498541033e075c0028e6500c2118c2bc82270e5a01bc6a080f904220cbc41d8e7509121f2a008c0110025020673a8c1e80230044004407d80e616bc154808106b5018639f8bc2805f1c7c6024013800a0da2004c005005e004c05780090922018406a89f915ca00e2030c0b7001300bc00484e9015e004c0d58009000a02bc009806101aa0134057801300c2002400280d5005e10dc0814009802602bc030807d020e2f1c31180b5005e12243e8874f079e0024498842d0bc238a414480ff09561fea047c813061e2bca004c0af0026018400280d5005e124c02983e10a821a8c2c082c903c20022030c02f00c2004c04785770b4a013461f80cb0ffe06d4072408f80c200bc04784e9000a004c05780a791f212ac4e9408f80c2023c0174061805e018405380f1804203fa053c061002600bc05381bf036a068c072c493154a38ac2a440a780c200bc032c493022901860308dfb005d01860028013015e1cfc24489d300c212ac47c4061802602d400280af0e7e00bc24988150d4639d42bc839b0722382a01ac825094a28a2009c013005e03fc01780f700260086069838519ad004e05780f7004200bc65e8065006a12444fc80e5127a03c42d582cf0d420e240098cfd03c214fc0ff403580ca03dc0538021015e32f407280af004203dc01a8819051e0ac403284f30b560e141678bdf032a3a4c76e854f020a109c2f0873102e2095c1288061045603ec2074105825a0d92032c021015e00bc07b8cbd00ca041421b80e4820b03dc01080af00ca040c41e84ab1979040e2d283c5137e34a2032c03510320a3c1588cbd0b02014c03d883d075e01942b68da681f704241f640f7804200bc07b8113005e008422c80f7800a2512070c48d1bd9032e2bb86bd0b9a216a010c02f0042124c08a80e08043008405bc0fb15ad00860178dfb0042001444f802f011e02da010c005005e227c0108815016d00860178005015e124c61289c116aa0a2c44f8bc3183e1c4c2bc8391004202de2558b968043079c17186a30a820e6c0eb8df11bb6041410d8c230312366c6d58de102c20082057c413005d018e64284d30f1d011631e874f079e07da017c9d7015e018c02280f7005e032c05b40f78912274432f40cb800a22740538851000a227405380cb016a18f43a386fb01ee0c4451f8a191526289a07bc005113a029c06580b50c7a1d1c37d892312862a4c49540b7927e0c4451d4045808a02bc00280630e3e00bc05b8698808b040c3b380f700c6001408180af180e02d40228bb317fe122433987470df604c2081c063015e00bc0028c030206172460c8103181602d45dc84890d061d1c37d8a9317b5041e34f830f0e5501f609383131801018e4eb806280db2cdc1878a2880c702bc03e806d009a018c01f406d800a018c057806d01ab07bc189831113f901b603e806d07720c44168406380fa018c3b380af016f15dc02680530e85018e0578005016e128403140b780fa001465f836880fb00bc057807d016a122c3f1863d0e9e0f3c083869f094e02dc5098311123d02de085880e80a7014c27c80e280fb02bc05a848b005e1f8c31e87471c5a01f431981df01aa15cc2798719020610042d9846917be02da06ac1df016a122c3f1863d0e8e38b40028c27178203542218be480fb00bc057807d021a04ca03ec02f015e04cc05a848b0fc618f43a386fb1c5a1d2436384a7026a16ac377811b026e047452d807d149904d609a8b9a826f16ac1c283e1023632dc0ca81b500a62cc405e821d05b20cf437e8b0a826b2dcc5d18a9316fd04ce05a848b0fc618f43a386fb000a309c60e8bc115262f92053c633186615c40538132815f02bc0178c17000a30140268c5a826718cc6198571127a10040218206824718a45878d6d15c102be002802f19a231640268c5e814f077c20040538a362284360402f805e079c0298311014e23dc01f810b1931029e017805306220c4c0f384a1007e3264085881281270f8401c4053805e079c02988f703ce316c0858c6680a700bc25081e718b2319c518810b15e900d60498968805f00d4017805311ed00be01a8005014e00bc09180af0e3d048e717802f800a00d4053802f0e3e043608687fc805f048c08180a7006a04cc3ff802f036a054a099c0cb0b5604541c283e10236120c65b81b50fa238ac3a78c4902ba20e415f81f31111048e0538035000a2ecc0998b03000a048c721886c8247077c31982cb000a048c1b44133800a301c31184890fa21d1c37d8bff02632a4c5ea40a7806a00146028131014e02be15e85c8814f001460285d5014e18cc2b984f30e320d4c0ef8d330e0e068c0da851b015e2da2053cc1b169626ec0028c05181a15642dd8ccb0e5e38b40534131806a00146028c5b18ce034c03485ab070a32dc598411b89ea0e141f08cb7036a38ac59885651141032e31186211769029e5dd8c1b0c5206dc6be878f0b661c6460640358baa001401a84a1094e24d405a848b014e20f40f78a9f178e188c31e874f079e041c48240a7806a014e1d4810b052500d60298035014e03dc54f8e6f0e8502be0698e2b1a2e2cc422b8b7d089d029e0658035091602d425384310ea61d3c1e785dd0b66) (q (ReplayFast.packedGroup 6 0x1fe0ee807f12a9037607480e3147a00140878a3501ce03740d786c881cf03a451e8005021e039c51a40ef89da16ec3ae875f0ec238d40c783cf0aa21adc1d085dc81d3001436840e78016038e51e8b8f000a03443e08a35019e112a011c3370045035600286c8811b1114046807081a3001408786d0819700141818ad280d72d9c0358031013a2552061c00515fe032c57f8031000a030a065c8f506162992061c9ed060a2992052c3b31101027e0028aaa8117022c4bd40958b6e247203dc3031461003603d800d0a790226686851e80f7169403d8577011202542f8828102750256152807b899e01ec0068f3080f7022457783e90b4a01ec2f385ed013d01ee2d284d501120254026807b15de0fa42d2851f1dba127432240958542013404485a50129027e2f885f3052a16942f8860f000601340658543012a01ea04dc4a51155025e08e85bf14b9025609d82790dd90226026843715de169404486450fbe18443078613000e04bc69f8094811310dc57785a50c8a0ca40038c23012e17da006c17d001a15dc044857115de169404d85ed0bce001447581e503721a1412283450505026e0068577011203e4044800d009a27142b885771dba14642eb882b06da1272006c5a5001a137c727400d8b4a003426e8e4e801b2bbc2d28a6f09c203542d28645013e0a0400685f08113026c018817d006600140bc80af011233a204dc17d014a169404d8e4e816b189c3168bd2815313dc29140a5886e00e421b81790589028e00288f2813f169421b813a813b0c1c057409b8aee03da04cc01f072224a204bc4370a32271467d40958b4e0f12045c0b5158100b62db85af0059022625581dd019a0ed2043c2af072501fe00286a6803301fc349806b0032291403f80050d4e1fcc225407f80fe291400cc01900d501fe03f8cdf147501fe01083c880db01d4608406b800a1c1202bc3911101012e11682b9020900de51e806d128100b6277807307b6109c077401180222ac2011c22d0045009e0028057107d008e2db831f0bd605a42fc876508dd00660028056802316dc33f83fa801719ac003c6110c0e183c3098007035e04bc3238858800f183c071863f00120fbc2d68247000e09dc00882590a32097c13c827b05fe10441e88e61084e11fc07386c5013201ac04b807f0156108c01684c30015004600380091d821bcc309860f0c0e18442d6812f070217d40358089002209b472880e88023190431f82770116012c1238d7b080e096c00180a5012e07a40088281015500462d985d9013e17cc499811f11f5001e30787390c7e00242d6800704d6165c0138d7b004603a2003c60f0c0e18fc00485ad0a32001c13482ff082217b413a8e6108fe02ac04e827100d60254139808b0a9a019c29a831b0469001e28c800907de091c0088019135611fc71f8003013201ac04a80a301520a0413e8361083a001c04586f70b0e074200cc63f0a3216b400c4011801216b412380110c7e146400cc40b1cc23b144154011984626ac23f800300d6025404b808701460a040aa809b015609f42c3841f0022022a004c073006e00ac03985ad0032002434b840d0702030c0a887f501fe04ac75a40c38032002434b8381018604d2037c0051b3d006606882de8013006403985ad00122bb471e8003009d00660bc806f00e6006428d838109ee35246ec8e6106e606bc23f813f052a04f209fc1790c82181c23c8e3f08ee0934054413d887e208c3fa413581fe1fd200fc01f000a0b0409a8031129904d600f813516b904ee21a8d310c8904de08b89ce803f2fbc00f84a51149007e0fc801e820718ac0814135800a125a057c005015d04ce0028908826318a42db8c62825f148c321861a825b00141fa41278622276a08dc3030616288a089c929060a232a086c00507d6288c6618a9c8217180408585bd033625a2085c9490b7a2702084c9890f220aa40d787f30341033e54f83e1070a05dc06780d3166205340d185950e19041e0dc8032820b0cdc2f541039b8e0cdc38140ff8376069c00e40fb800a231207cc1b901ef001447540d587ce25b41ba40cb8aee169423f8e950a4503060028110816f09bc12285cd0b3a17c2057c0af155502d60ce819913d200c447740af89422adc252815b1081029e27d8108811f067415b822d0b821c3c38b86a502ca04bc18f406d86062ada017c3850f31004602580ae801309e41398268800b384c002802f0022029c04780090926080c03684a31079029e209802e80df05dc2d680a6805f0044017806f11ed02be0c28c6a814f01cc0a7408f81aa2512017c02f0012020614f869a80df1284036c08f1a4d018622a8383114101062d684f9034e148a01fc6150e6e38aa017c011007e316a008c0b700120044155802f008206bc2a286a9007101060048011005e02d4002804100c21cb424485a9055619cc3a38e2d0df601b46448a930b662ba4040404180221ac4004402f80220024009802f00220014274883a805f03040088009002701342a24011801200440d780930012004c00885ad035e124c03286e50716039403785ef0589004e0048011035e0f8401c8c668023004c00480111cca073400280a7000a0c92009c011000a004c60184a71729004e0088009015e10e4002881d00c200bc1b180130c6601040ef854f06ae1cb40028629096a) (ReplayFast.packedGroup 6 0x2fd4142809d0bbd02560838af90eba032c04a8bf50b42027404fc13d013d004e0098a3082170de406584271c7a32e42ee800f17ea16cc191801e813b16cc2dd809c820f355c082c10501f303e4071403f892600fa082c00502222aac07c8a31020a0c0c49a8e6518b504160828111020e2f9c4d882c501f228c40ce8aab0196158462d810b17ea16843428af9066e1c4400f85a1092609042a0410b833a18ac3028e3507e1041e07c8111012604440838b81021601945ee410b82223162083c11109562232082c10502222fe2082c11101f2024c32d8c5a81f303e4079c03101e503e60ee8005006201ec68340f380f624d2062c027021502be11c8d0f045d001e00386550005017603d805c81170a8c34d401383ba001401885d5048e0ac414780f3011602bc0098539122102be0188959033230a2009c0310baa077412382b10b06155c00283350fa637a2001c003002603da003c0030aee03e400380c50aee000c07b40078072001c2bb8003001a01ec07b80af122201344d086631caa04fc142822b066223f2003c007009a0caa003c57700060d7c07b4003965e041433580070005041608283d309b6013428c8d4d0285041613d804d00161182001c2ad0c7e0fa40268003134e021207ac761079e33b2054c383015101262238048809f013c11b40e7809e059a030c57f001a160201fc03f00c2115a060cab7090a2a7204ec983003d01ee03d81dd00f6079c06c80c1013a0c2c1838b4b094e2c840c582fd1881030600280f480f70274073830b060e01ec502409d813a079c08d80f6813b02740578e6b1c8a030204ec10503ce02bc00280d10626027453f813314ee0134254812e820b077408d409d83ce0014089810503ba027407380af094e12a432c80cf10350416089856d03ce001407b80af020a0c4c083861f14ee25bc218848b05122752089c1e7000a044c0ee802701ce27a2089c1e70266034405740e783ce039c169807b80f6046c181830b02261294416411382360c0c0fc81128237046c00281f900f604842528840824307e40028311094a206a08dc07b03ce128404e411380f6128406e409d800a035455b407b82260c2c04e81dd00f5044e002809d15560c440ee89dc813b00140898a7506260272089c30b060e2cfa080c00506220c1447140cb820224dc0028aad01960c0c51940cb820224dc0ee80ca82032ff40188a33000a31b2065c307168102de01388ee812701ec49a4087800a357a03dc00500f62aaa03ac019019601fa02fc05f0236044a02fc005024e238202ec7f9100e0c143fb405b915a22ac2db88ae80b31a5c69f8a0a809f001402c804f02020c3c189879d00621dda02cc1010612013e02781490241013e090800500b6001402781010062024c0a781af036a0484080805f00b201745998577010e32fc05b80751b4a368c71e829c809f04840808005021e04ec02787af00b6128c25087ad00ca1ec2027c0050242013c02dc1dd00b5013e0808305009e05340028121021e04ec0188093036a068c08087d10916039406e4093812604020a6c1010c3e18940a6405b8202016c18583050ee9016e3bb8101000a0c443ce404f8242013c02d814983ba0014080810f02921eca02dc1dd00b600145998101029f1e8c18287b680b71d2400286d300b61f1c00680c309421f0a02dc1dd0796016c3ce85fb0f4d013e0908005009d04ee3d981010276052618287a0827704040188148809f0404087804f048e1d240a786f1027619120a7c101021e1c8c02f805d084a327c1a687e7020e05bc09a404f8202043c3a4872300be017402784250fce1c8c02e8c9f069a017c21281550b5607740a78195096e1e9c3c383030f75053e0b88101029e054c3c54155820200e40ca872300ba017c212879b02e2053e02c805d04a9013e080810f0e9205c402787b50fca1e5c4f88101006200cc3c08195029d013e02d84bd0202043c02786f10c89054e182878882930c2c3bd404f8202043c3a4817100b2017412a8195029204043ea804f0071052608084a3005600e43e7413b8c7e052409d414f80b2017412941218202001409087ab0f3e0c2c01887788243040400283050f55040608081210f9a053c3d28031013a1e0a0a7c12106021f320a6c0050f75052602f80590de605340a48c76829b01cc0a682791a610536379805f00ba2ec468d41499d663a2a09dcec10de50486090876f094a1f72090c121097209cc20d81218fc212843ee4101800a1ee207fc6150892111c090834902020072068c005021e041430f81111cde034401883711a0204ec0ca81d881a3001408780d10942038a051ce6f091a39cc31d8745014637b41c18149018e01de2d680ff00ee00720a4c0a3000a12346f68e7318ea052433540a3814616bc739814d077a0ff419481b30145053600280a31c660526320881e8147379c06c80a30946038a07dc12d01f6291a0a3c1af01ed048600d85a30a0608f41f28120827f2444403816d128103b62b3845f17a5035e076800e80db101421c4021840600843518517070a16ac06b806c824f00140938a9c827b0cdc65a413b800a388209ac00510ad04be0028ce88257001435d40fb800a1d02043c577010d02d631080b4804f009c07d4105800a093a073c005195d006600c8a5881c70014201407f92aa01fc48780051c3d)))) (q (q (ReplayFast.packedGroup 6 0x7c08a804301c21234739800306f200242aa854b094a1c3c079808b010e050406b864901aa03d2021c043003e0184001855501b6035621a80248087007c03080030aaa035400484a5010e049c02140d580e603d2030c061022902fe032801f022a000c05f848d1ce60de400484a5010e035406bc555022a035c02140db801212940438127024600e205fc003003e02fc00484a50072002425285550976010c06ac3bb01e902fe039808680af04842728121003e04542d78009094a022c04380d501ea003405f80010efe028c04a828100ae0ccc32840d580121294043801f00ca1acc00180ef0a4e0346002803480cb0454068806180a6019403040d183f601ec03980f8813f0adc15a809e810b01ec06840019c4e0ab42d48709117e0ab406a80810e120024265843b1c663b0404289ab1d8a000206ac7090b52191c32240458602027a012c005004a0352019c16f003d009601980db00f60c0402280310239000e00180248037000c00d409d8006027202dc00300b5030600180c080eb000c03a40ed800603b2052c003014901ae001806a812f000c04b4037800600da04cc0030131015e0018056824f000c23e401f8006007a01dc0030075048600182c48123000c048411b800630b208cc00318b9045e0018c66822b000c62d411380061db2088c003179d043e0018a228217000c573410780062a32082c0031429040e0018b748203000c59040fd80062e8207dc003171903e6001880681ef000c44c40f5800622b2079c003102d039600189f281c7000c4f440db80062d8a06ac003159d03460018940819f000c4ac40cb800626ea064c003182d02ee0018ab68173000c5d240b180062f4a057c0031835027e0018a6c8137000c52e40958006218a045c003109d022600188fc810f000c457407180062482033c0031349018e001896880a3000c41640458006254201cc003110100d600188408067000c004809b03f2000c0498c12805718dc07e4003800a000a013c1cd1bf5009662f802508262d52012c347026600c407d401d8946002200dc8410c5e2202008c01b01c9000e0158003004e00442bb800d00a6013408c40118056019c028802700060074019803503f608243a78747079e38b4008811d060a2acc5688acd00c62b12008c035004e000c0fd8ca5070a00ac03380510b5600740088305003201140a54011806600d4013800303f600941c2802b00ce014400e85ab00222ad4067870a802308243a38e2d0e9e0f3c6528045002200e2033c027006a01940014051804e00d40018483022900e628a8aca806b000c0138039034606d4072802b0006009c01c81af0232112c3fe401d804e187405d4003806a00ac07b81350c3e01ec01980bb0c7a1d3c3a383cf1c5a20d4001807f197211bc2dc8431065e0a147cf80d4800700ac41a8035026a187c05d863d0e8e38b43a7815d00f6009c001800d009a035400e80870b7e211474c82e508a100762d284f3127a15c46198e930672022461b8e95003a01440c3806700be2b642a340678672268a01ac02b01ee104c35c40338c3a009a015c03100f6009c01981a9037a081406680e50755009e08880d3004e0344088849319ca07343924027804e04b40188132804f043c013802b060a0b82013c1dd0116009a015c10f03ba31440ee8067021e27843128a4500e21f443a783cf0ad6292401a817b059a04740158a0d085a0f5201ac1dd021e00d2039c4a5001101c6245841301b9019e03381dd055e01c40ee810f00e6019c4f0865b12c6292406e84350176047433987490da612a46e38825027227ba049c4a1001101ce4cf81dd00ce0abc038810f149202ec08e87090cc20cbc3b98a4080e3122c74280dc80cf0774013404381de1e3a011c2b90045004e07a87ea80130024082800501f2032c0098043197e05dc554806701760b345534067821e18745514043860a004c0188105197e28bc002810f1452032c0ad8031020a03743c68431198a324c0fd8a2a802701ec08081dd119900260048c6701e604140fc80e2801304140048bf9002601345f3401380262cfc0028aab06020c1c51880311269004e065810715f200145558337057200245fc85a7020a10d471c8bf509de004c4d88dc70daa0774518819d0a1d004e2d3864500e6050c1568085098a019c23f8d4e8013004c5f385ab0d0a032c0158bf50b6e04140098be7001226c457c800502062aaa009c013020e2be2009c0430e46032c082801317ea126c4d8802d8ac200b2009c0430da638d406581050ac201c44d880130a220de46808a3118ca001407180bd155604dc2fd40138a0a06540ce801280e304140388195036101c608280730b42142c27580ae808715840658105008601c40168d490d2e2fd41f18e5107fd01c608380f315f228c415b89b101960014555802300562fd2021c10715f2032c1bc80950456010c4d88071146200c449a81990cba338465940718d2a1c3c00286a50fb22aaa021c09504561cc4085810715f2032c082802d14162fd41f18593047a027c2dd801f00861aa406d80930552038a021c10514160f8c728807306f2032c0ca80431aba144438786a500e22aac15c8337052e0c9c518811701920542038c63300e202c405c8150813f032c0838af90eba027a04ac3790e62032c0828095136201cc2d7802d04d2) (ReplayFast.packedGroup 5 0x19a02ac05703ba3a4c1cd80290b0200de029807b005b007c024858100ae026402c843d1c1100a601b841303ba007c001805700f601d402f802d019e026401440378086007c0ee8001018a000c27680570a161c3c03d805f006e38b40678413005a270c00d80550111017665f801a80b7015400d404581ca042c002804480b301fc21680708027004c00d40579cde006a025c02501c6018c04d80e5012e012a027c0df0159011e0238027022d011e01385368027016c02a81f9008e09e400486410d5e351c001800504e619bc02c80a3094613bc02b81070206040405c804f0ebe004c2218cf100e200c40054059808e09e4139866f0c821abc00484a301f9011e02a8047088217ba023c05503f2028c00486410d5e351c001804701d60acc16380ed09ca016402dc99f0049016627781c90ebe128c02b404780aa07e405180090c821abc6a38003045608fc01284ef09ca011c0af87610946040c05c813101f9015e05c804f02021fac08340478b1a011c02740558a6e045a028c4a1015d013e07e85b701710136026801a809315642ae807e8087007c2aa80028073046405784b1016100de00280b6806b1404050402189260082016c005006d004600a801080330e0c024400b80160064004809301ba006c4cf84a3020a10dc02c400b8012128c005810503660092005c09b0016000c00d84a3005a0412005c00b003a041200dc12100120454249804f0042000c0218057094a00e40458443000a00d415c801b0ac20bd407a401b804a000c02b801b006a04541e6837919ae0364028805d028a0c040798e650129013e0218057022a168421a805b02fe002425280f50116021c0938065000615840688057094a00e431481130b0a045426889bd066e1d7436987d905e208ac08f809d0cd2109c21984290e6a013c63586e30129010e72b83bb0086045402a803107ae124c06680d90b06020a02ac07300a9016e249854080ab014407a80650006158401284ef00ae00e4089864107de0454268808700b601541bd80610e1e142c0ce8e3301e501863148e2d028204c4325871b097e05aa02ac6290ac213bc28485c700aa1c3c2198e2d0262192c073812880af010c08a863b091a1d142228e730c6204843518057018e1b6a02bc115024200242528057000639cc1bc8043011601840928025011a028c04a80f3011e19dc028408d822a010c0908009094a022c0308125004a015c0018e7306f218ec05e81dd00a20adc22680f31c66000402d867480c304540908009094a123435180431ce61d141f68e3d011a1dc401a82c300a21cd4180809480af045473983850241010e09080bf00ae)) (q (ReplayFast.packedGroup 4 0x40078015001637ec037401581a601ec0238031093e0d7443083a8801f006c00082d3004e01ba001c0450003104c00480510012000425084a5010203da000c005001e015c00480390002000c25080c90176032c01189bd094600943ae80fb0da61f6411580a6801f002402d84a10185000600180010b4e003c2ba85cf098d003e04980848003001400d80010895000e001805d0051000e209805b0052007c007802509e2077402b80b50ba6046c00a80190006010c2bc8d79000a18dc00d807d01a601a40258dbb013e0b5c2568dd7088208c200cc11b0ba6015c1c2805307c216ac65b821f035e06d459880ab01a62284002802b007900560148015000a042400c4015801e104c08d85d30872024402185791c29003e00a801f00ae0e6c297859f0b4216740018043082615e421c80911c120e4401d810302220df400740198896006a00ac501005a397401b802d0a02124c02b803500920064021844706ee005400f859d0b4601b4048857900f236b47048653005d012602b839c806f111c736801a805b0d9c223847107c6045a014c029005a00042d680570b0202cc01b402d80520134016402f87220292016c029003e077402b858100920154373802f0ba6046c6eb802d0d1208cc290402d803e01242c08057005a38341c8810f032e) (q (ReplayFast.packedGroup 3 0x4001801d0201000e00080150016015c00182b70012001c0864009800a0004007800d00d5001e00d86290666009400a800f00f611bc3ae86d30642002425d84a3093201c45a68032800700540098002800b00540078831002a003c00380150036002c000801900ae10e4048801f001204642648e1103a60c0400280c0803f006400780150b5a007c054802308a601044504023812210e4004801b002a002c02b81190992374416b8db4803f000400a8147001d00660008015001e006400a8831001d006e00a800f0002006c027812a8033051c1f04015802a002400d84a1001e000407880e8802b0bf400d400f8036) (ReplayFast.packedGroup 1 0xf002a20c400280150002006400180ff0bdd000e00c800f002a000427a8737000a004401f801700ed000600780050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33847 : (runProg 6 (evenMask 217) (s33847,get4 s33847 0) p33847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h87 h94 h100 h106 h109 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33847 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z983,Z5348,Z983,Z983⟩,⟨Z1954,Z5839,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z7808,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5027 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5441 u124 124),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2241,Z6100,Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u76 Z581 76),Z5116,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1395 28),(R Z5576 u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u121 Z2550 121),Z6416,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩,⟨⟨(R u1 Z814 1),Z5224,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5730 u109 109) u124 124),Z1744,Z1744⟩,⟨(R (R Z2717 u100 100) u124 124),Z6807,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z4175⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4944 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1015,Z5387,Z1015,Z1015⟩,⟨(R u7 Z1995 7),(R Z5858 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z387,Z5047,Z387,Z387⟩,⟨(R u87 Z1212 87),(R Z5481 u109 109),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6188,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3472⟩,⟨⟨Z620,(R Z5146 u124 124),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5606 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2610 u122 122),Z6484,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3801⟩,⟨⟨Z892,Z5278,Z892,Z892⟩,⟨(R u36 Z1819 36),(R Z5750 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2806 126),Z6879,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4964 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1062 87),Z5403,(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R Z466 u12 12) u42 42),(R Z5071 u124 124),(R (R Z466 u12 12) u42 42),(R (R Z466 u12 12) u42 42)⟩,⟨(R u121 Z1268 121),(R Z5497 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2423,Z6260,Z2423,Z2423⟩,Z3547⟩,⟨⟨Z663,(R Z5176 u124 124),Z663,Z663⟩,⟨(R u87 Z1584 87),(R (R Z5631 u109 109) u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2658,Z6588,Z2658,Z2658⟩,Z3839⟩,⟨⟨Z912,(R Z5301 u124 124),Z912,Z912⟩,⟨(R u36 Z1835 36),Z5804,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2837,Z7440,Z2837,Z2837⟩,(R Z4389 u109 109)⟩⟩,⟨⟨⟨Z247,Z4988,Z247,Z247⟩,⟨Z1114,Z5420,Z1114,Z1114⟩,⟨Z2194,Z6028,Z2194,Z2194⟩,Z3325⟩,⟨⟨(R u106 Z486 106),Z5093,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5516,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6328,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3614⟩,⟨⟨(R u7 Z720 7),(R Z5200 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5647,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u36 Z2678 36),Z6656,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3884⟩,⟨⟨Z958,Z5321,Z958,Z958⟩,⟨Z1897,(R Z5823 u109 109),Z1897,Z1897⟩,⟨(R (R Z2904 u54 54) u64 64),Z7671,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4923,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z988 28),(R Z5365 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1969,Z5843,Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z7825,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5032 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1195,Z5457,Z1195,Z1195⟩,⟨(R u36 Z2250 36),Z6120,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3413⟩,⟨⟨(R u76 Z590 76),Z5121,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1401 28),(R Z5580 u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6432,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u65 Z843 65),Z5231,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5734,Z1757,Z1757⟩,⟨Z2738,Z6834,Z2738,Z2738⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4948,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1021 u92 92),(R Z5391 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2036 36),(R (R Z5862 u124 124) u127 127),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z404 1),Z5051,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1219,(R Z5485 u109 109),Z1219,Z1219⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6208,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3503⟩,⟨⟨Z625,(R Z5163 u124 124),Z625,Z625⟩,⟨(R Z1495 u94 94),Z5619,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2619,Z6504,Z2619,Z2619⟩,Z3821⟩,⟨⟨Z899,(R Z5285 u109 109),Z899,Z899⟩,⟨(R u36 Z1823 36),(R Z5790 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2813 126),Z7015,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4313⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5407 u127 127),Z1077,Z1077⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5976,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3231⟩,⟨⟨Z472,Z5077,Z472,Z472⟩,⟨(R u121 Z1276 121),(R Z5501 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6276,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3566⟩,⟨⟨Z689,(R Z5181 u124 124),Z689,Z689⟩,⟨(R u28 Z1611 28),Z5635,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2663,Z6604,Z2663,Z2663⟩,Z3859⟩,⟨⟨Z916,(R Z5306 u127 127),Z916,Z916⟩,⟨(R u36 Z1839 36),(R Z5810 u127 127),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2851 u23 23),Z7498,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z4453⟩⟩,⟨⟨⟨Z269,(R Z5004 u109 109),Z269,Z269⟩,⟨(R Z1126 u94 94),Z5426,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2210,Z6044,Z2210,Z2210⟩,Z3335⟩,⟨⟨(R Z517 u12 12),Z5097,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1349 28),(R Z5520 u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6344,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3645⟩,⟨⟨Z758,(R Z5206 u124 124),Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5651 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2682 36),Z6672,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4095⟩,⟨⟨Z971,(R Z5325 u124 124),Z971,Z971⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R Z5827 u109 109) u127 127),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨Z2914,Z7703,Z2914,Z2914⟩,Z4693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4932,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5369,Z999,Z999⟩,⟨(R Z1976 u110 110),Z5847,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2959 121),Z7843,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5036,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,(R Z5473 u109 109),Z1202,Z1202⟩,⟨(R u76 Z2275 76),Z6148,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3425⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5125 u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1409 28),(R Z5585 u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6448,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u65 Z856 65),Z5240,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1773 36),Z5738,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4955,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u23 23),(R (R Z5395 u109 109) u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u36 Z2047 36),(R Z5866 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z421 65),Z5057,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u72 72),Z5489,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2402,Z6224,Z2402,Z2402⟩,Z3521⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5168 u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1554,(R Z5623 u124 124),Z1554,Z1554⟩,⟨Z2626,Z6520,Z2626,Z2626⟩,Z3827⟩,⟨⟨Z904,(R (R Z5290 u109 109) u124 124),Z904,Z904⟩,⟨(R u36 Z1827 36),(R (R Z5795 u109 109) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2821,Z7036,Z2821,Z2821⟩,Z4343⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4978 u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5411 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u106 Z2171 106),Z5996,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z478 76),Z5082,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1282,(R Z5505 u127 127),Z1282,Z1282⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,Z3589⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5188 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5639,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2667,Z6620,Z2667,Z2667⟩,Z3863⟩,⟨⟨(R Z940 u23 23),(R Z5310 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1871,(R Z5815 u127 127),Z1871,Z1871⟩,⟨(R u87 Z2864 87),Z7558,(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z4535⟩⟩,⟨⟨⟨Z292,Z5008,Z292,Z292⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5432,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2222,Z6060,Z2222,Z2222⟩,Z3353⟩,⟨⟨(R u76 Z529 76),(R Z5101 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1384,(R Z5559 u109 109),Z1384,Z1384⟩,⟨(R u57 Z2518 57),Z6360,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R Z780 u12 12),(R Z5214 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z5720,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2693,Z6692,Z2693,Z2693⟩,Z4121⟩,⟨⟨(R u28 Z975 28),Z5336,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1925,(R (R Z5831 u109 109) u127 127),Z1925,Z1925⟩,⟨(R Z2926 u128 128),Z7716,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4936 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z5383,Z1006,Z1006⟩,⟨(R u7 Z1987 7),(R Z5851 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5040 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u23 23),Z5477,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u46 Z2304 46),Z6172,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3445⟩,⟨⟨Z602,Z5142,Z602,Z602⟩,⟨Z1447,Z5602,Z1447,Z1447⟩,⟨Z2602,Z6468,Z2602,Z2602⟩,Z3784⟩,⟨⟨Z877,(R Z5245 u124 124),Z877,Z877⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5742 u127 127),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2770,Z6865,Z2770,Z2770⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4960,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1053 87),Z5399,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5870 u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z431 65),(R Z5065 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5493 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2411,Z6240,Z2411,Z2411⟩,Z3528⟩,⟨⟨Z654,Z5172,Z654,Z654⟩,⟨Z1569,(R Z5627 u109 109),Z1569,Z1569⟩,⟨Z2635,Z6572,Z2635,Z2635⟩,Z3832⟩,⟨⟨Z908,Z5294,Z908,Z908⟩,⟨(R u36 Z1831 36),Z5799,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2828,Z7170,Z2828,Z2828⟩,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4984,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5415 u124 124),Z1103,Z1103⟩,⟨(R (R u106 Z2186 106) u122 122),Z6012,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3320⟩,⟨⟨(R u106 (R u76 Z482 76) 106),(R Z5086 u124 124),(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5510,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2485,Z6308,Z2485,Z2485⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R (R Z5192 u124 124) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5643,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u36 Z2672 36),Z6640,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3880⟩,⟨⟨Z947,Z5316,Z947,Z947⟩,⟨Z1888,(R Z5819 u109 109),Z1888,Z1888⟩,⟨Z2888,Z7586,Z2888,Z2888⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5021 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5437,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,Z3375⟩,⟨⟨(R u76 Z574 76),Z5111,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1390 u92 92),(R (R Z5564 u109 109) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u76 Z797 76),Z5218,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,(R Z5726 u109 109),Z1712,Z1712⟩,⟨(R (R Z2713 u100 100) u124 124),Z6712,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,Z4139⟩,⟨⟨(R u28 Z979 28),(R Z5344 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1931,(R (R Z5835 u109 109) u124 124),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z7796,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4916,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z984 28),Z5349,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,Z5840,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z7810,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5029 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 Z1177 87),(R Z5442 u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2242,Z6104,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u76 Z583 76),Z5118,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1396 28),Z5577,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u121 Z2551 121),Z6420,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩,⟨⟨(R u1 Z817 1),Z5226,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1746 106),(R (R Z5731 u109 109) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2718 u100 100) u124 124),Z6816,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,(R Z4183 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4945,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1017 u92 92),(R Z5388 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1996 7),(R Z5859 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z389 1),Z5048,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1213 87),(R Z5482 u109 109),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6192,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3498⟩,⟨⟨Z621,Z5158,Z621,Z621⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5607 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),Z6488,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3803⟩,⟨⟨Z894,Z5280,Z894,Z894⟩,⟨(R u36 Z1820 36),(R Z5751 u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2807 126),Z6976,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4966,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,Z5404,Z1067,Z1067⟩,⟨(R u57 Z2095 57),Z5964,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z467 76),(R Z5072 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),(R Z5498 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2425,Z6264,Z2425,Z2425⟩,Z3548⟩,⟨⟨Z679,(R Z5177 u127 127),Z679,Z679⟩,⟨(R u87 Z1590 87),Z5632,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2660,Z6592,Z2660,Z2660⟩,Z3840⟩,⟨⟨Z913,Z5303,Z913,Z913⟩,⟨(R u36 Z1836 36),(R Z5805 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2839,Z7457,Z2839,Z2839⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨Z259,(R Z4989 u124 124),Z259,Z259⟩,⟨Z1115,(R Z5423 u109 109),Z1115,Z1115⟩,⟨Z2196,Z6032,Z2196,Z2196⟩,Z3326⟩,⟨⟨Z493,(R Z5094 u109 109),Z493,Z493⟩,⟨Z1341,Z5517,Z1341,Z1341⟩,⟨(R (R Z2503 u110 110) u128 128),Z6332,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3617⟩,⟨⟨(R u7 Z722 7),Z5202,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5648 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2679,Z6660,Z2679,Z2679⟩,Z3885⟩,⟨⟨(R u87 Z961 87),Z5322,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1903,(R Z5824 u109 109),Z1903,Z1903⟩,⟨Z2905,Z7683,Z2905,Z2905⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4928,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z5366,Z989,Z989⟩,⟨(R Z1971 u110 110),Z5844,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2956 121),Z7828,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5033 u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1197,Z5461,Z1197,Z1197⟩,⟨(R u36 Z2259 36),Z6124,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3415⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5122,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1403 28),Z5581,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6436,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3762⟩,⟨⟨(R u65 Z845 65),(R Z5234 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1758 106),Z5735,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6837,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4949,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5392 u109 109),Z1023,Z1023⟩,⟨(R u36 Z2041 36),Z5863,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z405 1),(R Z5052 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1221,(R (R Z5486 u109 109) u124 124),Z1221,Z1221⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6212,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3505⟩,⟨⟨Z631,(R Z5165 u109 109),Z631,Z631⟩,⟨(R Z1496 u94 94),Z5620,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2620,Z6508,Z2620,Z2620⟩,Z3823⟩,⟨⟨Z901,(R Z5286 u109 109),Z901,Z901⟩,⟨(R u36 Z1824 36),(R Z5791 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 Z2815 126),Z7020,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5408,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u106 Z473 106),Z5079,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1277 121),(R Z5502 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6280,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3568⟩,⟨⟨(R Z699 u94 94),Z5184,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1612 28),(R Z5636 u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2664,Z6608,Z2664,Z2664⟩,Z3860⟩,⟨⟨Z917,Z5307,Z917,Z917⟩,⟨(R u36 Z1841 36),(R Z5812 u124 124),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2852,Z7499,Z2852,Z2852⟩,Z4457⟩⟩,⟨⟨⟨Z270,Z5005,Z270,Z270⟩,⟨(R Z1127 u94 94),Z5427,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2212,Z6048,Z2212,Z2212⟩,Z3341⟩,⟨⟨(R Z518 u12 12),Z5098,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z5534 u109 109),Z1358,Z1358⟩,⟨Z2507,Z6348,Z2507,Z2507⟩,Z3649⟩,⟨⟨Z762,(R Z5207 u127 127),Z762,Z762⟩,⟨(R u65 Z1695 65),(R (R Z5652 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u36 Z2683 36),Z6680,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4103⟩,⟨⟨(R u28 Z972 28),(R Z5326 u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5828 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2916,Z7705,Z2916,Z2916⟩,Z4695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4933,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z5370,Z1000,Z1000⟩,⟨(R u7 Z1981 7),(R Z5848 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z7844,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5037,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u23 23),Z5474,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6152,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3427⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5126 u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1412 28),(R (R Z5586 u124 124) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2590,Z6452,Z2590,Z2590⟩,Z3778⟩,⟨⟨Z859,Z5241,Z859,Z859⟩,⟨Z1791,Z5739,Z1791,Z1791⟩,⟨Z2764,Z6859,Z2764,Z2764⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4957,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u23 23),(R (R Z5396 u109 109) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u36 Z2049 36),(R Z5867 u127 127),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z422 65),Z5058,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5490,Z1235,Z1235⟩,⟨Z2404,Z6228,Z2404,Z2404⟩,Z3522⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5169 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1557,(R Z5624 u127 127),Z1557,Z1557⟩,⟨Z2631,Z6524,Z2631,Z2631⟩,Z3828⟩,⟨⟨Z905,(R (R Z5291 u109 109) u127 127),Z905,Z905⟩,⟨(R u36 Z1828 36),Z5796,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2825,Z7092,Z2825,Z2825⟩,Z4347⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4980,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1099 u54 54),Z5412,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u106 Z2177 106),Z6000,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3317⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z5083,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1288,(R Z5506 u124 124),Z1288,Z1288⟩,⟨(R u46 Z2456 46),Z6296,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3591⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5189 u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1640,Z5640,Z1640,Z1640⟩,⟨Z2668,Z6628,Z2668,Z2668⟩,Z3866⟩,⟨⟨(R Z942 u23 23),(R Z5311 u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1873,(R (R Z5816 u124 124) u127 127),Z1873,Z1873⟩,⟨(R (R Z2872 u103 103) u127 127),Z7559,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z4603⟩⟩,⟨⟨⟨Z293,Z5009,Z293,Z293⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5434,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2224,Z6068,Z2224,Z2224⟩,Z3357⟩,⟨⟨Z535,(R Z5107 u109 109),Z535,Z535⟩,⟨Z1385,(R Z5561 u109 109),Z1385,Z1385⟩,⟨(R u121 Z2535 121),Z6368,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨Z782,Z5215,Z782,Z782⟩,⟨(R u65 Z1703 65),Z5722,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2696,Z6696,Z2696,Z2696⟩,Z4123⟩,⟨⟨Z976,(R Z5338 u124 124),Z976,Z976⟩,⟨(R u46 Z1926 46),(R Z5832 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2928 u128 128),Z7732,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4709⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4937,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,Z5384,Z1008,Z1008⟩,⟨(R u7 Z1990 7),(R (R Z5852 u124 124) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u7 Z342 7),(R Z5041 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u23 23),Z5478,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2310,Z6176,Z2310,Z2310⟩,Z3446⟩,⟨⟨Z606,Z5143,Z606,Z606⟩,⟨Z1461,Z5603,Z1461,Z1461⟩,⟨Z2605,Z6472,Z2605,Z2605⟩,Z3786⟩,⟨⟨Z879,(R Z5246 u127 127),Z879,Z879⟩,⟨(R (R Z1815 u67 67) u100 100),Z5744,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2771,Z6867,Z2771,Z2771⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4961,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,Z5400,Z1054,Z1054⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5871 u124 124) u127 127),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u28 Z3091 28)⟩,⟨⟨Z436,Z5068,Z436,Z436⟩,⟨(R u57 Z1253 57),Z5494,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2413,Z6244,Z2413,Z2413⟩,Z3534⟩,⟨⟨Z657,Z5173,Z657,Z657⟩,⟨(R Z1574 u23 23),(R Z5628 u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2637,Z6576,Z2637,Z2637⟩,Z3833⟩,⟨⟨Z909,(R Z5296 u124 124),Z909,Z909⟩,⟨(R u36 Z1832 36),(R Z5800 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2830,Z7172,Z2830,Z2830⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4985,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5416 u127 127),Z1105,Z1105⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6016,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3322⟩,⟨⟨Z483,(R Z5087 u127 127),Z483,Z483⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5513 u109 109),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2487,Z6316,Z2487,Z2487⟩,Z3608⟩,⟨⟨(R u7 Z714 7),Z5194,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5644,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u36 Z2674 36),Z6644,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3881⟩,⟨⟨(R u87 Z948 87),Z5318,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1893,(R Z5820 u109 109),Z1893,Z1893⟩,⟨Z2897,Z7616,Z2897,Z2897⟩,(R Z4633 u109 109)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5022,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5438,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2238,Z6088,Z2238,Z2238⟩,Z3378⟩,⟨⟨(R u76 Z576 76),Z5112,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1391 u92 92),(R (R Z5565 u109 109) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2544 121),Z6400,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨Z800,(R Z5220 u124 124),Z800,Z800⟩,⟨(R u36 Z1715 36),(R Z5727 u109 109),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2714 u124 124),Z6793,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z4167⟩,⟨⟨Z980,Z5345,Z980,Z980⟩,⟨(R u46 Z1933 46),(R (R Z5836 u109 109) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2940 57),Z7798,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4917,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z986,(R Z5350 u124 124),Z986,Z986⟩,⟨Z1962,(R Z5841 u124 124),Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7813,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5030 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,Z5455,Z1182,Z1182⟩,⟨(R u36 Z2247 36),Z6108,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3388⟩,⟨⟨(R u76 Z585 76),(R Z5119 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1398 28),Z5578,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2560,Z6424,Z2560,Z2560⟩,Z3742⟩,⟨⟨(R u1 Z823 1),(R Z5227 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1755 106),Z5732,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2719,Z6831,Z2719,Z2719⟩,(R Z4185 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4946,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1018 u92 92),(R Z5389 u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1997 7),(R Z5860 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),(R Z5049 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1215 87),(R Z5483 u109 109),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6200,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3500⟩,⟨⟨Z623,Z5161,Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5617 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u122 122),Z6492,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3805⟩,⟨⟨Z895,(R Z5283 u124 124),Z895,Z895⟩,⟨(R u36 Z1821 36),(R (R Z5752 u124 124) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u126 Z2809 126),Z6980,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨Z87,Z4968,Z87,Z87⟩,⟨(R Z1074 u69 69),Z5405,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5968,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩,⟨⟨(R u76 Z469 76),Z5073,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),Z5499,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2427,Z6268,Z2427,Z2427⟩,Z3550⟩,⟨⟨Z680,Z5178,Z680,Z680⟩,⟨(R (R Z1602 u79 79) u127 127),Z5633,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2661,Z6596,Z2661,Z2661⟩,Z3854⟩,⟨⟨Z914,Z5304,Z914,Z914⟩,⟨(R u36 Z1837 36),(R Z5806 u127 127),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2848 u23 23),Z7484,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4405⟩⟩,⟨⟨⟨Z267,(R Z4990 u127 127),Z267,Z267⟩,⟨Z1118,Z5424,Z1118,Z1118⟩,⟨Z2198,Z6036,Z2198,Z2198⟩,Z3331⟩,⟨⟨(R Z514 u12 12),Z5095,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1346 28),Z5518,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6336,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3619⟩,⟨⟨(R u7 Z723 7),Z5203,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5649 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u36 Z2680 36),Z6664,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3886⟩,⟨⟨(R Z967 u67 67),Z5323,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5825 u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2908,Z7687,Z2908,Z2908⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4929 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z990 28),Z5367,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1974 u110 110),(R Z5845 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2957 121),Z7832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5034 u109 109) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R Z5462 u124 124),Z1198,Z1198⟩,⟨(R u106 Z2269 106),Z6128,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3422⟩,⟨⟨(R u76 Z594 76),Z5123,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1405 28),(R Z5582 u124 124),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2584 u58 58),Z6440,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3763⟩,⟨⟨(R u65 Z847 65),Z5238,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),(R Z5736 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6855,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4197⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4950 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R Z5393 u109 109),Z1032,Z1032⟩,⟨(R u36 Z2042 36),(R Z5864 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z415 65),(R Z5054 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R (R Z5487 u109 109) u127 127),Z1223,Z1223⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6216,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3517⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5166 u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1498 u94 94),Z5621,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2623,Z6512,Z2623,Z2623⟩,Z3824⟩,⟨⟨Z902,(R Z5287 u109 109),Z902,Z902⟩,⟨(R u36 Z1825 36),(R Z5793 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2816 126),Z7029,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5409,Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u106 Z476 106),(R Z5080 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1279 121),Z5503,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6284,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3581⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5185 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1614,(R Z5637 u127 127),Z1614,Z1614⟩,⟨Z2665,Z6612,Z2665,Z2665⟩,Z3861⟩,⟨⟨Z926,(R Z5308 u124 124),Z926,Z926⟩,⟨(R u36 Z1843 36),(R Z5813 u127 127),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u87 Z2855 87),Z7520,(R u87 Z2855 87),(R u87 Z2855 87)⟩,(R Z4463 u124 124)⟩⟩,⟨⟨⟨Z290,Z5006,Z290,Z290⟩,⟨(R Z1128 u94 94),(R Z5429 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2214,Z6052,Z2214,Z2214⟩,Z3351⟩,⟨⟨Z519,Z5099,Z519,Z519⟩,⟨Z1378,Z5538,Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z6352,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3653⟩,⟨⟨Z774,Z5208,Z774,Z774⟩,⟨(R u65 Z1698 65),(R Z5717 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u36 Z2685 36),Z6684,(R u36 Z2685 36),(R u36 Z2685 36)⟩,(R Z4113 u124 124)⟩,⟨⟨Z973,Z5333,Z973,Z973⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z5829 u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨Z2923,Z7707,Z2923,Z2923⟩,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5371 u124 124),Z1002,Z1002⟩,⟨(R u7 Z1984 7),(R Z5849 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z7848,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5038,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1204 u23 23),Z5475,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u46 Z2297 46),Z6160,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3428⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5140 u109 109),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5600 u109 109),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2593,Z6460,Z2593,Z2593⟩,Z3780⟩,⟨⟨Z864,Z5242,Z864,Z864⟩,⟨Z1805,Z5740,Z1805,Z1805⟩,⟨Z2766,Z6861,Z2766,Z2766⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4958 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1047 u23 23),Z5397,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2054,(R (R Z5868 u124 124) u127 127),Z2054,Z2054⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z424 65),Z5059,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5491,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,Z6232,Z2407,Z2407⟩,Z3524⟩,⟨⟨Z652,(R (R Z5170 u109 109) u124 124),Z652,Z652⟩,⟨Z1560,(R Z5625 u109 109),Z1560,Z1560⟩,⟨Z2632,Z6528,Z2632,Z2632⟩,Z3829⟩,⟨⟨Z906,Z5292,Z906,Z906⟩,⟨(R u36 Z1829 36),Z5797,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2826,Z7164,Z2826,Z2826⟩,Z4355⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4982,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5413 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6004,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3318⟩,⟨⟨(R u76 Z480 76),Z5084,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1290 28),(R Z5507 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2463,Z6300,Z2463,Z2463⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R Z5190 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5641 u124 124),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u36 Z2669 36),Z6632,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3868⟩,⟨⟨(R Z943 u23 23),(R (R Z5312 u124 124) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1879,(R Z5817 u109 109),Z1879,Z1879⟩,⟨Z2878,Z7564,Z2878,Z2878⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5010 u124 124),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5435 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2233,Z6076,Z2233,Z2233⟩,Z3372⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5108,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1388 u92 92),(R Z5562 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2538 121),Z6376,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3666⟩,⟨⟨(R Z783 u12 12),Z5216,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5723 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2699,Z6700,Z2699,Z2699⟩,Z4127⟩,⟨⟨Z977,Z5341,Z977,Z977⟩,⟨Z1928,(R (R Z5833 u109 109) u124 124),Z1928,Z1928⟩,⟨(R Z2929 u128 128),Z7781,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4939,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1009,Z5385,Z1009,Z1009⟩,⟨(R u7 Z1992 7),Z5854,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R u7 Z343 7),Z5044,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u87 Z1209 87),(R Z5479 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2313,Z6180,Z2313,Z2313⟩,Z3469⟩,⟨⟨Z609,Z5144,Z609,Z609⟩,⟨Z1464,Z5604,Z1464,Z1464⟩,⟨(R Z2607 u122 122),Z6476,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3787⟩,⟨⟨Z882,Z5264,Z882,Z882⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5745 u124 124),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2800 126),Z6874,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4962,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z5401 u124 124),Z1056,Z1056⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5872 u124 124) u127 127),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z440,Z5069,Z440,Z440⟩,⟨(R u57 Z1254 57),Z5495,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2417,Z6248,Z2417,Z2417⟩,Z3545⟩,⟨⟨(R u46 Z659 46),Z5174,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1580,(R Z5629 u109 109),Z1580,Z1580⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,Z3835⟩,⟨⟨Z910,(R Z5297 u127 127),Z910,Z910⟩,⟨(R u36 Z1833 36),(R Z5801 u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2833,Z7292,Z2833,Z2833⟩,Z4369⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4986,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,(R (R Z5417 u124 124) u127 127),Z1106,Z1106⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6020,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3323⟩,⟨⟨(R u106 Z484 106),Z5089,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5514,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2489,Z6320,Z2489,Z2489⟩,Z3610⟩,⟨⟨(R u7 Z716 7),Z5195,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5645 u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u36 Z2676 36),Z6648,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3882⟩,⟨⟨(R u87 Z950 87),(R Z5319 u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1894,(R (R Z5821 u109 109) u124 124),Z1894,Z1894⟩,⟨(R (R Z2899 u54 54) u64 64),Z7628,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4643 u109 109) u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5025,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5439,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2239,Z6092,Z2239,Z2239⟩,Z3382⟩,⟨⟨(R u76 Z577 76),(R Z5113 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1392 u92 92),Z5569,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2547 121),Z6404,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩,⟨⟨(R u76 Z803 76),(R Z5221 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1724 36),(R Z5728 u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2715 u100 100),Z6795,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z4171⟩,⟨⟨(R u28 Z981 28),Z5346,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,(R (R (R Z5837 u109 109) u124 124) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z7799,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4913 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4919 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z987 28),(R Z5351 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1963,(R Z5842 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2954 121),Z7823,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z5031 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1193,(R Z5456 u109 109),Z1193,Z1193⟩,⟨Z2248,Z6112,Z2248,Z2248⟩,Z3412⟩,⟨⟨(R u76 Z587 76),Z5120,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1399 28),(R Z5579 u124 124),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2570,Z6428,Z2570,Z2570⟩,Z3754⟩,⟨⟨(R u65 Z840 65),Z5230,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1756 106),Z5733,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2735,Z6832,Z2735,Z2735⟩,(R Z4187 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1020 u92 92),(R Z5390 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2030,(R Z5861 u127 127),Z2030,Z2030⟩,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z398 1),(R Z5050 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1217 87),(R Z5484 u109 109),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6204,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3501⟩,⟨⟨Z624,Z5162,Z624,Z624⟩,⟨(R Z1473 u61 61),Z5618,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,Z3806⟩,⟨⟨Z897,(R Z5284 u127 127),Z897,Z897⟩,⟨(R u36 Z1822 36),(R Z5789 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2812 126),Z6990,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4971 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5406 u124 124),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5972,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3228⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z5075,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u121 Z1274 121),Z5500,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6272,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3564⟩,⟨⟨Z683,Z5180,Z683,Z683⟩,⟨Z1606,Z5634,Z1606,Z1606⟩,⟨Z2662,Z6600,Z2662,Z2662⟩,Z3858⟩,⟨⟨Z915,(R Z5305 u124 124),Z915,Z915⟩,⟨(R u36 Z1838 36),(R Z5809 u124 124),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2850 u23 23),Z7490,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z4411⟩⟩,⟨⟨⟨Z268,Z5003,Z268,Z268⟩,⟨(R Z1124 u94 94),Z5425,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,Z6040,Z2207,Z2207⟩,Z3333⟩,⟨⟨(R Z515 u12 12),Z5096,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1347 28),(R Z5519 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2505 u128 128),Z6340,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3620⟩,⟨⟨(R u7 Z725 7),Z5204,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5650 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6668,Z2681,Z2681⟩,Z4093⟩,⟨⟨Z970,Z5324,Z970,Z970⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5826 u109 109) u124 124),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2910,Z7701,Z2910,Z2910⟩,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4930,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z5368,Z997,Z997⟩,⟨(R Z1975 u110 110),(R Z5846 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2958 121),Z7842,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5035 u109 109) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,(R Z5463 u127 127),Z1200,Z1200⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6136,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3424⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5124,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1407 28),(R Z5583 u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6444,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u65 Z849 65),(R Z5239 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5737 u127 127),Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),Z6856,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4201⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4953,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,(R Z5394 u109 109),Z1041,Z1041⟩,⟨Z2044,(R Z5865 u127 127),Z2044,Z2044⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5056 u124 124) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1226,Z5488,Z1226,Z1226⟩,⟨Z2401,Z6220,Z2401,Z2401⟩,Z3519⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5167 u109 109),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1553,Z5622,Z1553,Z1553⟩,⟨Z2625,Z6516,Z2625,Z2625⟩,Z3826⟩,⟨⟨Z903,(R Z5288 u109 109),Z903,Z903⟩,⟨(R u36 Z1826 36),(R (R Z5794 u109 109) u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u126 Z2818 126),Z7032,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4977 u124 124),Z141,Z141⟩,⟨Z1088,(R Z5410 u124 124),Z1088,Z1088⟩,⟨(R u106 Z2164 106),Z5988,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z477 76),Z5081,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R Z5504 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6288,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3582⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5187,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1623 28),Z5638,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2666,Z6616,Z2666,Z2666⟩,Z3862⟩,⟨⟨(R Z938 u23 23),(R Z5309 u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u36 Z1844 36),(R Z5814 u124 124),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u87 Z2858 87),Z7550,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4531⟩⟩,⟨⟨⟨Z291,Z5007,Z291,Z291⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5430 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2220,Z6056,Z2220,Z2220⟩,Z3352⟩,⟨⟨(R u76 Z522 76),(R Z5100 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1381,(R Z5551 u109 109),Z1381,Z1381⟩,⟨(R u57 Z2512 57),Z6356,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨(R Z779 u12 12),Z5209,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),Z5718,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2686 36),Z6688,(R u36 Z2686 36),(R u36 Z2686 36)⟩,(R Z4115 u124 124)⟩,⟨⟨Z974,Z5334,Z974,Z974⟩,⟨Z1924,(R (R Z5830 u109 109) u124 124),Z1924,Z1924⟩,⟨(R Z2925 u128 128),Z7713,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4935 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R Z5382 u109 109),Z1003,Z1003⟩,⟨(R u7 Z1986 7),(R Z5850 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z7851,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z5039,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u23 23),Z5476,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u46 Z2299 46),Z6168,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3443⟩,⟨⟨Z599,Z5141,Z599,Z599⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5601,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2596,Z6464,Z2596,Z2596⟩,Z3783⟩,⟨⟨Z875,Z5243,Z875,Z875⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5741 u124 124),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2767,Z6864,Z2767,Z2767⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4959,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u23 23),Z5398,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2070,(R Z5869 u124 124),Z2070,Z2070⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u65 Z430 65),Z5060,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5492 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2409,Z6236,Z2409,Z2409⟩,Z3527⟩,⟨⟨Z653,(R (R Z5171 u109 109) u127 127),Z653,Z653⟩,⟨Z1566,(R Z5626 u109 109),Z1566,Z1566⟩,⟨Z2634,Z6532,Z2634,Z2634⟩,Z3830⟩,⟨⟨Z907,Z5293,Z907,Z907⟩,⟨(R u36 Z1830 36),Z5798,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2827,Z7165,Z2827,Z2827⟩,Z4359⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z4983 u109 109),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5414 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6008,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3319⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z5085,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u28 Z1302 28),(R (R Z5508 u124 124) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2479 u64 64),Z6304,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R Z5191 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5642 u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2671,Z6636,Z2671,Z2671⟩,Z3875⟩,⟨⟨Z945,Z5314,Z945,Z945⟩,⟨Z1885,(R Z5818 u109 109),Z1885,Z1885⟩,⟨Z2885,Z7566,Z2885,Z2885⟩,(R Z4629 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5011 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5436,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2236,Z6080,Z2236,Z2236⟩,Z3373⟩,⟨⟨(R u76 Z573 76),Z5110,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1389 u92 92),(R Z5563 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2541 121),Z6380,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩,⟨⟨(R u76 Z796 76),Z5217,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1706,(R Z5725 u109 109),Z1706,Z1706⟩,⟨Z2705,Z6708,Z2705,Z2705⟩,Z4131⟩,⟨⟨(R u28 Z978 28),Z5343,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u46 Z1929 46),(R (R Z5834 u109 109) u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2930 u128 128),Z7790,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨Z35,Z4941,Z35,Z35⟩,⟨Z1012,Z5386,Z1012,Z1012⟩,⟨(R u7 Z1993 7),(R Z5855 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z344 7),(R Z5045 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u87 Z1210 87),(R Z5480 u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2321 u61 61),Z6184,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3471⟩,⟨⟨Z615,Z5145,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),Z5605,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2608 u122 122),Z6480,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3789⟩,⟨⟨Z891,(R Z5277 u109 109),Z891,Z891⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5746 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2803 126),Z6876,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4963,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,(R Z5402 u127 127),Z1058,Z1058⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5956,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z461 u12 12),Z5070,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),Z5496,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2418,Z6252,Z2418,Z2418⟩,Z3546⟩,⟨⟨(R u46 Z661 46),Z5175,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u87 Z1581 87),(R (R Z5630 u109 109) u124 124),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2649,Z6584,Z2649,Z2649⟩,Z3837⟩,⟨⟨Z911,Z5299,Z911,Z911⟩,⟨(R u36 Z1834 36),Z5802,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2836,Z7397,Z2836,Z2836⟩,Z4377⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4987,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5418,Z1108,Z1108⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,Z3324⟩,⟨⟨(R u106 Z485 106),Z5091,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5515,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2498,Z6324,Z2498,Z2498⟩,Z3611⟩,⟨⟨(R u7 Z719 7),Z5199,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5646 u127 127),Z1659,Z1659⟩,⟨Z2677,Z6652,Z2677,Z2677⟩,Z3883⟩,⟨⟨Z952,Z5320,Z952,Z952⟩,⟨Z1895,(R (R Z5822 u109 109) u127 127),Z1895,Z1895⟩,⟨(R (R Z2900 u54 54) u64 64),Z7632,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4655⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5026,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5440,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2240,Z6096,Z2240,Z2240⟩,Z3384⟩,⟨⟨(R u76 Z579 76),(R Z5114 u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1393,(R Z5570 u124 124),Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z6408,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨(R u106 Z1743 106),(R Z5729 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6804,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z4173⟩,⟨⟨Z982,Z5347,Z982,Z982⟩,⟨Z1953,Z5838,Z1953,Z1953⟩,⟨(R u57 Z2945 57),Z7801,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33847 ok33847)
