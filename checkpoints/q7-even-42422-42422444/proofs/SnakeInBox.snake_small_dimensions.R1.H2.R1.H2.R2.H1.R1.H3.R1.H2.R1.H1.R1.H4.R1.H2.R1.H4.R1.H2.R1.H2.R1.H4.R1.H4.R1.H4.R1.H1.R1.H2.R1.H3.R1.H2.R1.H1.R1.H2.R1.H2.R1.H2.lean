import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23679 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 835595) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 7969660047360073564168) (lf 12819112095) (lf 12819112095)) (lf 1777863) (lf 7584194661)) (node (node (lf 614411) (lf 954848889755303964) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 7969786150348663422988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966972619) (lf 1941725)) (node (node (lf 1204243) (lf 117659287601196) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 7969786166841337839658) (lf 11879702699) (lf 11879702699)) (lf 9076798002144061571270) (lf 3211569)) (node (node (lf 48929945346069) (lf 128657088397396) (lf 48929945346069) (lf 48929945346069)) (lf 3691323417) (lf 123160269275294) (lf 3441003))) (node (node (node (lf 1204359) (lf 1053959967663112203) (lf 1204359) (lf 1204359)) (node (lf 10625756950164750401552) (lf 7969786148149640167432) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 99739700883462732043010058) (lf 7449927759)) (node (node (lf 7526974222789667537028) (lf 98962757812264) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670217) (lf 6272586620770541846548) (lf 3288670217) (lf 3288670217)) (lf 15101206673) (lf 3178761)) (node (node (lf 46732801155093) (lf 94565516918828) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409680) (lf 8191327255104513048646) (lf 97318457409680) (lf 97318457409680)) (lf 119311441764505) (lf 3211591)) (node (node (lf 88520954929301) (lf 15033303136) (lf 88520954929301) (lf 88520954929301)) (lf 1423171020843745308) (lf 123710025113761) (lf 3187075))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 2886000675) (lf 8191020978444014092300) (lf 2886000675) (lf 2886000675)) (lf 100344827939109294114947084) (lf 679987)) (node (node (lf 1433745) (lf 15704342568) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 7231979443291280621590) (lf 26941055131685) (lf 26941055131685)) (lf 48933972254741) (lf 3227925)) (node (node (lf 117108525670533) (lf 128654940913716) (lf 117108525670533) (lf 117108525670533)) (lf 1466515) (lf 12765570287955625001034) (lf 3375445)) (node (node (lf 10404368998033136959498) (lf 963886874530332756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14161600707) (lf 128658095751330) (lf 83565568262155))) (node (node (node (lf 1122439) (lf 954848888546983964) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 7453223273088327909388) (lf 99517413499043) (lf 99517413499043)) (lf 1695823) (lf 7986798679)) (node (node (lf 3288473609) (lf 123152013983784) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 7969786161343779700768) (lf 792728653582860428) (lf 792728653582860428)) (lf 52232775720983) (lf 3162407)) (node (node (lf 84023517546408279781031942) (lf 128655075131446) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228309015) (lf 15101305045) (lf 3318163)) (node (node (lf 990879889489084556) (lf 1008923971792142422) (lf 990879889489084556) (lf 990879889489084556)) (lf 1630279) (lf 13355929156955920744490) (lf 1008900880973791243)))) (node (node (node (node (lf 155659) (lf 1106032) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 7010438362724686807048) (lf 14966579355) (lf 14966579355)) (lf 1712325) (lf 7315693613)) (node (node (lf 1663115) (lf 1008892085283848220) (lf 1663115) (lf 1663115)) (node (lf 100066766635142) (lf 7453376395475658784780) (lf 100066766635142) (lf 100066766635142)) (lf 16040845519) (lf 210014640652350)) (node (node (lf 10134659219) (lf 11543560236) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 7969849220534656024624) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061472918) (lf 3391797)) (node (node (lf 1677910025) (lf 14362116182) (lf 1677910025) (lf 1677910025)) (lf 12819259563) (lf 53332690051161) (lf 3375473))) (node (node (node (lf 1597579) (lf 123152013983755) (lf 1597579) (lf 1597579)) (node (lf 88521223381137) (lf 5682263784414951669772) (lf 88521223381137) (lf 88521223381137)) (lf 129206375243971) (lf 131407344681134)) (node (node (lf 647185) (lf 954863182198259752) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 7969849205141493235732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6107603027) (lf 3293449)) (node (node (lf 99516071190675) (lf 1053936877919060012) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879694480) (lf 8781623070961850581072) (lf 11879694480) (lf 11879694480)) (lf 14564384921) (lf 3342663)) (node (node (lf 119307817394327) (lf 15704342630) (lf 119307817394327) (lf 119307817394327)) (lf 12819292319) (lf 8302034753247350751392) (lf 3416479))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 7231799293808627335180) (lf 15235063971) (lf 15235063971)) (lf 130305886871749) (lf 2023603)) (node (node (lf 1695883) (lf 112156226453544) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 8781505945485701529622) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726246480931749908) (lf 3227927)) (node (node (lf 7822122132367603810436) (lf 963869282344288308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094074917) (lf 12765570287405265141786) (lf 3490133)) (node (node (lf 1286173) (lf 116554944168020) (lf 1286173) (lf 1286173)) (lf 8338874188302428700867) (lf 107598678076771388835266596) (lf 1008889885857349643))) (node (node (node (lf 1122313) (lf 7822194192156302082076) (lf 1122313) (lf 1122313)) (node (lf 94569074278532) (lf 7453232280287582666764) (lf 94569074278532) (lf 94569074278532)) (lf 7449747535) (lf 2023607)) (node (node (lf 5436219409) (lf 7517028392) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 7674638258362913259556) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038939215151126) (lf 3309863)) (node (node (lf 118208171548823) (lf 117661435084876) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 14832803997) (lf 3514795)) (node (node (lf 2214846491) (lf 128649974825050) (lf 2214846491) (lf 2214846491)) (lf 12027736546106338197510) (lf 131407411962027) (lf 12214919222)))) (node (node (node (node (lf 548883) (lf 112156226453515) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 7010483398720960593928) (lf 1318945) (lf 1318945)) (lf 1613961) (lf 15906480301)) (node (node (lf 81000834017446539126980612) (lf 94564040146984) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782949) (lf 7674755338759085572108) (lf 2751782949) (lf 2751782949)) (lf 12396644407632502292496) (lf 3187075)) (node (node (lf 10403111059) (lf 918828888695078956) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 8781532989073698357310) (lf 16040452263) (lf 16040452263)) (lf 48934106603545) (lf 3227961)) (node (node (lf 48930482233365) (lf 15033172058) (lf 48930482233365) (lf 48930482233365)) (lf 12752142506) (lf 53332555800657) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 128650377510923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 725166411895472272) (lf 6272559594774731063308) (lf 725166411895472272) (lf 725166411895472272)) (lf 1053955576194228362) (lf 62129856716849)) (node (node (lf 385031) (lf 1053942375476805672) (lf 385031) (lf 385031)) (node (lf 11611234467) (lf 7969714098252183502870) (lf 11611234467) (lf 11611234467)) (lf 14295916739) (lf 3293453)) (node (node (lf 117110136283283) (lf 819754094268170292) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 14564368537) (lf 3342667)) (node (node (lf 720660063086346376) (lf 8265096220299510841420) (lf 720660063086346376) (lf 720660063086346376)) (lf 5033730115) (lf 9445746396616225063072) (lf 3539325))) (node (node (node (lf 11074183301) (lf 10201464856) (lf 11074183301) (lf 11074183301)) (node (lf 12013887651) (lf 7305604284502109274124) (lf 12013887651) (lf 12013887651)) (lf 114912724033677) (lf 135255098540210)) (node (node (lf 1433759) (lf 1008922871206674472) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651596) (lf 7969759136447480545306) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 990910679573217476) (lf 3195163)) (node (node (lf 7822230220957885309060) (lf 98963563429940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 99517816152213) (lf 6241869901) (lf 3490135)) (node (node (lf 88521223397525) (lf 1008922871609426004) (lf 88521223397525) (lf 88521223397525)) (lf 55531042021381) (lf 65427854647335) (lf 327687))) (node (node (node (lf 9740061028098481635332) (lf 116558702215196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1368103) (lf 7231889365801174908940) (lf 1368103) (lf 1368103)) (lf 6375989319) (lf 2105561)) (node (node (lf 14026940557) (lf 810742496966901804) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 7010555472807673069606) (lf 4228259887) (lf 4228259887)) (lf 135804250415303) (lf 3244331)) (node (node (lf 6715326495144419672198) (lf 13691043916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 135801968320663) (lf 6510338139) (lf 3457381)) (node (node (lf 2080595991) (lf 128650377511012) (lf 2080595991) (lf 2080595991)) (lf 14430036163) (lf 1071986469458493610) (lf 14362001419)))) (node (node (node (node (lf 1204357) (lf 1053954470104891403) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 6494001586253917896712) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 972891882010476680) (lf 7584211051)) (node (node (lf 112710479093893) (lf 918833285130780712) (lf 112710479093893) (lf 112710479093893)) (node (lf 2751782921) (lf 8781623033578455236620) (lf 2751782921) (lf 2751782921)) (lf 123709085573325) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 8265096202707324796972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 8191327250706466537534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1549291054346960920) (lf 3309887)) (node (node (lf 2214797321) (lf 917594) (lf 2214797321) (lf 2214797321)) (lf 104465551409306) (lf 12986944728738600517664) (lf 3473779))) (node (node (node (lf 2483101701) (lf 83569729142808) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837687255184) (lf 7305577262904345001996) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 44535388921925) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 737320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772016811) (lf 7969741119849947774998) (lf 15772016811) (lf 15772016811)) (lf 963886882651390098) (lf 3260687)) (node (node (lf 99516071190661) (lf 12080332852) (lf 99516071190661) (lf 99516071190661)) (lf 1499315) (lf 15101272217) (lf 3178833)) (node (node (lf 972865490711134344) (lf 1008918473562914892) (lf 972865490711134344) (lf 972865490711134344)) (lf 13624713411) (lf 6778806307) (lf 3441023))) (node (node (node (lf 73735) (lf 83570400641048) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 8781343810401557757964) (lf 29140078370853) (lf 29140078370853)) (lf 8707800064226900869260) (lf 2023543)) (node (node (lf 1187857) (lf 117654455762984) (lf 1187857) (lf 1187857)) (node (lf 130304007577771) (lf 6493992592248802672672) (lf 130304007577771) (lf 130304007577771)) (lf 990910679573102740) (lf 3522845)) (node (node (lf 84022336846697872777953286) (lf 12214550582) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148048020) (lf 6510321693) (lf 3440987)) (node (node (lf 88521223348365) (lf 1053958868554301524) (lf 88521223348365) (lf 88521223348365)) (lf 14295867589) (lf 61030076604459) (lf 11543085063))) (node (node (node (lf 1138699) (lf 10469802012) (lf 1138699) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 7969759128750899150860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027448519) (lf 892989)) (node (node (lf 11879587985) (lf 7822239236948668891180) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 8191210143922015158310) (lf 7449468971) (lf 7449468971)) (lf 135804653068487) (lf 3457325)) (node (node (lf 7896026205551422750854) (lf 14227816532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107986125593821334) (lf 123710025162959) (lf 3424615)) (node (node (lf 6375596055) (lf 6272523563778688778248) (lf 6375596055) (lf 6375596055)) (lf 1630405) (lf 7584194667) (lf 1106020))))) (node (node (node (node (node (lf 155653) (lf 1138790) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 5903633718300100444168) (lf 14966595743) (lf 14966595743)) (lf 14564253833) (lf 7584194637)) (node (node (lf 1155211) (lf 954848890426392604) (lf 1155211) (lf 1155211)) (node (lf 100617059360931) (lf 7453340366678639755276) (lf 100617059360931) (lf 100617059360931)) (lf 16040714443) (lf 17181802716)) (node (node (lf 1543675923) (lf 11543461932) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 7453367404769078444074) (lf 11879702695) (lf 11879702695)) (lf 8191327264458147414166) (lf 3244337)) (node (node (lf 18143619768329) (lf 14227996756) (lf 18143619768329) (lf 18143619768329)) (lf 3557105689) (lf 1008928926440472734) (lf 3457387))) (node (node (node (lf 1335431) (lf 123151745499147) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 7969849198544423469064) (lf 88521357631641) (lf 88521357631641)) (lf 99740291179273090748661770) (lf 7449927727)) (node (node (lf 7527046280383705464964) (lf 98962892029992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 7453178241490100633620) (lf 1400875) (lf 1400875)) (lf 1008921229322190992) (lf 3211529)) (node (node (lf 46732801187861) (lf 1008900881242652716) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879694508) (lf 8781623065464292442182) (lf 11879694508) (lf 11879694508)) (lf 15101272279) (lf 3227975)) (node (node (lf 84122774184073) (lf 835684) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 123709890896033) (lf 3219847))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 8781316788803793485836) (lf 11208532131) (lf 11208532131)) (lf 100344827939107644646129676) (lf 13651122103079349665842)) (node (node (lf 1695889) (lf 917544) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 7305766419586253045782) (lf 33538393350187) (lf 33538393350187)) (lf 51132995510293) (lf 3326229)) (node (node (lf 117110136348821) (lf 12080513076) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 12765570287955625000986) (lf 3391829)) (node (node (lf 10671595675) (lf 8265105231896812109908) (lf 10671595675) (lf 10671595675)) (lf 15235342531) (lf 13134604257418382426180) (lf 819738698689216523))) (node (node (node (lf 1237127) (lf 85767947091996) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 7969732107153134878732) (lf 99517413499013) (lf 99517413499013)) (lf 5436465227) (lf 7986798647)) (node (node (lf 5435957257) (lf 128649974808616) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 8781623044573571514400) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 48934106488855) (lf 3211559)) (node (node (lf 100615582834835) (lf 12214730806) (lf 100615582834835) (lf 100615582834835)) (lf 3691307031) (lf 15101305037) (lf 3375457)) (node (node (lf 990878240020267148) (lf 123152013983834) (lf 990878240020267148) (lf 990878240020267148)) (lf 56630687883331) (lf 131407546245323) (lf 1053936877918584843)))) (node (node (node (node (lf 286731) (lf 917515) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 7969669054559328321544) (lf 12819095703) (lf 12819095703)) (lf 14027366537) (lf 7315497005)) (node (node (lf 1155085) (lf 1008892085954936860) (lf 1155085) (lf 1155085)) (node (lf 100067236438150) (lf 7674737324360576057356) (lf 100067236438150) (lf 100067236438150)) (lf 1712209) (lf 210014640521278)) (node (node (lf 10403094675) (lf 128654404042796) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 7969876242132420296752) (lf 12819226795) (lf 12819226795)) (lf 9076798001593970114710) (lf 3424565)) (node (node (lf 48929945346057) (lf 14362132566) (lf 48929945346057) (lf 48929945346057)) (lf 12819259547) (lf 53332690018385) (lf 3408241))) (node (node (node (lf 1335443) (lf 1053965465221333003) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 5903624713299868942348) (lf 123705863938201) (lf 123705863938201)) (lf 129206509461699) (lf 131407344681134)) (node (node (lf 253963) (lf 963870381587218472) (lf 253963) (lf 253963)) (node (lf 10994736874783047434250) (lf 7674755343157132083220) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 5704933395) (lf 3326217)) (node (node (lf 117108257235091) (lf 1053936878321745964) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879678096) (lf 8781650096957661364312) (lf 11879678096) (lf 11879678096)) (lf 15101272277) (lf 3162443)) (node (node (lf 119307280507017) (lf 917606) (lf 119307280507017) (lf 119307280507017)) (lf 105015575691422) (lf 9445746397716005191840) (lf 3441021))) (node (node (node (lf 10000375941) (lf 10201366552) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 7453160222693544607756) (lf 11476983971) (lf 11476983971)) (lf 112713566560397) (lf 1859795)) (node (node (lf 1302663) (lf 1008918473160097832) (lf 1302663) (lf 1302663)) (node (lf 33538393350181) (lf 8781623039076013375510) (lf 33538393350181) (lf 33538393350181)) (lf 119311307530389) (lf 3277079)) (node (node (lf 7822230220957885309074) (lf 8265105214304626065460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094074901) (lf 1810525) (lf 3359063)) (node (node (lf 18143888187405) (lf 1053958868151517268) (lf 18143888187405) (lf 18143888187405)) (lf 1613893) (lf 13134604257418382180388) (lf 10470088732))) (node (node (node (lf 79790579942186610048679940) (lf 8264916049926136627228) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 98967120789636) (lf 7969741114352389636108) (lf 98967120789636) (lf 98967120789636)) (lf 5302214727) (lf 16577650871)) (node (node (lf 9731940489) (lf 128650377510952) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 7969786163542802956324) (lf 1433647) (lf 1433647)) (lf 119311441748167) (lf 3326247)) (node (node (lf 118209782161559) (lf 13690945612) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 14832738461) (lf 3375461)) (node (node (lf 2214846487) (lf 7517028442) (lf 2214846487) (lf 2214846487)) (lf 12027736550504384708614) (lf 131407411765419) (lf 12214255627)))) (node (node (node (node (lf 548899) (lf 112159514902604) (lf 548899) (lf 548899)) (node (lf 53328528793625) (lf 7969714090555602108424) (lf 53328528793625) (lf 53328528793625)) (lf 1777873) (lf 130307833036972)) (node (node (lf 81000834017453136398098442) (lf 1008900880973791272) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 22542605918217) (lf 7969903243938975268876) (lf 22542605918217) (lf 22542605918217)) (lf 12396716465226540220432) (lf 3195139)) (node (node (lf 12013723795) (lf 8633995055385167888428) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 7969885257028256448574) (lf 16040583343) (lf 16040583343)) (lf 53332287348761) (lf 3309885)) (node (node (lf 1677893641) (lf 819290) (lf 1677893641) (lf 1677893641)) (lf 12752142490) (lf 53332555800609) (lf 3359091))) (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505688) (lf 6493920523659648335884) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1053954476615417994) (lf 1657386792662171728)) (node (node (lf 385055) (lf 13690830888) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 6494001593950499291158) (lf 129204227498147) (lf 129204227498147)) (lf 14295916691) (lf 3162383)) (node (node (lf 86321931657349) (lf 112162266251316) (lf 86321931657349) (lf 86321931657349)) (lf 1482931) (lf 14564368537) (lf 3375437)) (node (node (lf 7969714099905612644488) (lf 1008918473160212556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5033746499) (lf 1859683) (lf 3359103))) (node (node (node (lf 13221666949) (lf 963853889181499416) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 7453178237092054122508) (lf 15235113123) (lf 15235113123)) (lf 130306155323533) (lf 958565)) (node (node (lf 1695903) (lf 116554944118824) (lf 1695903) (lf 1695903)) (node (lf 90673421238057828838834188) (lf 7453367395972985421850) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 990910679573217428) (lf 3244315)) (node (node (lf 1237015) (lf 1008905279289163828) (lf 1237015) (lf 1237015)) (lf 12148162724) (lf 6241869853) (lf 3342681)) (node (node (lf 88521223397517) (lf 1008922872280514644) (lf 88521223397517) (lf 88521223397517)) (lf 13758931139) (lf 13208400242012121219142) (lf 1105960))) (node (node (node (lf 9740061028098951421958) (lf 117658213859356) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 56628003282983) (lf 7305676342096147333132) (lf 56628003282983) (lf 56628003282983)) (lf 7449731143) (lf 17181884632)) (node (node (lf 10805715081) (lf 8264952087519248678956) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 7969786164642314584102) (lf 7449485359) (lf 7449485359)) (lf 119311441649815) (lf 3260715)) (node (node (lf 7895918115861830975622) (lf 128656551526476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855784546461073558) (lf 6510338135) (lf 3506533)) (node (node (lf 4228112411) (lf 666609718516678668) (lf 4228112411) (lf 4228112411)) (lf 14430101703) (lf 1062978719843958954) (lf 737287)))) (node (node (node (node (lf 1335429) (lf 116554273030155) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 7010510420318724866056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1663051) (lf 7584211047)) (node (node (lf 112711552835717) (lf 963869282075574312) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670245) (lf 8781650055176219508748) (lf 3288670245) (lf 3288670245)) (lf 15101206735) (lf 3318163)) (node (node (lf 1220629) (lf 8634031084182186917932) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 8781623061066245931070) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 123709622509781) (lf 3350935)) (node (node (lf 48930482233353) (lf 15033204832) (lf 48930482233353) (lf 48930482233353)) (lf 4094074925) (lf 12986944728738600452128) (lf 3539315))) (node (node (node (lf 4630585349) (lf 83570400231448) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 7453151215494289850380) (lf 1335331) (lf 1335331)) (lf 44535388921869) (lf 974931)) (node (node (lf 1187979) (lf 15033172008) (lf 1187979) (lf 1187979)) (node (lf 15771984035) (lf 8191102048734865047574) (lf 15771984035) (lf 15771984035)) (lf 1744981) (lf 3293455)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (lf 12282388643) (lf 1777817) (lf 3211601)) (node (node (lf 972865490711117960) (lf 1053954470105088076) (lf 972865490711117960) (lf 972865490711117960)) (lf 14161584323) (lf 7181492323) (lf 3473791))) (node (node (node (lf 188423) (lf 810733698323644444) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 6272613637970259607564) (lf 55528357437477) (lf 55528357437477)) (lf 8707854109071898132620) (lf 974951)) (node (node (lf 1140957193) (lf 117654589980712) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 7010510433512864399392) (lf 95119232770189) (lf 95119232770189)) (lf 1761367) (lf 3178785)) (node (node (lf 84023517438318590189256710) (lf 123157516910646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 6241820749) (lf 3473755)) (node (node (lf 121506840682637) (lf 117654455795798) (lf 121506840682637) (lf 121506840682637)) (lf 13758931077) (lf 13355938164705535475786) (lf 11543085067))) (node (node (node (lf 106507) (lf 10469818396) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 8191120057635816423436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14966989007) (lf 1711431637323710524)) (node (node (lf 14027071633) (lf 819749696221659180) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 8781505954281794551846) (lf 4228243495) (lf 4228243495)) (lf 122609976533143) (lf 3506477)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 1107989974220062870) (lf 123160269340878) (lf 3457383)) (node (node (lf 6375858207) (lf 7453115184498247565320) (lf 6375858207) (lf 6375858207)) (lf 14564335815) (lf 7315742821) (lf 819211))))) (node (node (node (node (node (lf 286725) (lf 15704342539) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 6124994647185017716744) (lf 10671579287) (lf 10671579287)) (lf 1630345) (lf 7584194605)) (node (node (lf 1269899) (lf 85768618590236) (lf 1269899) (lf 1269899)) (node (lf 819750800901554310) (lf 8781505939988143390732) (lf 819750800901554310) (lf 819750800901554310)) (lf 14966972615) (lf 7449862207)) (node (node (lf 1812111379) (lf 123156845821996) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 7969903260431649685546) (lf 12819243183) (lf 12819243183)) (lf 9076798002144061571222) (lf 3260721)) (node (node (lf 2214797335) (lf 14362034262) (lf 2214797335) (lf 2214797335)) (lf 171527438237720) (lf 122609909481630) (lf 3506539))) (node (node (node (lf 1204363) (lf 123154631229530) (lf 1204363) (lf 1204363)) (node (lf 123705863954589) (lf 8781505937789120135176) (lf 123705863954589) (lf 123705863954589)) (lf 99740291233317385855918090) (lf 16040935630)) (node (node (lf 139275) (lf 98963563118632) (lf 139275) (lf 139275)) (node (lf 58827026571307) (lf 7010483405318030360596) (lf 58827026571307) (lf 58827026571307)) (lf 1728595) (lf 3227913)) (node (node (lf 83418980732527781374738436) (lf 1053936877919043628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 8191327257303536304202) (lf 97318457409680) (lf 97318457409680)) (lf 1777879) (lf 3260743)) (node (node (lf 119307280507029) (lf 15704342628) (lf 119307280507029) (lf 119307280507029)) (lf 1432179319744348190) (lf 123709622460577) (lf 3375485))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 5682272791614206427148) (lf 11476967587) (lf 11476967587)) (lf 114912724082885) (lf 2023651)) (node (node (lf 1302667) (lf 954875276826345512) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 7969849206241004863510) (lf 26941055131661) (lf 26941055131661)) (lf 102762974726248130400632900) (lf 3162391)) (node (node (lf 117110136283269) (lf 8265060178308352278580) (lf 117110136283269) (lf 117110136283269)) (lf 4094074931) (lf 12765570287955624935450) (lf 3424597)) (node (node (lf 10537361555) (lf 963886875335639124) (lf 10537361555) (lf 10537361555)) (lf 14161633475) (lf 13134604257418382426148) (lf 10200743947))) (node (node (node (lf 1368199) (lf 1008892084880736284) (lf 1368199) (lf 1368199)) (node (lf 810742502000967812) (lf 6272640659568023879692) (lf 810742502000967812) (lf 810742502000967812)) (lf 5436465223) (lf 7986667575)) (node (node (lf 3288604689) (lf 7517012008) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 6494001601647080685604) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 52232641372183) (lf 3227943)) (node (node (lf 118207768879251) (lf 100063075057718) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 15101304989) (lf 3408225)) (node (node (lf 990879889489035404) (lf 123152148201562) (lf 990879889489035404) (lf 990879889489035404)) (lf 56630687948871) (lf 130307900137643) (lf 12080701492)))) (node (node (node (node (lf 548875) (lf 1138800) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 6272586614173472079880) (lf 14966579351) (lf 14966579351)) (lf 1777861) (lf 15906726093)) (node (node (lf 42334217805837) (lf 11543085096) (lf 42334217805837) (lf 42334217805837)) (node (lf 819750800901554310) (lf 7969885229540465754124) (lf 819750800901554310) (lf 819750800901554310)) (lf 62128917192783) (lf 210014103650366)) (node (node (lf 12013707411) (lf 11543642156) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 8191327243009885143088) (lf 16040452267) (lf 16040452267)) (lf 1777753) (lf 3522869)) (node (node (lf 5972893719) (lf 128657222615126) (lf 5972893719) (lf 5972893719)) (lf 12819194011) (lf 53332690018337) (lf 3441009))) (node (node (node (lf 1597587) (lf 123152819290123) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 6051198665889813790732) (lf 123705863938193) (lf 123705863938193)) (lf 927853687049044106) (lf 16040706222)) (node (node (lf 385035) (lf 1008906378532012072) (lf 385035) (lf 385035)) (node (lf 11745468587) (lf 8781623037976501747732) (lf 11745468587) (lf 11745468587)) (lf 6107619411) (lf 3195149)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 123709622493337) (lf 3195211)) (node (node (lf 88520954912905) (lf 15704391786) (lf 88520954912905) (lf 88520954912905)) (lf 1597507) (lf 9445746397716005126304) (lf 3473789))) (node (node (node (lf 11074117765) (lf 10201382936) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 6272586616372495335436) (lf 12013854883) (lf 12013854883)) (lf 130305886871693) (lf 1859763)) (node (node (lf 1433735) (lf 112156897542184) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 7231889373497756303386) (lf 26941055082509) (lf 26941055082509)) (lf 117112149942421) (lf 3293463)) (node (node (lf 7822230218758660702340) (lf 963869283820683316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557072917) (lf 6510321755) (lf 3408215)) (node (node (lf 85837127663781805736280084) (lf 116555749474388) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042021443) (lf 56631493189671) (lf 10469212171))) (node (node (node (lf 9739988966106397196292) (lf 98966515908636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 810742502000967812) (lf 8191102043237306908684) (lf 810742502000967812) (lf 810742502000967812)) (lf 6375989323) (lf 2105591)) (node (node (lf 10805715085) (lf 6715425585324827770924) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 8191147092427720228900) (lf 3288719403) (lf 3288719403)) (lf 122610110881991) (lf 3162411)) (node (node (lf 118209782145171) (lf 123158993305676) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 1826911) (lf 3391845)) (node (node (lf 4228128799) (lf 128650377511002) (lf 4228128799) (lf 4228128799)) (lf 12027736550504854511622) (lf 1071986469458690250) (lf 13690830859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 6125057697579801018376) (lf 53328528777241) (lf 53328528777241)) (lf 1712265) (lf 1957999)) (node (node (lf 112710479126669) (lf 819754091852234792) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670247) (lf 8191264172823892541452) (lf 3288670247) (lf 3288670247)) (lf 12396716473473078771728) (lf 3227907)) (node (node (lf 14161207443) (lf 918828889500385324) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 8191246185913173721150) (lf 1450033) (lf 1450033)) (lf 53332287332377) (lf 3162431)) (node (node (lf 48929945329673) (lf 835674) (lf 48929945329673) (lf 48929945329673)) (lf 12752076954) (lf 53332287299617) (lf 3391859))) (node (node (node (lf 872488965) (lf 819738698689347608) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505680) (lf 7010429357724455305228) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1053955576127045770) (lf 1657386792662171696)) (node (node (lf 647199) (lf 14227767336) (lf 647199) (lf 647199)) (node (lf 15772000427) (lf 7010510428015306260502) (lf 15772000427) (lf 15772000427)) (lf 14430134467) (lf 3211535)) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 1843417) (lf 3457357)) (node (node (lf 972865490711134356) (lf 112157031874636) (lf 972865490711134356) (lf 972865490711134356)) (lf 5570617411) (lf 6913040483) (lf 3383707))) (node (node (node (lf 13221798021) (lf 8265105198911463276568) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 7969687071156861091852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8707854109071898132676) (lf 958549)) (node (node (lf 1695919) (lf 117653784674344) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307602444) (lf 7969903251635556663322) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 972894631594852500) (lf 3277083)) (node (node (lf 30238650343447) (lf 98963563528244) (lf 30238650343447) (lf 30238650343447)) (lf 12148162708) (lf 6510321749) (lf 3359067)) (node (node (lf 86322065875085) (lf 1053958868151615572) (lf 86322065875085) (lf 86322065875085)) (lf 14295802051) (lf 13208400242012121219110) (lf 327691))) (node (node (node (lf 10268844169) (lf 10469720092) (lf 10268844169) (lf 10268844169)) (node (lf 56628540153895) (lf 7453250294686092181516) (lf 56628540153895) (lf 56628540153895)) (lf 7449862223) (lf 958525)) (node (node (lf 11879456905) (lf 810742498443296812) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 7305766428382346068006) (lf 3154468903) (lf 3154468903)) (lf 122609976631495) (lf 3309867)) (node (node (lf 7896026202252887867526) (lf 13691125836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1107989974220161190) (lf 6510338079) (lf 3359079)) (node (node (lf 6375596059) (lf 5460866824533992112136) (lf 6375596059) (lf 6375596059)) (lf 963883583311200390) (lf 1071985919098699946) (lf 737291)))) (node (node (node (node (lf 1597573) (lf 1008922871206674443) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884652048) (lf 7969741112153366380552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 58829979623499) (lf 7584210991)) (node (node (lf 112711552966797) (lf 98962086723624) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786647049) (lf 7010438369321756573716) (lf 26940786647049) (lf 26940786647049)) (lf 15101206733) (lf 3350935)) (node (node (lf 46730922074131) (lf 954857686519414828) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124826914795126800) (lf 7969930296323065118788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14564384981) (lf 3547567)) (node (node (lf 5972959257) (lf 15033221216) (lf 5972959257) (lf 5972959257)) (lf 4094074909) (lf 123710025179345) (lf 3252619))) (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 7674512144379207122956) (lf 2617548835) (lf 2617548835)) (lf 42336231399437) (lf 811091)) (node (node (lf 1187975) (lf 819240) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 8781397859094644441110) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 46734814781461) (lf 3326223)) (node (node (lf 117110136316053) (lf 12080414772) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 51133398212635) (lf 3244369)) (node (node (lf 1269787) (lf 112157703045196) (lf 1269787) (lf 1269787)) (lf 15235326147) (lf 15772442819) (lf 3506559))) (node (node (node (lf 319495) (lf 10469310492) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 7453205258689818394636) (lf 55528894308389) (lf 55528894308389)) (lf 8707854107422429315212) (lf 974935)) (node (node (lf 3288473613) (lf 123151745499176) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125925) (lf 7969741125347505913888) (lf 130303739125925) (lf 130303739125925)) (lf 48934106587207) (lf 3244321)) (node (node (lf 84023517546404981246148614) (lf 12214632502) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3691405351) (lf 6241820701) (lf 3490139)) (node (node (lf 720662262378037388) (lf 117654590013526) (lf 720662262378037388) (lf 720662262378037388)) (lf 14295801989) (lf 13355938164705535475754) (lf 918828887084204043))) (node (node (node (lf 221195) (lf 10469900316) (lf 221195) (lf 221195)) (node (lf 88859811120682653817520134) (lf 8781415867995595816972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16040730831) (lf 2105581)) (node (node (lf 14027202705) (lf 112161729380396) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 8191327237512327004198) (lf 7449468967) (lf 7449468967)) (lf 135804653068439) (lf 3522861)) (node (node (lf 18143619768341) (lf 14227898452) (lf 18143619768341) (lf 18143619768341)) (lf 3691421737) (lf 1008928926440472734) (lf 3359083)) (node (node (lf 10805829787) (lf 5534689829625983565832) (lf 10805829787) (lf 10805829787)) (lf 1712327) (lf 7315742797) (lf 1138788))))) (node (node (node (node (node (lf 548869) (lf 917511) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 6493929528659879837704) (lf 12819095707) (lf 12819095707)) (lf 14564335813) (lf 7315693645)) (node (node (lf 1400971) (lf 1008892085149630492) (lf 1400971) (lf 1400971)) (node (lf 95668720124038) (lf 7453367388276404027404) (lf 95668720124038) (lf 95668720124038)) (lf 16040714439) (lf 210014640652382)) (node (node (lf 1812127763) (lf 11543543852) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 8781623050071129653290) (lf 16040468655) (lf 16040468655)) (lf 9076770979996205891734) (lf 3309873)) (node (node (lf 48930482233367) (lf 123159664394326) (lf 48930482233367) (lf 48930482233367)) (lf 1405152774043533336) (lf 1843297) (lf 3285391))) (node (node (node (lf 1335435) (lf 128649974726667) (lf 1335435) (lf 1335435)) (node (lf 123705863954585) (lf 5534689831825006821388) (lf 123705863954585) (lf 123705863954585)) (lf 99740291233317385788735498) (lf 16040935598)) (node (node (lf 253969) (lf 12214255656) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 7453250299084138692628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 5839167571) (lf 3260681)) (node (node (lf 83418980840616371656237060) (lf 94565517000748) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318457409680) (lf 8781623067663315697738) (lf 97318457409680) (lf 97318457409680)) (lf 14564384921) (lf 3293511)) (node (node (lf 88520954929289) (lf 917604) (lf 88520954929289) (lf 88520954929289)) (lf 12819292335) (lf 9445746397716005191888) (lf 3391869))) (node (node (node (lf 11074084997) (lf 10201284632) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 6272568601973985820684) (lf 12013838499) (lf 12013838499)) (lf 114912724082829) (lf 2023635)) (node (node (lf 1433739) (lf 963882476215304232) (lf 1433739) (lf 1433739)) (node (lf 33538124898341) (lf 8191210135125922136086) (lf 33538124898341) (lf 33538124898341)) (lf 102762974726248130400632852) (lf 3211543)) (node (node (lf 6641530511650192507012) (lf 954862083760619572) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187605) (lf 12765561280206010400794) (lf 3473749)) (node (node (lf 711654513434574986) (lf 1008922871206723668) (lf 711654513434574986) (lf 711654513434574986)) (lf 15235375299) (lf 13134604253569890156580) (lf 954846689523597323))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (node (lf 98967590576290) (lf 7231871351402665394188) (lf 98967590576290) (lf 98967590576290)) (lf 6376005711) (lf 2023639)) (node (node (lf 5436088337) (lf 128649974825000) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 7969759141945038684196) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038939215151174) (lf 3260711)) (node (node (lf 100615985504407) (lf 116561923440716) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841255) (lf 14832804045) (lf 3490145)) (node (node (lf 1302559) (lf 123152819290202) (lf 1302559) (lf 1302559)) (lf 12027664488512300269574) (lf 131407411962059) (lf 12080021515)))) (node (node (node (node (lf 286739) (lf 954875276826345483) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 7453178234893030866952) (lf 14966841503) (lf 14966841503)) (lf 14564237449) (lf 15906726061)) (node (node (lf 80999653353768227677749252) (lf 963864884028997672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663461) (lf 8191246158425383026700) (lf 26940786663461) (lf 26940786663461)) (lf 62128917192781) (lf 2105569)) (node (node (lf 14161191059) (lf 8265060173910305767468) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 8781623053369664536624) (lf 12819226791) (lf 12819226791)) (lf 53332287348821) (lf 3178809)) (node (node (lf 2214797333) (lf 14362214486) (lf 2214797333) (lf 2214797333)) (lf 12013887643) (lf 53332689952801) (lf 3457393))) (node (node (node (lf 1597603) (lf 7517011979) (lf 1597603) (lf 1597603)) (node (lf 123705863905425) (lf 6124985642184786214924) (lf 123705863905425) (lf 123705863905425)) (lf 8634004080183119200394) (lf 131407344681134)) (node (node (lf 647179) (lf 100062403674152) (lf 647179) (lf 647179)) (node (lf 129204361732267) (lf 7010483406417541988374) (lf 129204361732267) (lf 129204361732267)) (lf 14430150867) (lf 3244301)) (node (node (lf 117108525670547) (lf 7896026217641687826484) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 1777877) (lf 3244363)) (node (node (lf 119307817394325) (lf 954875277229064268) (lf 119307817394325) (lf 119307817394325)) (lf 4765294659) (lf 9445746397715736690848) (lf 3506557))) (node (node (node (lf 13221601413) (lf 128653061865496) (lf 13221601413) (lf 13221601413)) (node (lf 15235080355) (lf 7010456379322219577356) (lf 15235080355) (lf 15235080355)) (lf 130306155323589) (lf 1728691)) (node (node (lf 1695879) (lf 963886874261880872) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 7453250302382673575962) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 121510330671253) (lf 3326231)) (node (node (lf 7822230220957683957892) (lf 1008905279020679220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93091568025196665124454420) (lf 6241869909) (lf 3424599)) (node (node (lf 85837127663780156267462668) (lf 1008922871475208276) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 55531042086981) (lf 61029808136231) (lf 10470121500))) (node (node (node (lf 9740061023700435124228) (lf 112160655638556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 98967590576260) (lf 7010528436916257636364) (lf 98967590576260) (lf 98967590576260)) (lf 7449731147) (lf 2023641)) (node (node (lf 11879456909) (lf 98967589650476) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 8781650068370359042084) (lf 3288719399) (lf 3288719399)) (lf 122610110881943) (lf 3195179)) (node (node (lf 118209782210711) (lf 13691027532) (lf 118209782210711) (lf 118209782210711)) (lf 135802505322663) (lf 53332690034775) (lf 3424613)) (node (node (lf 6375612447) (lf 123152819339360) (lf 6375612447) (lf 6375612447)) (lf 98531217821735768159698950) (lf 1071986469458690218) (lf 14227767307)))) (node (node (node (node (lf 1138821) (lf 1008918476045942860) (lf 1138821) (lf 1138821)) (node (lf 53328528744465) (lf 6493992579054663139336) (lf 53328528744465) (lf 53328528744465)) (lf 1777801) (lf 62129856929895)) (node (node (lf 95118293049477) (lf 12080021544) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786663433) (lf 8781559983183671934988) (lf 26940786663433) (lf 26940786663433)) (lf 14027448525) (lf 3252619)) (node (node (lf 14161240211) (lf 7896161321232462676012) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 8781560010671462629438) (lf 62125695672361) (lf 62125695672361)) (lf 1549291054346977304) (lf 3244351)) (node (node (lf 5972893717) (lf 15704342618) (lf 5972893717) (lf 5972893717)) (lf 11946770586) (lf 12986944728738600517712) (lf 3424627))) (node (node (node (lf 1409359877) (lf 10200875032) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821472912) (lf 7231790286609372577804) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1679437) (lf 1657386792527724592)) (node (node (lf 647215) (lf 14362001448) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 7305658333195195957270) (lf 11745452195) (lf 11745452195)) (lf 14430134419) (lf 3244303)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 15101272217) (lf 3490125)) (node (node (lf 972861642219094152) (lf 112157702963276) (lf 972861642219094152) (lf 972861642219094152)) (lf 13356277955) (lf 7181475939) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 1008889885857890328) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8191048000041778364428) (lf 1351717) (lf 1351717)) (lf 8117504253868195217548) (lf 958517)) (node (node (lf 7600842271574581133446) (lf 1008923970718318632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 8781623041275036631066) (lf 97318390292645) (lf 97318390292645)) (lf 990909030104334484) (lf 3326235)) (node (node (lf 47832447000599) (lf 112162400469046) (lf 47832447000599) (lf 47832447000599)) (lf 99517749035156) (lf 6510321741) (lf 3391835)) (node (node (lf 121506572230805) (lf 116555749572692) (lf 121506572230805) (lf 121506572230805)) (lf 117111747289283) (lf 1925227) (lf 9328967720))) (node (node (node (lf 684626317392527492) (lf 123155772080156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 7674611223571009454092) (lf 56628540203047) (lf 56628540203047)) (lf 14027448523) (lf 893021)) (node (node (lf 14026940553) (lf 100067101294636) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 7969849215037097885734) (lf 4228243499) (lf 4228243499)) (lf 122609976631447) (lf 3375405)) (node (node (lf 7896026205551489900678) (lf 117661971955796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1107989974220161174) (lf 6376087639) (lf 3408231)) (node (node (lf 4228112407) (lf 5682227753418909384712) (lf 4228112407) (lf 4228112407)) (lf 14564253893) (lf 1941613) (lf 15033171979)))) (node (node (node (node (lf 1138823) (lf 1008923970718318603) (lf 1138823) (lf 1138823)) (node (lf 10625756950164884619280) (lf 7453250292487068925960) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 58829979607107) (lf 7449960551)) (node (node (lf 6346382602072256233604) (lf 1008905279020367912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2751766537) (lf 7969669061156398088212) (lf 2751766537) (lf 2751766537)) (lf 14027432081) (lf 3482023)) (node (node (lf 29139004497941) (lf 963864884297777196) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 8781623064364780814404) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14564384981) (lf 3162439)) (node (node (lf 5972893705) (lf 128657893703776) (lf 5972893705) (lf 5972893705)) (lf 4094009373) (lf 123710025179297) (lf 3449251))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 2885984291) (lf 7969660049559096819724) (lf 2885984291) (lf 2885984291)) (lf 44535388872717) (lf 811059)) (node (node (lf 1302673) (lf 835624) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 7969786155846221561878) (lf 1417261) (lf 1417261)) (lf 51133264076821) (lf 3195157)) (node (node (lf 99516339626117) (lf 12080431156) (lf 99516339626117) (lf 99516339626117)) (lf 1466531) (lf 52232909840411) (lf 3342673)) (node (node (lf 10404098780955983101962) (lf 1053954470507790412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 13624729795) (lf 15772442787) (lf 9060024331))) (node (node (node (lf 581639) (lf 918820090991149084) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 6272631652368769122316) (lf 55528894341157) (lf 55528894341157)) (lf 8707854109071898083468) (lf 974903)) (node (node (lf 2214731785) (lf 6711623720) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 7453250305681208459296) (lf 130303739125901) (lf 130303739125901)) (lf 52232775721031) (lf 3277089)) (node (node (lf 84023517546408279848181766) (lf 12214648886) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4228309031) (lf 6241755165) (lf 3539291)) (node (node (lf 990879889489084564) (lf 117655261102166) (lf 990879889489084564) (lf 990879889489084564)) (lf 117111747289221) (lf 13355938164705535279146) (lf 94564040146955))) (node (node (node (lf 352267) (lf 954848889621086236) (lf 352267) (lf 352267)) (node (lf 88859811120685952419553286) (lf 7453277316283856453644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 13893198023) (lf 2105565)) (node (node (lf 7674638256168252833928) (lf 116559775957036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 8781623047872106397734) (lf 7449600047) (lf 7449600047)) (lf 135804116066455) (lf 3178801)) (node (node (lf 1677910037) (lf 14227914836) (lf 1677910037) (lf 1677910037)) (lf 3691421721) (lf 123160269340830) (lf 3391851)) (node (node (lf 10805829783) (lf 7010429355525432049672) (lf 10805829783) (lf 10805829783)) (lf 14027382921) (lf 7315742765) (lf 1106022))))))
set_option maxRecDepth 524288 in
private def p23679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b41184c5b80c607fc0d3817098b31844171470185e2039418c46d580fe07cc36a81be8ddf1c043774c1f8b3e08ca1fac06707e92ee614b8bb88de72f8c38b46d585561bcc36a47198ec21c625dcc0e1183d1b9617d805d03e60e943728bb8978f0d8c5e346e58dca1e7438b491f8ae6247a398c71b0e612dde0238b7680ef011403b4c5786c60a544534be7882e06d2374c01517ce1ba262ac10302fa0562629c0850412312a628c1ff01ad313e1218268989b03d461cc30306512f2e5e582aa8d7330e411b40b98d7202e229bc5370b61312e07e8c4988f6035a03bc1a300ed311e1838328988b18c42494c4380fe2d12620c71f0d4130fe26d8584981b303410f4bdb97b602e25f0c2f5177123ae07e87228e5b1e8c3964723810e0c0406b4431811210c2359c29900b202e435987a10d4201bc002826e8d6f02e45f0815a80db02e435986b70f421e74350872300da001c1f34435811210d2474c8e90c3e23aa61ec0650606035a619c1f300fa30ca61dc0c301aa0c8261cc587092930de23d8584986b0d945e34c33820e0d945a24c31893e035a617c0c30651024601a809097db118c02c8bec985b02e435987a10e72124a5dfcbbf017130ae02c800700d91af635e80b8985301640c1815a984f02fc0688320984b1a9439e4c238d6602e2039c05900e5308605c86b30f421a84037426f84de09ea60fc189178d1e563d487950c85307602c8293007201aa60dc6a50e052ed65da80729833060c06f829705de2f1a60bc05900d9305602c803b00d92fa62c78494978f01645f487610dd209e40078005178d2fa602c86a90d9a2fa25edcbdb04fd304e15f83208deb1d8437a4c1180c6083427781728e531c6c39446b58d6a02e2357c6a50d5d303e2a684ad0ade150a142c06505090a9e03f82a6981b2f8c36e46f38f0e1bca605c49b0b611ac637a87610d612f9e3b08698819702fc0658be6850b0c0c1424c098f6e1d5e3d487568d771aec05c47438ea21da43de46ff8f521d0a376c6ff0dd92ece32e85730d151afe0768bb28d471afc3d186a297a703cc5e94c0788fa035a602c4890b011a76075869c979702e45e586ee98071e843764c018b3a141a5ffc2410b9e0a025fec79d0dc92fee36e86a58f3a1a925a2c05b01722f840b045a581f6169411b46ad8f461ab23c9c6430cf62d143c94bf98d161ece33d8b450f652fbe59b876a978317143218bc10ed52f7e3d186ee97b72f7c37246e180ba2fba34ec0830086027a34dc72901721a7435e46918dc21ba4348869b0d421c9c5ed4bf78d6e02e25edcbdb00dd2fd61d780b907d21adc5f9c79d0e452fc637487610e4d2fbe120827a97db0ecc1f44beb876613941f746c983122f6234bc05b01c20a840c480b90d661adc34886970d421b245f4c06b0006056218ec31d01711c063d1870097cf011403b4be5811211dc06b4bdd97ba02e25f1c79d0d912f863648bdf8f3a1ada5eec6b916d6056218ec6bb063a1c1e34d870697b7001c1f44bb3810607645d946c58f421b125ecc06b176b02e45da86a097af1e1c36a4bc397861b825eac1f102b12f4e0d3807697a31e843704bcf80c201da368c7a30da11c7e3d0871e979b02e43688bcb8f461ad25dfcbbf0d75086602e829504f2086437087a10db52f2608481708d971b2c3c386e6978f05640358bc58d8a2f0e3d086a097831ed43c94b6181122d825dfc279177b1a6c3744bbb8f6e1dfe3d4877e84df1ba405c869b0d75099e133801b04dd2ee612082788dff1a4437f8318976f0c6405c86ff176b1e843594bb38096027a5d8c065061e0a161218284975f01941878243050d1e3e31a869f8d3e1e3a5d6c3d91757159c2684ba98a3e19ca5d3c24d049e19425d2c16b06f11c263d48708974704d45d0c33106a92e3e06a85828b3719ec2cd8b8f0f4d2e7e3348672973b2d8c0184b9b809a09a25cac4af0a3e2e525ccc65f0d152e5e09a8b92972b050c2694b9386660d525c8c5970e862e3e3d48764971b12bc2908569026e134a5c5c333027a0d523cbc7970c851d163cf8744971301441344b878e821d563da87548e971ed43a54b8587260e5419f82bc8e171e7c38545c1805600b42e04b838cca144c0ab84e897030c2415e4b7f8d0e18cc3d987b50f112df61238245072d2dee1c98397010e091418582bc96f313ec27a811896ef018407a80768a130efc2844b75811211fc1df843496e7051c015826a96e302fc061858096df121410684fb0af91c563d0871496db1c945b5c7870d952da6199835296cf080c2c040cf8192033c01845cb8ca6172c5b2c67b0ede1e7c3d54b63848e09243284b61890210d25afc48901ad2d7608784b896b7158c22d4b598c8a192c2824b5788f62d56101857c86a300b41dd83bd029e0d443284b538212052211cc56308bd08ce11c80bf04652d461948b4f81a208d25a6c12904c200c22bfc3070c591426044847f0859140e28486470a05111604483b9088915ee2bf80d30af52d2e23d8580888b111423b842c969315ac3414b478cf61d545a2c7b50f492d0e2fe841d0bbd1db63d4876c859f0b3c5a0c67b0df21e443d64b3f8c22158c3414b3d8aa210742a34b3b8a9a150a59cc49b0942035a59bc7b50f65045e08b81c6966b0e7c4864b33896212cc0184b3184960c241464b2f8a9a15bc596c4ad0a81) (q (ReplayFast.packedGroup 6 0x2f3a69dc6011a2934e625a84f90786194269bc3f1006134d62db85c8887710ec21c8a369a671d143c04ca7994e0f9a698ca3f0316289a697cc090a8517d62fa860d085934b607d80ed1479023e162808e8d6301440a6408f811e1ac41534c67807e319a695c0870616035a5bacb750a121a8e30685ee824b13040928c168207040c0838a28824b1a8c09246b780b61ada694c2c504820a9a693c0550061349606180c10c551bbe17683190dde0a9a691c2ed047e0b04154431f8c620c7a690c205022205e268fc5dd07460a8c1c8432b8eba1ef43ad877b0c32176c31c868686470cac06083229a3b15ac04e81e49a372cdc3434d198e8e1dc468a4d1786c22ae268ac5b50b89344e253850f098d34462ea87530ed5341e2538d069a1f1edc2da876d0b8919d633c8675178316d45e04d0d8ae62ecc685c5991a131d9c3de4d078a1e2ecc26387450f71341609a835482a31584268414b82a200640a54d038c321a22680c3a3176533fe1ec84d899cf181c6734cfd86160eaa67dc0f1094533e62688cf78c8e19ca67ac76f0f0118de3cc869f0c6d33ce07880a299e31d243d34cef8cce19ca676c68f0ce533ae2fd8cc299d30ccc1cb4ce7879e110a2a4c5770a91177e2fc85de99cb19ac1bb4ce3895e1352670c7450989337e3cc877b0bc1337625784d299b714ac2684cd98cd605ac1bb4cd7856a0e5a2efc6190bbd33563b0873299a715c42a24cd18e8a131a667c48f0c06110265ec54f19793336116822501ad332e09181ce99930ad42f74cc7856a0e42662c24505793306040807b1981330e040807f197d33062478440997f16dc2f04cbd8952151a65dc05d0e4e2fcc5de8bf7001609ea65cc08301da035a65bc5d50eea1a6265ac04f014108e62188435077208e2620c3e9188201ba659c48503fa13d408b822d0af932c610180fb18911e8602d84e50f422db40b04caf85e20e92656c2f10e331aec38c83a4995715940f24ca980760fa4653cc41182d329654b85cf1511328e02180a09943044462d4c9f8c2211722d7c36102b116a62d7867f0b5132760fb836502b1326e0b8817909de06ea5dfc07d00ba0bec0f98bbe993307fc11b4c5f8b7e317a1e0c3c30782194264bc72907cd2f2e03f82f71795325614c8be0983b05342b481e0978708f460e8bc304f1324e1988352992303f41944c5d85ea3172647c0630416035a646c6ab0e7e1252645c20d02e1322600c8bce990f0d7c5f04c5180c631420dfc1f3037d32161d58c8386720e5a640c305041e312a5afc20f16bd31fe28e84af175931f62ca849098f70ebc1f34c79821205e263bc01307d131d62448c6896bf0c4c5af4c25984a1242639c47b0b0531c61b18bd498db1cac35e86a10e5231b2637cb6304d131b6037800707cd31ae272816098d30c4c3164c6789820492632c3b707e931761208c030555315626d83f498672ef4354807296a32d443784c298416308e084817098331a94039445181e211440514bff8c1e0b92376c07f058208fc37643bb877a0eec3284bf180d62f145ea4beb86260eaa5f4c0f3035a2f6e0228bce96e71e9c3b3859696a32ff45f04b4d83062f5259ac1d918b91b560bd807286f705cc3358374820b041436a437386e619241bd47b597e20fa23d8c6a500dd086607282188ddb0bb4376426f80ba09ba3d7c05d17b50d4602983508d23017c34847ad82722d3236ac2f70da91eae07184908f53119c5f447a585f630ca3d1c05f17fd1e862368bea8f3f01445b9479d81f22d423cbc1eb18a91e460f58c288f0f07ac60c409180f60242037c05900dd01ae02c806a80e3016403845c78ca6171a2e4c6530b9106fe03e81be84f3017413c42a980fe0aa20e0c07d03810fae02f83ea87d3017c1f4408f80f6023a211c08108450f9e02f83e687df017c1f743ed80be0fb213ec05d04f90a0602e828084f7017413d427f80ba09fa0b0c05b02c1056e02d815a82bb016c0ae415f80b6057a0acc05b02b110860408420884b0204212409380f6024a1a7c657069d132632a84c8898f195426342ab80fe0aaa213c081084d131632a84c48f072cd443e45c38ca6170a2e2c6530b8901de03180768efb1e7c3cb47798f3e1de23a7c79f0e9d1dbe3cf876e8ed31ea43d246958f3a1a52388c79d0e211b063ce86c08e571e84611471d8f421caa386c71d0e191bf638e86fc8db31c7436c47678ed21d9a3aec7690eb91d463b487508e931da43a447378ed21cda3bdc7910f051dd63c8877a8e6b1e4439a47718f221dc23b0c7b50ef91d4e3da87748e371c6c3a9473f8e361cfa1d0c76107411b7e3c386de8d271e8c349467b8f6219ea3d3c7af0cf51e963d3867a8f371e9433d47998f5a19ea389c7ab0cf5190e3cd86428d331e6432143a18e260e8200ac69900291a5634a80148d271a4c00a4be180ba2f825eac10700b62f52631c0eb00862f3a5e9c06117a52e562b48b949753199c5d44b81810e2e02216c0890859028e04180a2885f02242174433811210ca146c06505190a260328288850f0194143428b80ca0a2a15ec087057905c6031817082ef018c0bb417980c605e2050c0830141027e041809e82eb018c0ba417380c605ca08bc085022d071e04281c69663019459846ed8dda0aa2630c19b04352f260ff806303422f2262fc5bd00611be63c886f898bb) (ReplayFast.packedGroup 6 0x30ae2418ccc8d3711c434d45d38cb6174a5e3c0e31855037614c8bc6811f0374047431f81d20c7a6a4c05d1a91318606f8c6084a7148412947a183f21e825dcc2ef1771384e2fd8e12993303e464c469380ba1a4a6bbc54f1aed367e30c8d9e838307d40e0432b8bf20caa6a6c4731a9935161828d449aa3080c6a84dff81fa0c922d7c1f70b5d1526256854899a715346694cc18c0633026e8c2f7054d1ea607387a88f470be43d14cdb8ac2336a6e6c0551c05365e2318dfe9a6b08246fd4d138412071a661c56b1ba12fae2fd8d34905317e46cb481d841e2faa3f1c5551a251e5e02d87968123036c04847e186660e4237dc51f1b99148e3478522889b179422682df0df6028c00d801d057a035421747dd8b9e1a42220c44110151bee06080c3057a00bc21746f789120c3406b4547890210c2220c7e70a8e11043ee856d0bee01f404088050c1e1bec37b87551c711f76414860f1009151e2a387e68df701ec03f87e10fb5151e3ee86570bee020403d86fb103a183c41487990a8e1f8a414c39b0fb5151e22085470d0219f424588218a6a169a40ec44110091bee22087dd0bee330439987350eaa201430786fa8fc30b4c12f87fa8fbf02044108b2f104d1bee32b85f70df60e6c3cc46fb80fa020466987de8a8f1f7434085f7010201ec03f882b0c1e1f84414839b04be0b4c37b86fb0eaa1cdc22183cb079e20742a38cc309a1151e03e8081094a151c41144418fba17dc040807b00fe38d42f087850e6e1d7466084430882122c71d87fb0fee0f3c340867d0b4e14ac3f74e3b80fa02042b68e398a8a1fd271ac5b70ff5330e29a8829079e14bc40e47e38e6a11023eec7fb0fc61f7430887ec8fc7195c2fb807b00fe097c1cd8b4105a51f7632b85f70fba18343f18cc30b6e1e043bd876f1c6938de19c837499f31a0433e8cf89c6b1e641a485c49c6714742684e318a4e140a717c25b0c123452716c303051538ae015801904d501b60368001001a329a620c243051109f6620827c8beb17d42f74e2981c21a42038c3af00760a641b180710d421c7c5e883e9016e09fa713cbc5182d389632783789c470ccc1c94e2182ee31e40dd4e1f85821c0270ec483061a17ac314469198821a42038c18900e1386e11e829104f138662448e17841e16026d7c2411b5d3856028814e9c270f3c69a49bf9c2626fc3018601137526fe70989f10c0e26fa709c5f90bfa17ec4de4e118ac2134a4fec19713f9383e07a83289c1b0e5c16b8b7a9c17364431a4e098b2a1252703c23d05f609e2651c0eb1945381649183cf1231380e16b8e01848a09a26ffc3b108721082666c5eb086915e61158ccd0af205ca5c0c24b170137f617d835f0f5d37ee24085809bf318342de84290bd937de07c83289beb0224031837106d62e9c32883c70061189e10583aa8c4b189406a86269a2316d469d861b1a2137ce322864b174e2a7e1818286940328040c48a9e8d3701f402f84df03ea1a6c63d4df18c0e170a6dec5cf1b7937be2b581e49bdb159c26b4deb83a602826f4c54f095213126f3c59d0af935560f580e50d6d1bd615386f51aa937960fc8de389ca056a349c07f04821a4a6f0c3650f0d174e30d85d29bbf090413746e185ea1b825e1c2931785094e33582529bbb00441f74ddb8e4a2fcc5b58bf70012056a6ecc5b70bf617126ebc64b0c8a141a6eac5b50b85374e17d8c349ba3184404e845e9883004c0028c409b9f15345fc4dc58cd23712654c3af19513736333806700c612bc2834b7f8cb6186c3008b7e940706345014dcb85021b2c0b04dc99a361d8a6e3c2d706413716032806306620de26e1c0651b860a8414f8ae49b8701940308a1905362852615c6a70e4a30ac1f34dc183da32ba5e3c189178d1a46348827a9b7f08f46dec2fd04f536ee2b484d09b7312443d8c7b10e79112e2258db7877210b20e0c53f0381023e176808e820f07c408381609b6b03b40e9809e9b6712d46d8c3c70ca136be17a82809b5b07dc0b04dab8906179c1e3842e9b530194143802701ad369e257866b0ca136962978bac9b4716dc2e145ad8aca16b26d0c2011a55367e2fc85711b3e18f431d85db17761a1a6cfc5710bf20cac6cc4d078aaa341a6cec68103c2077c02580a29b3719ac2804d998a9a15c42a04d978c2e16ec2ed4d958c2202741724d938b8a36463b7878c959314cc339474b8e821d2c2744abd95920d7c55e47938b6a194c3c94d8f8a7619ca6c6cac706c62be2670c3cb19c1362e2928cee99e333c46bb4d898a6a19ca291c52319dd361e24e85b09b0b2cdc3444d838ad6116a6c0c11b042206d26bfc53109a535f630a86889af7046c0f1451b8ac2146c66e4d798b6e17126bbc5150952131a6bac4a70a22131a60ec083004a005c0428c1d03b900d601a806a9ae71e6434f86329ae314a46774d6f8f321dc42e14d6d8f661a226b5c5710a8535a63be87b89acf1a7c3cc4cd199a21c4a6b2ccf10989358e1848d6184960a1a6afcbc502b135761818d529ab7013c051425382d612bc26883f90a0d094612882530ca1356619f8d578ca2094c1cb4d5580fe0bb435d4d5384860a1a6a8c59f0b05353e23783b30b9e0fba6a6c5cf07d9352e040846d0e55352617d81fb17ed351e32d86889a8b03e410080d69a8703e46a0c20301ad34fe0798d3d808e))) (q (ReplayFast.packedGroup 6 0x3d1e49285f90bfe249a7a2c67d0ce53d0e2fd892496cb2d946d14133826602640f149cd8aaa15344e649c98aaa15344e44f4187ae3bb279fc65712061cdc4c94f3d8b76198c30b8f3b84ea175279bc92d112e0e0441f4f0f87b21be2786c56b1e5a3b9411b85a5029a0764061801d07b610d422b49b193623b42618c4831b6210d224bc4971861127e254849e9bd300bc25c449f96761d643a2884509523c3a04ac56b086a34ac04a849f08ad32fe7868f04970f095c5b44747883a0f3c6f48b870e8e06f43bd8cbf072d3a564be893511fe194c39b49139d2a244a79ac90304b622e276fced1072e00ac79a456f92ae25a42b78edf181d3cc625485550666046c09684c71e6206f479b4f3987820fd279bced1072e3cd601784b904a13cce3298e829e631d043aa8c0f12d1023e120808e9e5f141428384850b013cb60ef81e100960532794cf291359211628a850f10893cae08a81749e53123c4b94f27862e22d2597c3a305461f82495c92b165d3c963c686349e470c5c45c4f21862e18d278fc4b50ca13c7623b84309e3707541ab4f199ad63c5e0de83a31c453c4e0de8f129e1f3c3c2634f158f1218ca789cb7b16d13c463aa85429e1f046c1aa4b91972237a2786c7590e8a37a2785c5731cbd3c0e781804f03c53c06256856f170533f61cb8cfd072526c600d802b1e010b4e4d889d305a6271a68fc78b0f121dfc59b86870d1a18e468f4f098c32197c3434f078ed21edc343442f890210ba499ced912653b8e1228ee29d6706f46b54ead85463ab24d7ceb3135d3c162548b3a9e07077c0f180ed014526be78185570a9a26ba781c9b10aa2271a6b5c4a91ad53c060a68ef69b3303146cc401f810a007c7794b878a9e2e1a77fceed07210ade0118255056e035a77ec085004e3b4277dc3331df3050c1aa49498ae615c44a44cdf883a337a4a6cbb312993bde77283931deb08040ef4ef387260e540438eec9de302140438394983b02ec062823718393bbe0e28ed09ddb0cfc1a080309dd7021404181e29dd33ba41bf8383114d3ba6420837d106d3b9e11b81e09dcb077c0f180ed046d39e673c845c9dc70c0415e4ed9883a367a765c6190c653ac631d83a30bba2cec5a1c2a31d611be62b486f8967b15cc4c242d38c3210745a182d30bb60a8c1d1863d072a06f459e4e33895e38ca6ccc0d1041e2e126bdc3a30e15337e2a6879b0eaa1e643bd857119a636640de863d0c7617845fc82a31d951c2e334833919bd1be62998ed885a718642ed86390d11022e32b87130f321c2c37c834f05a6022c6bd4ee187361eca4e5c5550a9a272a76fc7590e9e2e0a68dc3b9086527c63cd865b0c3615cc68d492b8e9e1d62492c92b0c0a1804492492b93e218244954edd8096027a76dc39b12153b6609b84d89daf2cdc68041cd842a073276ac39b12113b4e1cd890493b715c44ed489384be09744494cdf99be0e42768c39707260c2c15e4e7781aa39da767c96b12da15444c8496b8a9a155c4b5489184be2242766c8750a9a21da765c3a307293b2632683909d8f154c2ac89908b931c2c3b7834f0b920f2c08d84d69d8b0ce41d3839090df21bc4b68ec38abe21da437c5570ab221ba760c3390cd2194274fce9f17763a8275fc54f0e6d3af62b281c7072d3aee12f825d111939361e28e4c9d3b3a744364867873a219a752c55d1d493ae61cd825f0b95393672685290a013ade1e785ca9acb181c1e78d649d6b153c2aa89909d43187c32d86868e6f0e6c75044c58e6e1d1c2624eb38a9e156c2aa89b29d6306f41ca4eaf8cce1942756c32d072d3a2e0e38e8b072932fe1518cbe9d571e6438987710e163aa61a7863f0b893a9e2b986869acb19546b248678736219a752c55510ed1906320834e9d4719ac0b585049c270e0c41e4cdf970238da39bc7711b4517f61e785fd0caa1e9c3898cdf0e6e1dbc22182c91c2536c61e28db09d43097c7414e958bf63a5274fc5bb0c3e176a6f8c3cf1be13a761cf88ee9d371c4c3b78df09d330e6c47f49bb8e1a0d3a489c9bb0c12181c48949bb924a182c4dd4e9784be384a74ac5ff0bfa2442749c97b0ab221c2748c0f101413a3e23b842e9d1b0efc23f842e9d17071c6424e898cba2fe2743c3971d0b0e4410381c69d0716dc2fd8e8196ca171273fc41309a139f606184349cf719742bb8bf89cf310d423b845e9cef034c1d549db8ae6276a73ac02d003a0532739c68f0d0539c672f89a89a3b34742cc4e6f896a00c265fc5fb197d3476108811b1a3939b62458cc29cd71d743de86869cd30a442ea4e6789921d243b94e658c9619142804e63840a398608881c68c8319042634d339a66131a72fc65b0c361a1a72ecd3b0c6a0a3c2ea4e5b93aa276272cc6670a4a140272bc3a906ed39564d6861b1351394e1ce887c93ab186c4ea4e5191860df44b14e4f85f603724f7c6190c3e27ba4ebc6190c3e275a4e0c5710ae62702726c3c5005a199c2858db3067205c24aac6190c3e2552725c0310682392625b8650881b10342d34b8789522e1c65e4e47966e2eca5c3cb870989391608483789c8700741354e419c4206e271fc49d104138f63bd87bb0d1138ee30d8d469c73180433d4cf599ea1712207c1b5081e06c271ac3db08bd337e2fd85b719bd36e6186862a999b038c6dc4c9b841a326a5e5c1f31795) (q (ReplayFast.packedGroup 6 0x24e2082c96b0ca6133408282130ca602544a0839b0ed21edc7384105872a240a04ac105073624ca045c015172e244c4b5808b172a025408e821391fa3b64485411d8ae217fc08e8973109e3ca41e78515172104762b883330c76041204ac5c91205022e4b58b97122613340458095172e26344278f29042e144c2cb81bd0ec63b5c7114095972e0ccc6cf841d12d23c4c10b408b899a194c481848d04261eca00ac015134e0054099808b132624f42b8854d0cae3b2c3b487b71cbe268a045c015026602545cb8b95134a241c4c9884b12fa18642b885150a4a0c8c45e8317161a2c3c2448e191b721f8200ac0151332022c2a68653128626b439b890c811700544d6856b026602545ca8b97066600544cc854d10a2260c04585710f6e3a844d541058a9a194c3b4879b0f6e1d543b085710b6e18643468eb10d0d022e37f87571aee35ac08d81bd1ded00563298133012a00545cb8b8d023a022c48588ef11fe16dc30c84a90df63aec484865b068a19d2045c5710a9a2e5c329856b026607241d082bd12820e6c12f867b0f361e6438687550ee235ac0de85c50c7218fc2dc8bf9069e041404542bd8ae2194c2db86190df60e6c16187891a3e2cdc19c8f09125904763298903132e047449c40158ca615ac0998095002a0af441e8903121623bc2a685b718fe23fc090841f1aee23dc3a083390eaa3acc4d842bd802a194c0998095057a15341d082cb1282213c1cd812119e10b2e2b58133012a005415e854d0ae20e8432985b70c32107c37d839b125a0ce416546fb8ae215343b4879b0f6e1d543b0868d1ad617741d18b42883f12a425d85710a9a197c78487b70eae1e546b5832d037a26c21d0c3a118fe26021d0cc7f1d290af63298997127231fc08ec9790aaa1cda00ac6530ad604cc04a866703920d0c1998b950df620f43ed87d91206242c47f85150a9a15c42db86191b3e0af420f81bd1e0a32fc3ac875b0eba0f443b787450ef61e9c6bc8d770bba0e8411f811d00291bee0998095172a17242b885ff0df6213c28a85250646230418b86251caa2c3a37dc133012a2e542e485710bfe153432986190df61da43cd87b70eaa3c6434646fb826617242b883330c771864165cd1f058716dc31a82c3059633d425c45ff8666260430c8d1f1e4e18d22e4c9970b6e186479a8d931e4618d215ecefd03be0e5c6ab811b0546129469984b8854b199c2b584af1c661bec0a08f411aad04ce49285f90bfe17ec49340958266269c0998095037a0a945cb89db120e264c49e863b0cae0af2152c9db1312085c4c94133812a06f42b582a5172e194c2e48943131e24344cc839b0265172626687f31202240c2e4890a8fe7133432987f30aaa15344bc8997091a24e437c87b704be0f2c3b68bea8fe713341ca863b0f361d546078b3b1ad612940a689768c770e6c49b89410b93197460786191cd50e562468ee112710a9604a81bd054a0e5224fcdc90b310e5648f8901121a085c48142a5812a06f415243418ae215cc4ef42a5899a0d0415285550a9a25e44cb848d0f6e1db477d893904be35e2152c341099a194c15287690f361edc3aa848d042e2cec4c6863b072912364c289970cba0e5630c8686854b0d04266839b04260a9410b8936868313344c7899910a212b460787590eba1d3c3de8b83176635ec4b142a5866613341098217093e0d540a18976842f19742568c0f0eb21d743a787bd17661a1c1d186190e1625845c1884e842713343f98985132e211c3fa865d0a2616dc30c86870f6e1ef43b6877f0ece12e42ed85990b2e0b1c1528213042e12345f586b50e5a365a099c54d168e303a04ac1331e8e04cc04a8b97127a195c76582bd93b626944c489a71326197430c854d1e0d04ce7a1809502660ce43348f0f1dbd04ce2bd8095068215ac0998b970b920e8c1c983950c9e0cb419f82a3057a0c340a6826d125d022e12f808a925f194c266892f11ee240448689031216197c5bd492f8736097c0458aef139618644e645c9812a0d042b585c8923f15c448f45c98ca6133459e85c91db6265c4b0854d0cbe2fe22e4c4cd0ca616dc30c868d0f6e1ee43bf84b905460e5c327832d0b9223dc48089030cbe12b43be45c98ca60e6c12f87690b9215542a6897886832e5c4a48341067219a43858edf07461be44a083cb1b461dac59b894d0c321a321a0cb9712920d041d18393065a24bc3298939128224b44a1893716f716dc78484ad1ad10d065cb894906822502497c65d0cbe24ba1a0c5b70ca624e44968943126e197c5cc8619095a1edc3bf87951d5a12e20a6c1371afd025604a864f0c920ccc1a0814c90a715c42b98852967b13344c7890d133219741cd8dce899b15c459e414d8ad630740ef8b7b0ad62eb40a6801d01320f6c7a28e7883bf077c2668ee496f730742b5852f1e1a3cb4266c0d104022e1204ac56b012a2dec5b48da51361132e71e84b98b6e177204aced10056191c1cb8b81012a034c67e817306f102562b58ef71da200bc01584b90996191c266814307260e8c1cb82a30046025479c8f490916391c49e865713b63b2c4c9854d1e8e3a244c44ecb8736241a723cf430ca63b2c4a08edb132e15343cd8e4713193b2e2db8ecb0bba187c30c89aa9d971e043b78d791d761dfc3c5877b0f763b2c4a64f49819610626abcd571da1) (ReplayFast.packedGroup 6 0x12742cd85e11c7e1924112856d091a106c2c281d301aa120422b83ab07b60f4c1c880cf054608ec193832f0b6e0b0c25482bd12190b0e49082c311f50cbe47a82c311d90c9e48e82c311f10b2e049850d0bfe005429182390266194c1658327054b18ec00a868f0aca04cc2cd8e3f0c9215b420d81bd132e12a42a782a4864f0b2c00a868f0aca12742cd85e11c7e192411582250ada106c0de81d30b0a035424083ab08ae0e441e582a3064e097c5f5876b0eaa1d8425c8619069e131419743278b6e0c9c2a7856f12850c9e4a882c312610b2e4c080150d1e159424e859b0bc238fc32482250836074c2c280d509020eac22b839107960a8c49a825f17d61dac3b089d7097108e6049850d002a12741658333002a159411c85b10b5219f41938cfd0b0a035424086651e362d6a11cc333002a1594112851319fa0d5c0e9866501aa16142d3867d0472116a332c3ab198a1f8231fc507191614022ffc0150aca0f6424e8bad09b212c42ff867d08be11540ec8b610b5117fe2b285b10b4e07645b084568a2708940e88cfc812717fc00a868f0a7a005434785ff173e024a24cc0150d1e2e7a049c0150aca39cc309868f0bfe024c20d84990a3638cc0e8844f889e16c224cc01501261a3c2b28e730bfe184c20d85130386161424c85b103a233dc708463b9db625022ffc0930a5600522eec0c1017e0eaa20dc0150aca33f46cc8225083516b611585b08a27159428981d10b5514f632486728a27136422785a6898b12a425389de88430c141d5441b88420782049c41b012510862b2868308a616b220dc0150c92166a049c2cb01250cbe2a785428597148c00a409381260b2a193c1c31b310a96788879a8427197420f86868127084c00a8327054a153c4ec89d501250a962a7801513061864049c54f0d1e10dc2b28587039214d424e8e3f0bc20a941018585090212242308b27165214f40748ad70922074c39d8a991e4e1ab40494327802a0cbc4f683270c3627a2197c015064e187c30c89ea864f1a3c2b28e3f0bc2080c2c2848509121204230849d0a6a10dc2c382a5164e2ca459180e907661244210872d0e750a9634785650a6a38fc2f08203045a161406a8489064e2c3a109c32f042600544c0841b0bb9084e00a8133065e084c152841b8cd212a43478565093a38fc2f0856d040633f42c281bd03a612042a1845719c21d62152c01502660cbc10984a91dbe070c3478565093a38fc2f0858503a6120415284c48427260c10986590c32106c48b85131389106e2bb85fd0d0e06f43db841b072d084e76f81bd0c3217f410989168bfb19742bb84ad1a5e1a1a2f0c68f0a6a361a2eec59b0029176e06185848b931a3c29c86728b7319a42cdc68f1b110cbe4cc8997058e240a165c0150aca184c73942bd8ca623dc4848901065e19941658617196e1e043c68633097218d413a82bc8adf250449f85138c2e084a288c245173513362a68992883f1d0c27443a182360e8220dc2a30efe12e21d0c3cb09b10b4e3358ba4858f186410942c38c323c245dd85dc857b03a437742a58796115a109c6090ca6084c3b4879b1d061e2c3b08635058212e2109c2c30f161db43bf8d79058e12e208ec2ed0de9005600a811d1335077e6c28788823b047400a899e823b0af415281df002a0e8408e8ecf0bf6084a08ec3a10bf6194c4d7811d121e38145b2411d8ca60e842fd89af0f321dc43cd87610eaa2cdc169841b023a1cdc4a2441b929e3a5c4d942d38bf60b4a152c015120a00544d082bd0ad6077c33385b70bf6005420f8b8d095e147c7198c1d09a60f2c09782a503aa070c4f78f2f02e22e7c33e8da30ed61db43b0878b0bb618cc20d848b08b5107e4c8865312f63afc49d42bd83be005415e8991172a107a15ec9051342186415e88ba883f107c2a7897a883f194c5c38e8283bf00540ef841e891b00ac777441f8bf624144c889871276268412f865d0aee022a1d0ced31275077e1998ef903be0ccc5cb8015074225ea0efc3331df215ac1998efd172e00544c8898712f621244d0854f095219742bb86190d0e1edc37f87571aea150c08d81bd03bd0e864c383a10a2221221d4c8cb0aa223721d0c9910e8e25b21cac76f1a750dfe12e8890869f25941bf885885970cbc332877c857b19e412d8d791b220b0a082c51f19b90256685868a811718643438bef1af1005600a808b132626944b78ed9134d022e00a808b012a194c489810512ea337c4d641058116041410bc94307362432109c6530ad238cc1e58b64823b10742fe4105972e022c00a8095020a2e544d6833312ea260c3a3851510a1041604a8b97066615c4082898d109e19742568513023a2e0c274896102a619a41bc835306aa0144627411d8cba15c43a687510eae1ef46078f170d15041604a80150ae22e5c19989130b6e041420e8e9f023a084c4af86690e160ea41a9835500a204b40b98c4f06f1084e2b8801512263a7c1998efd172e197c4bf85690286077c0de8cd30eb61d743bd87bd0bc22cbc345411d908a1d1a082cb970666210c4b48513020a255c334835502863cc44b3410592d212b42b8835b170615bc3a881bd0f7a340471140959332022e00a808b122625ac082811d042615c4329809512e62504794839b04be1da42cd87650b2e06744278b8d1d6e260208ec9971e7e)))) (q (q (ReplayFast.packedGroup 6 0xa5c3ee4c8b88d6119451d8a3d0112247a61ac07313e92ac65138d311869280610881eb03d2289c5148def122d1ed663a8a3503e607dc5148a27122e08b469a4221882228dc2028415147228042e783af0f6a01fc17e85cf0f4611cc1ad89d51456104451b83af00ba0e0420a8417147a28fc1f4859501ce1c945f986df17ee08840f781e90392290448b8a288e03173c1d7847307dd087638081ed0439284e23480e3054218c4646807289e301440a444eb89e213ac32844f589ea13e45d34a039406284c0c48ab09407067c50144ff89fe1942642c45119c914163358504990715ac22a4aab887e2aac21e8a3c887f10fc21c8a3a932f0bc449947b181c61ec44cb4c6b8306057a62dc48708b600bc1fa4c4983d6138c0af4c4588ca3822610c04b029d307621c89970bb2306e39d8c0f8e5a108a4cbc439132d301e35b845900220f9a47dc8fb1b192fae1cb82070721085610a883697bb15542ac8860842b22ec10a885c904b225c75d88bc902f04d47754813904a205c2a68812904b15442ab8824978f005c013826a93df03a44f74bbb8c222d225dcc087010a320a5dbc0c507552eb65f983e8974b021c0428ce8973714bc67f4b918256059429081b690ff15642aa887e970f3b1c7664b4b9b4a0f642588e7892a7120c216492385ce03bc05046af96d22e4c0288b4a81231abc04848f398360c7a44fc89f12a6096c47948939126248c12c88e0970b16d46b74b658bf62d925c1ce6119f92dee0b88b6180560a325adcd0317de37625a5c2b5057609a2331c6631e752d1e5d88b6896870f1421a44a986ea0de410584a91b4e05ca246c48d00611e262448788859308241644b3d921238ec4864b3b895e19ac0b58506883f129c32e8bb30ae6143c20f4b2f8aca071a594c68105c925ae2b4896a81d7010c0754b27809a33ca029c05309a12c8e2b484d68f33021c18687988fbb11cc3ee4b018ace136257aca37145e28e4239823d075e1f62577c4730fb12aee01c8aba8e0b00e460b421d843a1b7c3824a0b830a06640ce8a0a95cf00ac0a342a5854a051a56bc4811b6d0c6660d831895770a740354a8b876611ac1f44a818a563842531c07f00fa2932500c46908e62a2a4f7c23f05821bba376ca33145a1bb451849ed83d630340ac49eb80fe0bb41608bb691fb0d8c47e49e98c1e0af24efc37d1275276e34785b093b308345a549d598b600645e949cb8212032c0b8468d82221a324e3c47f077e0fd24e2ccbb07d209be006801304dd270e1dc842e938304240ba49b386220a2a4d8c20b02ed26660b581b8932f118c2494993866a00c409483549323050c5d04985890210b24bbc85906be25924b9c56708bd25ae59984d092d30e8c13883748eeb1dd43dd49659c762fbc69d495981d2119c5db495780aa0b32223c44719f525461778e28929b0df4728895b12b2255c76c8960928b0ae41568014927303a4622493783aa071a499c059184124c65d38288925f090c146492586c63252490c46509c631ea48fc0f700c2083c624491d810e0c2406b491b88d60ecc1f349178222344a092c0370249244e0fc8c6a921f0384037490b8d4e305a481c473047a1f6247ec36115e923ee1b0835f157523e62da86071d351dfe03280630c9a19141bc44b98bf61db43bf8d150972095c15182e291eb0ad43f048ed8b6a18043db87b90f761db43bc869f1cb9237646a82b51d9123563078cc891232e8413546e9847a1ba470348678ac638fa42cc65b1a210c7e179831e90af0d8c5dc4133813a04ca2f0c5630bc105362b4814c897317ec25c48559d4a3a4a429c8671d39213e2ab8cc0908f19a42e44845867e0e422bcc0630af1210e02d8bdc8fe707b4656421985de086222cc05b1bb5115e22c868108ad1f662e787b51b791e460c18bc716d61e440088003194d1ece32987688f3303ec6034789860e350a3c0c5711731199604280830cc91df6041808908b91dc60b68dd68ec705b41bc448d88a212323b0c16306f11d660b58ea30c9e33923a8c6470c92046200fc085010e03140638c85003d03ae07580a28d6307940f0810b0d611d1e10081dc8e8700c40e28ef28e83059408c473786720b4a386c66b1e3d1c2e711820119f91bee0428087072d199605d80c51dcd0b3604486648593083c1c942c5858a2c0454082c915d50b1616282c1059a29e2162ca63058a2b9a37ac8ff0aaa2412356c301060e17ba346c20502e51a2e500819302fe282a343c205022205c233dc75519a519961dc80308c771764154462f878a10b22ffc0630416045473781788bb70de41ba820b02e516de05f85da8adf05ac1698ce50a270c3c14344c5862618ba1bdcba306620dec1b944a986f20454328448d8cd6392219bc12d00610cd619a83370061114619d848c809f013c2284499841a06e2246c33d0061116e1888286889f074c0ea81ba865f2704197412f8ad22ccc018812f09a5106e04e8d8287a705ac1b9434f826a0d62197c9c30aee271a193c85310ae15dc42a42cb8ae615c446a406d80be01b2161cee9112d0af62b28e72854b043408786508473030c0698236826715ac64f40938126143424c80930a1a00542b28e730d1e04cc11c85650c8e192426984d10a26113a11cc0150a1a33b2099c2cb026608e415e891b0ca60a9215ec0150a4616dc00a868f0aca) (q (ReplayFast.packedGroup 6 0x289c1b68a3499f708fc17a829304f51c1607a89f501f228ac07e8a3d01b2030467d8a2f0e0a33fc143470581b203d44fa80f9145633ec51780c10e0a28e468082868e0b03e451580f513ea060c0f5807f00b203f451e80d90f2213943828a410d421a9439586ed05f228d4685cc751485340606c80f513ea03e4515802f030607ac02c80c307ea136c38286a10d4a1b14376815f146a0d6c2ee4cff88c611942338a3b1472290427a89c699f707ac17a80dc994305ec0c18171144d0a9e17682a68dcf136c27286e681d307e40fa81ef144e28a45158ca101d227d267ac41713e933863628b3106b60db4513818902bd331627d8a409867083c2c24c3181ba28ba60cc0891476105451e8987880a1a3451c440780c203d406b42199956245a034ca4100d2137c51f81a9145607bc5e8807506b605ec02c80d9043228d41b68a2f053201cc35386df080e1cac0058278880f07bc06c80c3017e02f44758cc5147908660f7871500ea05ac1ad817b00b2036420387190e5628cc17d82ff01fa28bc5218a3d0432163c51d821f18621b746198c18880f02b41d24069948205ac03a871f130e28ac03481bb02f603641f38007075e305c51b86a70dbe33842038a3c99c307bc0bd8cc58b1e087a4c3cd2d045e06a451f858b09be261a619c29f145a01546624c3181fa28f407c8a2b01b2030c05f8a3708763054355873f0922161c2c7857d14811c660f682f10e5508661b68a3506220dac1b8807502ce018c1ad80890906035c06c8219147e06a45158719186228c238cc1ed00fe0bdc38c4c318bd630c2376c07f05ee2fda10cc0d9090601a4188850d037603e451982a11c3a18a46a985d70dd901d60b3806302f60d6c230816313ea338403a8c33147211ac23982191476290c51780890622035a619c16b186633c61fe8a3c99c305ac6708c3314793386230816b02ce0fec51c84711bce29020b1c1ab02c5322e1fe8a3891d70bbc17a8a3311d628c21ffc47d1bcd058e0d38c8b147a058c51a83ff147211cc35c83131485322e0b58c3280eb05ac64580750375322e6968c3388ca1b962318a39138e28ea0b1c16301ee06ea0b1c1630375086605480b708c211ac2398a3b1486022406b830d060e28c45198241052e30cc13c41639456058c0b3806302f60d6c05a846107fe28e4235847108e628ec5208a430112035c188830d060e28bc5188a3304820a5410c86e50392344c5144c7d835230425e9c3bb1a4d2dee0328abb00d628b40198243007600c41dd8a36932f05ec0cf8c11147d1a36073821100be118c040899714661c94346873d17ee07b40f781eb03d228d45208a27145204445bd8c45176328fc0d58c1096f718c45218e63195638624cbc0e70766118c03080f5082210ec4cb8a4116f62ec40f681eb03d228d45138a290356021451f8b5f18fa290c39e8bf312360fa426d85cf1a420db45174bb1882210ec07a8cdf01ce017c231808118fa1ce439582eb06512dee4cb8a41082210ec51b80f501ce118c20b8bcf147e006463e873d17e6246c49084db144e08340b94997882210ec07384630b1e124439e8bf319c2246a346cbf31236136c5fe868d03da07ac0f48a35144e28a4690835b06da28bc14a893997c2247e1c68a308d1b1c9402f808108c6039c3958739082e039c2318a3f0d1a31f2392c2eb05da0bbc5188d61145d1a36208843a81d3017c51980e9053a00e403786a10e3e2f443468a2f05de08f464a827914860d6c2448483148228ec6a5891b03f207d426d8a271a4228a2346ca3301d20a7401c806f0d521c1c350871f08c21c8452184890906290451d80811236136c27284df144e28fc0d48b7b0d1a0db45148a3503e6265a390ca33053a03a417986311ac60c6c1608a308dcf05e451346b988e2322c5204495887e28bc20b8411147e28dc177818d052a0d8c20a8a3d12421c943938b6b177a05740078278887f0c541108a4301e601841f083111ac60a1c1458d53082e28c400d8027067628b41708a3f179e2f4c1608a270536138c447850316be3362110cce90c2a088451386b9146612540bd86e7145e0bcc23980f3082228dc63d87210e4a2fcc5ef8b6b0e7a10fc1ad8361166228d4518830f17620a34516823b054f0b04153443f80c205740af810303ce07dc0fc8085146a2904187891f01ae28f4240843f12711b9e1798473195a173c1b1827f0dce1bac5b587291bba057235ccce908e6104451b8c7b0e4a1c9c5b58bbd0d7205ec6268a2f05fa173c1b18281001e057235cc41101e62ddc5e78a2d00362a7c1f08a2f05222bd224ac0f3179e03cc2088a3719d211cc030801d008e28b435c8a2f082e28fc20a8c7b147a1c845f9863101d22f7c39e8493092a10dc555858b1482080c240842f123a33b62eb8d2314611ae614787010b9e1c9c5de8dbe84431c0c52180f3034e10440ff83e10d7228cc5bb8bd3145a005c11080d51bed08860308c3d0e4628bc57a822114611ae6521847319d203cc0d38411146e0ebc1f38bf30e7a07fc31880e90d7133a626d8ced144e07fc6744ced89c6337a674c0f3034e32240b94ce189be337e20b8a3e9993038c0374cc584862242660c4830bd610c265bc07f1bbd32b614b89f5194f0c7c381c41514790c7e14a8c9f0e060c7a64fc5cf08e62fcc5fe83e9002636f264ac0e905fa) (ReplayFast.packedGroup 6 0x3c51a820b040e083c51381031482163c0c28221147e13840ad86cf0e36145a110c6b313ea3034110400f96da28f407182730d6627d46388b431456303451c8023145e01740f382fb01721b7c0078a27041a29042c7821f080635ec51f400f804628bc02e8b6d147a038c63881e705f62fdc5fe8c0d14720d94140800f0806210c64ec187147d31c65b68a3d01c6303451c8023145e01f40568a29040a081c1048a27146a290469784e11a751ace5a18a2b16da28f40718023145e1acc03e8001001228a41028207144e28d40c18e271939309603986a10d8a31c2359cb4314562db451e80e3181a28e40118a2f1aae290c1fc8a370d660bec17a8a351462083c6c98e1d14823054555858f18491ace5b68a3d01c609cc0118a2f03ce1aca6abcb6d147a038c6068a39004628bc02e81e71aee0bf45fb86a5189b30546c24b4396da28f40718023145e079c0d381ff040227d45138e4f1469038e07180e71aad09ce6068a3904e609de20289f484e731340118a2f05f609dc1398a351b2635a45a14c4d981a28e46268d791b0b0fe451b4d799af2008c517805d03ce00ec60a8d8d0d4209d4362872b00fa00245148159040a289a626cc0d080228e2606c0d301a231245b68a3d189a27d40118a2f00ba303451381ff1456039c2328205145201f40f3820b146a0bec5fb86a517e635dc2e78c17000e0fa26b7c2990d2131365b68a3d08ca30345138205145201f40f38023145e01740ff8a2b01ce082c51a82fb17ee2fcc1068a4101a6034420b8a3f09be3534624c62d148530365b68a3d08ca008c51781e7181a28fc6248a2b01ce31342728a41041e082451a8a2902060bec1b2807d1086060c67a4c4d96da28f46248a2b08ca039c3c889f5181a337a624cb6d147a11940118a2f034e07f4101820113ea28a45208a3501c613943d24c0d96da28f42328023145e138c6068a2b034e07f410089f5145228d407187a4981b2db451e81e701ce16540c38c0d030e008c5178c49189a36125b6cb6d082a27d25b6cb6d146a083c5208d930416289c1038103040228ac06f840907fa28dc51c803b1c4e37925b6c023145e079c17d8b6d144e081410681ff14522904515807d01be35bc6db86db1b4536de0118a2f00ba079c39584711915368e10f858d082628fa6b7cd6f16db35dc0118a2f06ca0bec0f38da316da28ac06f80dc9b47008c51786cd177a0a640118a2f06ca079c0688dd31c0e2f840708a2d146228cc6ccc2d71bfd364e100820b1456060c5134d8d9af2008c517805d03ce2f6403e8a29040a081c5588a349b0b0d9451a4d8381ca03846abca2b034e27d2626c1e70416081c1078a270206378c5204b6d83fe07f45138bd514512d0e100820b040e28ac5a18a2680472db401181ff1456355c4fa8c4d02ce363441b4d57804607fc51581991aae008c0ff8a2b01be082c51a8b6d017e034403586a10d52300c3838d83051a2cc411d8243146228b470f8dd1182628ca6c1c02316da059c41b4d7f807235ae6a98a2c9ad32dac35380728047008c6c34bf1831227d2490c1851455008e51380bf0036008c4908c4c80472fc44fa8a270306008c6c28a3e97e3361c515820103fa09341258398804727d45b680df03062fc45218d870486092c5168a31007201ac35086a90d8a1c1c0118d831469008e0f382070046040c0ad4bf193ea35ac5f88d578072355c5164bf183062db46b480df03ce2fc403580091abd2fc66bb805916da079c06f8d6917e22f6451482ff040e28d2626c0bf01a20a34598801b049a2f3c62681a717cd3136105820507312db65b68a271afe31326c8c685148536360ce8cde96db2db46264d89830e337a5b6c0bf01a20a1c145801b12430d6c5e7817b034e28ac20b8411080a105451f8a37147228f46248b6d1241313606889f51aa631326c3c0d1050d36164fa81e7048628b401c8d851b0e28d4100820b040e083c5158a270206290406f84e100d62f140ad4d87849609341d18d87145607f41cc4d87849628c44fa82431b0a28b401c80df00d61aa43838d839c3e360a6c2ca2d053a360e6b08a329aff03446bf8167051535fe05f80d1179e006c1434d7b83fe06745154d79947e34c40cd81ff145535de0cc8a2b03fe35d60c48a269adf289c0ff8199145535ae239846907f628e26b4c35b01a20a2a6b0c0bf01a20ca26abc0d11aa52d0e5a68a28908308440a98a3503620d8442045f58bea2d0a011c24b1462090c51684db005e009c0118d4b147213942718a41147e12245af820f0e0a35441ff80fe9a97121c1fa4d43841605e2628cd5d189b0a7c5164c4581f2314257ac3110c5908fe0d38a2b01ce0f8420b8411147e28dc57a8041188a18c46268a32808301041d780e708ca017c39e873f17e6248463d8a2709b6137c5208d63041a28c403f823f05f21a5435e81011a2205e2674c3b307d112563468a3a887f0d845134221880628e20d3c0f3080a28e41108a43034e311c51941a7834e119438141a7882228dc21f8a2f0e4a33a463d84950e4e289c5de81a693ab104451b41a793aa069c1ad8d3f1c3628b21fdc3fb147934ee2018a3e9a6716145204d2f83ee016c1b28d2717ee2d145fe800f0501349e004800b1b95347e187831f145d344e1758303060a28bc51a824106ca041e14086cb020d34460f581ed1a03))) (q (q (ReplayFast.packedGroup 6 0xb40108025014e07d40f481f3148228ac51a8b5f034e35141878a4313ea28cc517829708b21f7451c40b9822228a401680df084e28e405c81f51482116627d83f48173109c51c80b914760444514807d022602c44e384f316f20fe41fe8405147e290451b8a3d0dbe27d2213c459148614fc0128021001e037c06b80d9084e28bc0888a290162173c2398731145607a44e2473181b2069c3ee89f481731164521846f004a008400780df01ae03642138a2f00ba0444514807d022602c408087ab14721cc45bc80b914811cc622c8a4308de0094010800f01be035c06c8427145e044451480b102021cc469947ab88b2290c2138a2f0b9e1eaa475c43514751eae29f80250042003c06f80d701b2109c5178111145202c423589c503d228ac0d3869113e91cc602e807d017114fe2138a2f0a7e28e420280e08a7f009400780df084e28bc22c8a43195a28cc20380e088b3037c31640e1853227d206fc0df0e6102e60fa80b917ae070206fc427145e0444514800f01c618ac51e8a4308f211ec23b8a39148228ec2e7853f0f5627d407080df146628ac22c8a3f09be27740b2849b19311eae07187028e6311842138a2f022228a4058873103ea07a45208a2b091212140d38a43147227d42e78d6e8e6311840618427145e01740888a2900fa02c405c86bb17ee2f5c5de8bf30bce290c398847f1472173c3d580131b7a32b41948a328f5711841f44731822228a403e80b108c2109c517805d01722f5c2f38a4317ee2fcc0808a3b038229042428a390b9e33a22f3c1010912120c52081c1147513fe6a585e709fd1b5e27d8d4a8da7119c238869599e228e2315c021004a003c06c80e301ae11f451e428198ee0a022f4c113022211d4239846f148228e451d8b79138d109e5b0833d02220db41c940b181620bac212c02b050d02c61758a2f05fa290c058862b145e0bd451882fb146a0e3401680250042006477680b105fa290c01585e9084a290461984b71c9613f408c4425945e0bd451882fd148617ac51d85d705f628d41c68a2905de28cc007802505d602c420389f50042351451587ab147a02dc080853f03821b4c36b86a50e62109c2128007076610ec51c83f70a2e28fa058ca2f05fa290c2418a3b090e28e41d98489148200843d58a3d05ea28c41778a3305f628d405b80b1015a04040168019004a3bb41c68a290a7e070436986d70e62109c6cb85d7146e3834516823d0d2a00e420889f48f570bf4521800f08fa23aa2f3c4830bce10d23d4c58b08ce038c39f86b309211cb64fa858b08ce038c1fc872d146d1cee70e8a308e73162c071819f182a1aac39f85a50b16119c071872d982a1aac39f86b30f551b7e02c858b08ce038c39587390f561694359c4370a1113ae51b850d01c6122c51c841900be137c0d38c7b14562fcc0f78bf6849b1acc27a8a41049a093c2758a3f0b16290c1258a3107f228dc5ba86cf88d2122c51d8aab0b4a17641d88c1a8d6700bc1fa89c71a9611842428a3b148629043598a2f049628c42ec8401080a0fe451f89f5146e10ec2c583b118361eaa359c48514821184200840507f228fc4fa8a370876162c1d8803b0f56333439d82930e5a28b421182450bb228c2083c2fd09ca173c083469383ee016c07181830d261a6c35086a50d8a31ac0ac84db00120bfc5218c5b147211943768d6314611a6e0718c168d2700e431dcd5d14590bfe23482ff17ed187602e824100fe038c14c835f177e2f845148bfd1a921bb452081f7144e04444cb80728beb28c451a86a117a20a6464343258602366217bc297121d09ce2e78d63145d010651c82730b9e28bc20b8d5d147e28b4020861b0f5109ce51c83af08ca038c1f48bf30e7a1ea420b8a3f0c3a1a14192869b146a01fc038c91f1451015e51b8a39075e119402f808901c6003c2408071148609cc515805700c203d42038c3d0e460c145178a31146a173c0f68bad0dd9015e044848100e2290c1398a2b147228dc00789f505ee173c5178d5d060630f46f98a2d00ae358c7168287146200ac01787050bea37d451342f788ca038c0cc8ca884e728e423280e3001e069c07c89f5187a28bc2e782fd1add01c62408a39146e122c0078307080e27d420c82f7145603e46228c3d04e6289c0388a2e85ef003c2408307080e27d401d83af08ca017c0718e1d18ea28c451a807f03da0bdc4998bf70d6a1a9460a817b0306289c6288c11145e040434945a581c6122c51d8aab08c6124228bc0df0336305a22cc1a90b490c96071805f034e10445158a3703de2fd217ccd63050e28c411d82a985f218ea139c0e3001e09cc4fa8459145e0c0c6ae8d631b520a1c1928a2d14621224240823b057e00e45218a3b05f2176415486f10d4a0a7c037445984e627d423280e300be003c2e78a4309120c1c3148c750bae28d422c872301ae28c40428241179628a222cc2fb00c6289c0fb80dc84e7003c0d38a2b18321a3451d8481187a101c51783070b9e290a081c45907cd008e5de8dae801f2db451e80e3181a28e40118a2f001e119c520820d041e08241018a27146a28a45158365020627d40c18b4d04432dac3538c4c83cf305451b4103981a28e469d8023145e2db451e800f08ce29041078a35041a289c1b282031456082408180e30b2a061c4f6400f96da28f40f38b431456) (ReplayFast.packedGroup 6 0xc3c51a81f7061228c403f80c1022229040588101001e1adc21bc17b092634c2213c18900e50fbe2448d50873312045aa41bf8042009400780d901c6035c23d8a3c822306fc5178427037e28bc01584ff146a037c51c81010172289c08881f909ca02c45a284031b2106fe21b81bf1466037c51c83ef1486173c1cc80b9144e07e427280b1020217a46938b448733037c51c80b9144e04041808305146228d41b2839912250fbe0df8a330172289c0fc80df147213940838a290162040400783070c56100c35b83ef02f628ac07c81c50461100e016807f010228c46158a3a87df06fc51983070c5602e451381f901be28e427280b102020ffa0dfc0b9144e07e406f8a3909ca02c40808d83037e27d40d38a2b07de0ffe0c286b687df01fc51881071452037c51c80b9144e04041c68a3506ca244c137c6f31b8106fe6c180b9144e02c40fc80dc823332ec13783ee820f06fc0838a43023228bc05c8a2703e202c4012800f060e18ac1ff840701ba27d21ffc107148602e451381f100fa037c51c805b0162118424184890d7a28ec5208729076613941f341bf8172289c08c8a2f06c628cc0df8119145e037c51c80b9144e0084012800f080628d41ff846108ca1ae406b8d2d13ea1e1c51543ff9466100c51a8d83020e290c05c8a2703e201f406f8a39016204040108025001e2d1426d84e509c6290451f848916be0ffc6a8841701fd100e0df8d83020e290c08c8a2f0172289c0f8807d01be28e402d80b10042009400784030d6a1e9436884db09ca29042f384798b6e035a201c0df147202e45138021004a003c230846501ae28f407b8d2d13ea378451541bf9b06041c5218119145e02e40de8751144e037c51c800f01aa0c4c51a8365037e11c42328a41147a161460284b71801041e08c8a2f0172289c0f880df147202c42e784730d66041c5198d83194e1a544fa8365080628d2083c6b301aa037c51c8119145e173c05c8a27001e0c041828a31146a09046898365020e136c2718695148228fc07184788d67037c51c8119145e173c05c8a270d660d8c2f446b38172289c08c8a2f06c61a5606f8a3908e602e451381f1016201f402d86bd0e521aec5de8119145e173c14045e981be28e405c8a2702020084012800f01b2038c06b8a3d08f611dc52087a114750466015811909ff360c54f8a32823306f408c80b9144e10941878303146a28cc1b081be8233037c51c80b900420094015800f08c211cc2388a4314820c4414680d7067a046425b85b68927167c11b44798b06167451e41bf81be28e405c8a2700fa07c408080b1168a138c51f84e51482210c0bd805b0d6a1b440df81c90fe6307c515443781720d8c5134403860a0c2c5198a311b060a5c65b41e7853228ba08ac0b9144e0084012800f0229037e06f8cf0822b320407e8a35187a0d9451740df805a037c1fa80b9144e0084012848b01c6045452084ed080a27d469881e7016a07ac0fb8a2b146a351451983f9146e3054355873f04ee124c21b8509155509de3188d0a844300ec07187b109261acc51d41e7805a037c1fa8115148213b405c840513ea34c407184db144e0404110815a822b038c05c8a2703f2119c13b802d01be0fd426d80b9144e02c408081e702b6045435b41e7817235d206fc0df06b602e4513802b01aa0a341b18a2e81bf02e451380b10202037c230848508fe11e45208a3b147a07e404080e3168a13840aec401147d037e05c815d16d61a9c20289f501be28bc0f38a33080611666c18c4c83cf00ac54f40df880a27d40ae8b6b0d4e1b345de80b1087e079c51980a901bd079e05c840107f234c40f341c1838201ba21fc29705ee0706002827882bb02e451381c103f207ac5208a2b034e27d421f80b9144e040426d84ed1a62057221fc02d07e9109e1878424838302e4513810102b207045f84403880234c20e0c1a70806327451540df8172289c02d80b1020200b40e08305060228d451881f700fe037c22c8bf687331b2c6d741c18172289c05881010042009400780d7080e036407c89f51456060c0f58159108604565b580011215044605c843e81bf2f8c62a8160817302c4080802d0222044c08a8a2900fa02e406f839914860c1c1888a33145e360c02e842714721b5c52084ff147607042368bcc884f02e41cc8a43060e28cc1888a2f052a0c4c51a830d1462321c05c839914860c44517805d022228a41868a3104820c1c5198d8301be035403e80b1005a1b8c5fe8bdf17ee0aac23585d711d50e6621386e301720e645198303145e0c1451a8301146217a451c835f0f4517a605c839914660c0c517805d01be0444514807d0162109c2f486b508b3038c678442781720e64519830114620c0c517824101aa02c40168bdf0556175c2ec88ea8733044405c8427145e0c3c18481130731109e2138297195a14fc4fa44279b06109c520847508b227d4653853f880a28e222cc0df00ba0444514807d01622fdc5f986bb177a003c22c8a390b9e36f43d78013000a0d6c1f78bd909b605ec0bb445981be0444514807d016224cc01d8d84884f109c23484730d29109e02e8d8301be02e40888a2900fa02c401686bb177a109c51a80df022228a403e80b901aa00b422c8a390b9e37f2213c0d5061628c41208dbd08b228e206fc0b901aa03040888a290162)) (q (ReplayFast.packedGroup 6 0x7b40f48a41146a28a427d84fd14721a3451d8481140210b41c58db280bf047402f8a33082208640d58a4109f6015a10cc1a71456261c51d41ab80be28cc0d38a2b1832003c0b18a43080a017c5198411146e069c0208a2a82c7120c1838406823b069c5158021001e05e40b98163035628fc2028415147228f408e868d1476086402f8a33082208ec52085a909be207c27582eb1c1d08ee20a8a3d034e101451c8a2b0d1a28ec10c805f1466104402b42199456003c0f781e9148228a424082190af9017e02f853e823b069c51580210b1e16545d88a4080bf275420b81a714561a3451d846500be1c940718a3f0b2a067408e821f145e1b7436d8295193e1cac521807f0e75047639281a7145628fc3468a3b075e119402f80e3033a0704513811d145a0a6c11f8a431366358c68889eb146107060f584e30205047601080610112011c1218031078a37d462040a7947228bc177805f01c61184010800f063e290c24184891476290404083b3014e1aec3958bf7177a1a845f983e70dce137c1ad8479147d029e010800f03de07e45158a27034e029c4fa891b0e4e1ca45de86ab00e607040bd810081d30c545218489148208ec02f80e308c2090c1258a2d14620b0408e80d5001e03a4139c1f903f63402126c273090e09341434273837e003c6d4415f801e12140af8303037e36a20afc401090a28cc13983f509b613ec27a8a271a62116435086c505120a1c1ad830f02be07dc51a427381c600bc1d683b7077e28dc51d84631ac6116c5188a430c6230720dfc0f9145606640df8e2c83e7326c52041bf9aba28b401c80f9145603f451e805901b20304688829f00d61a941438d6319fe28c437687051a01058611d82a7146105560618af4822b28b406180c1146618a470e8cec8223008400784db09c6289c1b68178820f0a5c1778d830042003c3528bfd00e610fc0bd8d3102030d6c0b840f5946e00ec14b82770f6228ec06fc6ab0e7e143414b82ef1b06271c1fc8a370f52290427d8a27017228d413b8857016a088205cca2703ee2ac205bc03905e6360c3ee806f145e1a840328c03001e0bcc69187dd1462247451740a9882602a45198a3f016e11f431640b79b060c4c1868311146a28c4517835f052a2f845e886a1082a27d4058c19f00e502a623e857e814f008400784db09be05cc0d48a3e80b7358c518830f1806176402d8d231ad5016e519830f1806354c71682f9145a0db415f8a270e0a0c82012c3b308de1c7c1f485cf145e246c26d805f180602040128a310bb2016c5198303050e08ec155405b980600840078d831a461cac38c8a2d03ee07ec0f98a2b1aa6289c5208a2901aa05cc731822b0af900961d9846f0e3e09cc1f4402393ea02a405a80b7004a016c0078023060e312a02dc089147611ac645402580ca30c2011ca2b13ea28cc0c180a9016a008c012835b00b6161c2ce89ed043e28fc00186dd0d4a145a02dc461001e1602012c9f503062102011ca2b13ea008c70c800f1671008e1888313145e378451a4021805a037c51c810714520084230847108d611945208a3b147a10b424e8d348043041c51480b9144e02c40808021004a003c0888a410502008c0538a430806122406b805b147a34b462980f7145628cc4fa81831aa9016e01181111482029c5218403037e0a0405c8a270162040402d8a2b03d60ffa02dc0f50046029c5218403022229040df8281084a28bc06f8a390172289c02d80b1004200940d3878913ea28cc63681150e4e1ca45de86ab087e0554039411581be28e40128021014e290c0888a4101ea069c4fa80b9144e02c402d8281004606fc2018c6d001e122406b891b0f6a28ea07ac0a71486109451781111482008401280f51456069c3c489f5052e28ca07ac023014e290c2018111148206fc14080df147202e451380b1020207ac3c886b71b1227d2053c1111482008c0df8281020e28a406f8a390172289c058810100320084012800f014e28cc6298a3d022a28ac0f5879113ea101c07a8481179e28ec0bd80810d6d045601180a71bee28ca053c0df1472109451785cf0222290401181bf050202e451380b100420094656811903d628ac0d38cb113ea325451e40238502109451780df147202e451380b10046124c52185cf1a5e28d4182830b146628c46568d1f0dc228f437587291a9e1c0451d8445146d008e06a8281084a28bc0888a4101be28e405c8a270202029c0718d83147a28cc08a8307060205845218a310d9a173c01144938502109451780b9144e02c40808313061a28d451881f706ca310a140c1111482037c51c80b9144e003c26d84e3147e0a0407181bf147a03546f3428181be28e405c8a2709c628fc26d8425145e044452080b1050207ac51581a707de27d452182990fb90a0605c8a27084a28bc1b180df147202e451384e3147e136c0888a41016204041408a4308060fbc490884288f3070467a42818926109451780df147202e4513805b0162173c23c8bf717e62ff41404479822229040108025001e020451d848108f1124e0888a41001e03542c24425822229042128309146201fc05883031466360c05c8a27061e28d40fb80d50202003c2498a2b187e0ffa249c4250172289c06a81111482037c51c849309b6138c6a88a3e8927069c4fa8425060628cc6c180b9144e) (ReplayFast.packedGroup 6 0x1044fa800f000a289c0fc81eb148228ac21b805b147201044fa8025145e00ec0028a2703ee28d400780671a5628c407a86a117a22492002c05f017228f405b805b1472019c0718025145e0bbc02089f5052e0084007817902e60d6c0bd80f50d422f445f0827904fe28c40028087138e319406b8a3b146e0c340e08a4281eb01044fa80e3004a28bc14b8d8300e502c60588a3e80bf017c51a803b017228f402d8a39008227d40718025145e0a5c6c18187144e07e452084ed147e34c403983f901e9061e05c8a3d016e016c51c8025145e038c6c1804113ea13cc27d8a3f1482067c2c5872d020e28ec39e849107f210ea02fc03b00b628e40fb81fb00bd00ee05c8a3d016e016c51c806701c6009451782ef008227d414b8d83001e061c51881e9146e00ec0ae89330d4202040058bd1147609e423f8d2b06be28d20f4c05b07f228e20c3c0b701c6009451782ef008227d46c1805900fe2fdc02089f501c600945178297017228f4352815d146e016c51c83f7020d057601d8cc881d307ac51540b980b6322a05bc05b147233c40ae8a4101c6009451782ef1b0601044fa8297016e03a405c8a3500b628e4033846908c6290c51d808916bd05760718025145e0bbc6c1804113ea0a5c05b80e9017228d402d8a3900ce003c233847508da28f45218a3b06262f92074c05b147203a4520846707f503a602d8a3909da0fec02d86e4816f016c51c8021001e03a405b817281d3016c51c8021001e01d40bc80b789f61b4c52040a9835205ca053c5cf0109016e02d8a3d01c6009451782ef008227d414b8d830fba02160548a4280b70f840718025145e0bbc02089f5052e360c0078c95014e1194521805b1462021c18680d700c6289c04287bf00b21cac5fb893318da1a845fe800500e6055c13c408583ee03a451a405b804a28bc02089f501c60a5c1778c9514860f8405380210482016c51a8313016e03a45138c8f010a28a40fa81e9148228ac63e84c5020e175c37882aa81d307e463a8a40816f0094517824100fe119402089f501c60bbc14b8d8300b20084007872b17ee31b43508bfd09b601cc13c817b02ae02da02dc025145e090403f8465008227d407182ef052e360c02c8021001e016c3958bf718da1a845fe84db00e609e40bd8365016f05cc513405b88ca01044fa80e3004a28bc17782971b06008400781f7144e016c13c86eb17a21a8417b8073000e05ec0b984db192d016e012835f145d00ce020815d13e9009602d83111486038c0128a3d061228c41758d83008227d405b8a2d01d200ca0afc15f148100ce02089f5006605764798cc8806731041218033112103a602089f50542038a012c05b01c601044fa82a1061228c403f830f146a0c4452182eb1b0601044fa83fd081228e451b8473075e00ec03789330d4207ec0f6871f004a290451583e71476168426d8398816f00e414e82c1063201ba02dc06501c601044fa800f01d228f45f28a3b016e28e4150805a816f03a4678405b81d228f403280e3008227d4007805b148211ec48e8a310152290c2ec80b71ad5016e235808101d228f40718d83008227d40548a4305e6016c6bf893280b701044fa8021001e09cc0fd81f9146a289c02d81710d421b52074c15d1472038c18a804113ea003c6a98a2d00720a7466486a90e0e1c8414380e91b51015e176805682bb038c6c1804113ea354c0af8a2d148200e414e8467030e290c31881a702b9061e00784871b51038e02089f51466038c10c8a3d030e28bc181824c830f01044fa8299043228f451980e300ce061c02089f5001e08ec516828114621b843718bd117be1a8415382a91476022406b8307060a290c51a84690c390aa611d8a2d050228c451981870dc21b8c5ef8bd10d420a9c10c8a3d01c6019c02089f5001e118c30e8a35060a1f5c06b42a7848228cc07180d508fe121c51d8a4318260aa2140c21f146508ee10c8a3d1466038c0338187008227d4007823b0d422f4467d8dbf1462290c2438722847701044fa80391991086651983fd01c7038c61c8a2e81c728e40718409146e0ebc0548a4301c211cc3ec8903048228b41928a3081c7038c11f8a3081c7038c51d8a39147a0864007823b145e0c0c6d4423b830e01044fa8bed0e4e2ef414c86e081c728e451e8465008227d40718219030e003c0448c3d145e08fc11d8a30847f0c04194423b85ea35ba11bc6ed17fa36ba10fc3011b8d038602080e08433035419441c189162aac3d883b11992185c350871d0845061e61c8a2f188e290c2e78187147106ae6508a2a834f162c6468cc8830f311c52183fd08020fe451e8a37034e061c00780670e4628c402089f5007628f40718a3f187228bc0d58089138e035c27d83051a6217d460b41ab947a11a4071804113ea003c51d8aab0d9e0ec42ec85870b2a108c515872f046e1a940bd8c14834f12140c3ca4107f228dc2008a3f00821ce44fa4163974e0a1a024c049179d017e6628a2680af0b0418d40418a7e0104519872500be289c20a8a3d034e28ac0718cdf08ca07ac0c384e300ae00346034057830e0702020c1a71456306402b80411485015e20a8a3d034e28ac007840502c6125451c4041882228dc20a8a3d034e28ac2028a3900821a3452080571475017e02f8702823b360c10f405f823a069c515805f03de))))) (q (q (q (ReplayFast.packedGroup 6 0x36402c8b3114621bb4352869a801f004c02089f5001e0a7414b803b145a090c517400f800a036402089f500b2001c5138a3503ee003c5fb8bfd0e561a840198a2f06ca10fa019c013008227d40198039145a017e121800501820a32019c007144e28d40fb804113ea016400280d90d92003e0098a35000e289c00280bd008227d4010807f010200040048a31147600cc516824512ae28dc01d800f0d421b140c485ae80770014060804113ea0a5c1468a2e801f001406c804113ea0084007815d00d634b40d54033946a01044fa8007144e062402089f50012001c51381f7000a03641b080668027001c5138a3503ee001406c80bd008227d4010835b002628bc019807f010200245188a3b049600ec51b8957145a017c51e8d2d01fa28ac519818300cd017e010807f1462092c0408a3b000a02f44ab8a2d001200041ad8007144e07dc06c804113ea122c02f8a3301fe019c698806d0d421b146d684db07ee28e44898a410b3e0e62036c04113ea0a74034c00501b201ba033c159178a2aea02fc007144e001402089f501f228ac0c181b1053e1f0201dc033001200041ad8007144e07dc00280d9008227d401d8a3301f228ac0c18d5f182d00ee019800906b6001c51381f7000a01044fa803b1a5a28ac0c1826f02b100ee1ad8007144e01044fa803b0d8a06240ac403b808227d435082a102b900ce1ad8033000a036402089f500b228f469680fd14561fcc5194033800e289c0fb804113ea0d6c0198697146500ce002804113ea001c513835b01f21a4c5154025804a1cac42186a10006305a012c005000e289c06c804113ea01fc0048a3102b237345b58a370d4e3052009c00704e20dca003c005008227d400380f91456066401d8a2f008227d414c803b145e009402f816b06b600cc5e88005000e03e451580fd147a036402089f500b2004c3e08be10d4a28c40338a3503da0bec17f872b1486349423185eb1475019e012816b000a001c07c8a2b071a077429182148077001401d800680bf001c002804113ea017c007802102e2001400380f9004a010403380330e3e001400380f9145603f451e802509b6036402089f5004211946a6891b148628ec70e8a3105ea01b40f781f280cf06ec2798a3880670014003804113ea00cc02fc1bf145d00ce350804113ea0a64009c005000e03e451580d9008227d40cc8072800f00940038a3909f629042798a3f008227d45198033145e0a5c00280d9020e1b7439e8013147a119c2c5849107f210ec51b8a3b01be0572009c025000e28e427d8a4109e628fc519804113ea001407d8a2b033607bc2c6811c800f28cc0198a2f05de01044fa8297004a136c03386a10e3e2f4400380a704f6004c1f5400780be28fc01284db00ce1a8438f891b147628cc0198a2f05de01044fa800501b20a5c3ee8a4317a2300c05e802113e628f42328c7b12a20f9c51b85d10b9a001c00983b504f204541ad8957048a28c41ae835f0d3228d43bd881d18ba290441481a680bf019c3508bd10e3e28cc0198a2f05de01044fa8297004a136c0028021001e13bc520847100be0f9c053801301fe09e40d4810080cf01044fa8a33006628bc14b800501b2008400780670daa05c2033c04113ea28cc0198a2f052e009426d800501b20d6c0338a4109de02c2033c2ef008227d414b800508e2019c0f78a2b1a5a332421f8007192e1baa033c00501b201044fa80590232029c03a8a3c806728cc01284db000a036405d804113ea0164010800f00ce05c4335836d06d628d417882a100d228e401986a116f6265c0cc8a41145611c41398d2d00eb31b40008cc8806728cc0338715001e00840b8836d146a00140608d53145a01044fa803905420d6c0028155195e290c68880331a5a28aa034c04113ea28cc007802100ce05c4150836d146a0dac012866b06b6001406c80bb09e613ec51f8a41033e09cc5bd86a10e2a32ba033c02502d605ec519800501b2030402089f500ce1a8455d892f1459019e012816b1466300c00280c11aa62cc414681611459017e238871f07d9009600280d9017601044fa8021001e05e40b9817b004a28e402f8a3300ce28bc1b6837106d628d41508b7b0d421c54034835b000a030c0078caf1a2228ac117858280cf017c519802514720084007817902e605ec00280d9018601044fa829700ce029c07f822f00e61a842c1806880cf017c51982ef008227d414b802514720084007817902e601d400280d90d21017e0128a390042003c0bc817300ea05ec1ad800501b201044fa805f146a0db4517829900e61a845e8827d000a030c060806680bf00140128a390042003c0bc817300ea05ec1ad80c30182016c517805f00cf173c624405f800a036402089f505f62f0c51680f9145607b402c8ca9146e373411b8a3080b7001401dc041037e27d2012c4010042003c0b980050082009469681ba804b00840078173000a010401d8025146500ee02089f5147e122c010800f02e605ec00280d9062a03fc11782a100e61aac39f803b0b162dbc520403b87f228dc4e385a4804b03e40dd4005808227d4010800f01c6016c51c80b9147a00ec0028485090e290452181ef03f228ac513802500be02a451f858b1425009601d805b147200142428a4103f2289c02089f50042003c0bd819f02e613cc51f40058076) (q (ReplayFast.packedGroup 6 0x2d602d8873108e21dc0bd835b0a6602d42528b8710ea15ec2b9865d10fa21ec785861b0f6e1ee43dd87bd042617f459587570e9e1a7c3b38bd50c4a2cb427380850b2e1b1c2eb846507c6303a05ac6690a6619cc43e867f00b621cc423887709a20f2c43d8f0b0f6e1db443c81a91ba9016e6b8867f00b6094c438405b90fa14a40b5884710ee1f2c3e784bb0aaa093c43a805b0a0610144cc887b0422186c32d80b480b705ac06d81fb00b612d425b820f0b023a2c061824b046a06fc0a7424f9d821934169824f0add0c9601d848311a90c862ab8ec2863f183c2df82b30bdd0c6e0c4817f13fd0c6654e819314110c5615a8bfe8623021c37b430f8aee252a186c5bd0b7e0a9a17fceed19f90be6340867d0b590bde03f807b14e50bd626f84e115850bce04e86111cf10106298804085df194c5b242ed8d5a3242086c52702d606d40a7802b021a15ba0a7c16b036a2664022814e81b7016c18781fa806b036c01a42eb966e351a16dc94306fa230a16ac2c10c020aa2160c8c312860e0c42842b78bf22692155ccb505c10aa649e884b070622f2089c1131a850a9e095813b006106ae32d81aa851b0bbc694423b8cba3a9a0fac55d0475038e29881f480c30184071428b85b61442140c567173509fe0d189ca84fb148459d427b88ee111a13cc0651239007e014801e84ef1a3c43340b783b202da05cc1d1017109ce03d8a6284e30cfc15b426f8bf6132a045c5fb011509561df8e4c849b092c422423d840615e211dc39d1995007e00b801e846f155c667422f84ce09ac1228b2881db03b465a422181da37aa10cc05117390856104810b03ae071a0fdc6471c4907e6187828a83eb04ec1ee84d4810b180c04241f38c3623b472f41f18caa33420f7c13b03d30f7426c41e787aa13420efc6b105d107063088682837f264c09c8ba0835716ec30f85d4835321e4300887c834f0e7c046855f16820b52054c3170151066e333862f0ca1061e0ef863280b3154402c416d8a0e042431f4161857609520afc37706f20c3c0b1415d8a7a0d4a0acc3a30ada1d620aac60d1691049e2ac8868822b23fc28789011212145408a883c823b1edc2c58e5e822b1434483888d0c0216d432d861b11da2cf472f83a30ada162c3ac863311ee1e343bc866282232e846498139189d041e0a6853319ed0406304825f0eda1c2475440ff8b6618e46be85ee81fb12842d840f58322319a078c5b50cc2190a074c5051b3605b469b40e381e63682070c4c1024d037e0878e6e81b3042c0e340bb80963a4205cc10b03fa071a05bc0ed0143012c05040b58ae2127a059c5f305ce120c22540b18056006413440a98c0a186c7058e2e814f183c15a82e6810b123c3194075878e10ca035c13f00d501ce0b383391cad01c6198835319ca098c0b6803080df014402381b680db0cc4169406b84c60d62034c02d003a051a033c0890902350202fc34113cd016e323864f06ed016620e832b0a89015e5058a0280ab148466e404187b22c0201dc60f056a17ca01cc263028a0d5a012c60d0c220052011c0f1013d0086308841a80271a2c0c6819f13f9003e0858936800f081c3a340058c4a18b424185f2800701040098003000a001c51980ff05e60212003c00700b628ba003c00305f60bd451a8a310076001c5138005001e01044fa80131456060c06c8c24801f01044fa81e70082003c4fa40138006001402089f501f228cc1778a2f00260a7401c8a2c8027000c00280f914660bc451a82ed14620bcc52182ef145e02cc0038a27008227d40098a3900421a8467084db0222139451f83ef14810086002804113ea001c51380d9084d004e00182f1146a0bb451882ef145e02cc0038a27000a036406180bb008227d40108b3106ce0dbc79c818909b62dec67086a08007001c513800501b201044fa8003016a004c0118d2c8027000c0208025000a03fc0098c8a804b000c05a8007144e001406c804113ea03f451e80239862004c51c804113ea119c0af4013800e289c002804108ca11cc2388a3d1a5a290c0118a40800701044fa8013145e000c007c2a1053e18ec5194003800e289c02089f50312001c513800301d2000c03586a90e0e1a846018007144e07c4514800f002628bc0338025146600146968039145a247c00280d91a46015c2eb86311a4a290a01cc005006703046a94003801e004c5178067000e289c00280d9008227d402c8bd9000600e44218a2d06b6017a009c007144e03840098a2d047a00cc3508bd106c609e2019c013145a01044fa803901c201a2009c04113ea001c5138189006628cc070800f000e289c002804113ea019c00981f103f207ac5148a41145634b403586a10d562f4439f805514723254521881d06b624e202ac005000e289c0f58a2b1a5a07e452081f11452038400780c3017a02ec02089f5004232cc02a8a3704ee088202ac055076e00c45b184f918c901ae00280d9008230d2009c0e100260012033c07f00fa01c201dc38d145100ce0038a27000a036402089f501f228ac0f580dc804b001c513800501f228ac0f5801381b201044fa80591769003e0038a27000a036402089f500b228d40fb800f146603e45158183002628bc1b28bc3004a28b2009c00f1466004c51a804113ea0a145168039000a001c51380f91456060c07e8a3d03ee) (ReplayFast.packedGroup 6 0x5fc557418d833a06345574461828a118224cc4991c810c6e557836315b50c6618d83188baf12d475745d193ae396a1e4c64f0791173640b86648b870304061862c85c7248c17145bb8a66134c33f86728b6f1824300890c89970ec4265419f8b6a16b20c4c19f158a0624511419f831a067c50445af8b5e06640c28a088b5f2abc0c48a108b5b194c74045a58d0e30a41c9459f87ea10622cec9d90831033e2de8585019e18b22cac5950c0a180c30089108b2b1654493860b1379165630386091229116e235826104c6116a285c50b034a140217ec01505761f82149c29305f911ce12d81a6866b0cd4239458d8ace1172002c0050bdd16162f785f101120dc22bfc57f052a0a64510457f943a0a84579457d8afa0d8c1af8ac48afb345c57b402d805a00740a442d785ae3b8a2bcc6bf0589128e150829f05322b921a0c619030d017e1a0805e879319341e4405f93c215dc02f40fb81f6128a2b7c35306aa01445a945458ae607ca2a0c3f902d911a623489b50a9a26e229fc96d079e25ea264c5c30c7a132229ec08701060b9a296c5ff0a0514ae72989428a433cf44ce40ed81da0ba20dfc3f7037e00c2288c9e30aa6221a282c1370df613ec15343e187c2106227ec5610a5a13f420884d8811b023453544ff938e106227ec52d1c2206ec0db84b3044e05e227dc33f056203661cb8beb01b113e615883fa89eb0b743f041bf838a06fc17f44f399860b34010439b9d76209412d88ee80d72e9403540938ad6024a080c39b020107ce32d81f2875f18046ea43698aca0eba195c07d0655044e1b48112816702cc2f7405d80ba1ba2138c567169503860138270807f00fc070421d81ca087217ec2fd0fb913c6198856e824b065409242558cce09521fdcef107f513b64cf89810fc62632275cb1d161618c458f44cb8996336a272c9cd1341136e08b8cfc89af15342ac888489970f741ea83df07622a02262c54b1026134426c84b107bd12de44b839b1119127e76a893e892f3a6449a44959d9624f2249c9830fc6263a248c6190475123633e82e2891320c4675882e890f390410581b888ff11fc2aa855d111111fe4e88559110111e623c88830ab2274a23cc5550aba222a084c1bb021206e221bc43710f111d628e8ce288e70f7c1aa447187ba014426c40638762079c0a3803107aa018a0f3c53109a614c40f382a681af388c3f081c3128a035a1dac333076a2e4a237c9c913351196232885c88db21ec1cf890888d70d4c1ac813f0669083e107820b0a05116e19a81fb06a90c8619088cb0ab2217a058c35306aa02c4278445988b6157422c442790fe109c4e7446788ce2f7446844698aa2155c4f24055854e015217cc22b05f2013c65541238aba048a233c55d0aaa2192232c39f1119118e0688b8e8607358c18144618762134222dc8c50abe218222cc55b10bd115e2f783a700090c0e143830305c5114606080d50945112e6b1845b0bdd111e1ce885c888b271c22b42358186034c11a4123873a048c0f8412f87aa04ba21dc02f003a09a21edc37f1139026e21983db013639e21efc14508750f5e2b383df09a613441eb82a687bf159c25883b1054e0f7c26c404d85c60134172405380a6134a21fcc8f0371069e30581a6887704c40184439867a1d8221bc39d1279109e43f855d110d10961988ba1076b0ed41a9406b866601ac66b81c502a9108e2b185b0883b02742b581e0809b0134135441b81822d3a194c1ff02ed081e67985b081df0b8c17380ef065106fe1038ef480c7018c0df431180c60c420d4c06303510c36031830c8433018c10c42a780c60a9a17fc06305fd019e031806680e3018c03840df80c6037a074c06301d1104e0318bd2880f018c642440380c6392a200c06312d50ffe031879887f7018c77f43f780c61d0a166c063059904be031812e866b018c19a43ef80c611421f6c063092d0fae0318eec87d3018c77943e380c636821dfc0630e450ede0318cb8876b018c3d640d780c6035a1d9c063167100c603180308763018c599415586e22352049c1c102aa024a1d7c5390456276a1d6c611013a0b9a1ccc02b1bd10dce328837180c6317a1b7c60f0d0508c60fe81d104610cde0318083184200c4599828d87ae2eaa11fcb51051907ee031813f066d03e607c823e834704240b940cd8872150205ec1a3158d019614a8a1680c7033405e83290fa6018c3ff88091b8a1fa43fc82751b86095c42c406380c61fa43f2837d0fa5018e032806303f61dfc760436d91fa2b0c1af8ab686d7068c562436785760e5a1b2c66915910d762b484d886af224c44f430f92920c3c4a7410389c6301c0068102865701ec0408a52849f1204317424b8b0a169a0d4c66b0a0e375c32781a8842701fc03d808114e9080e295856109b106fe59984d683531c3424641a3834613942708b1283472c542718b18806731043348243008e3104289803304d6053e19883768067090c6208033008e068c4484033808e00cc5e740f183460424065817281b716c410185a6816b195c330825d01e219d44dd405b908e21dc43e887b0cb6186c02d88731e1621e4476885c80b7016c286887d10f6186c32d887910ba23b40f981591c75016e423887700b621cc05a887110aa14ec253887d0ae621ec785861b0f6e1ef410986ff0ece054c3f18d810b31))) (q (ReplayFast.packedGroup 6 0x3a433e867f0ca2116c2b68d3902be16cc1de83c70b7a04cc019899d03e62682019cc9304ae26fc2e2876d0f161dcc3b38331174209840d1816f033e00cc28a811110a100ce5d0812d192616642cb82110916106463180330a5a07841c6837a833f260c2e8808512cd02c601c86691926095c19e403985aa0b0401c80b100bb196c30d84430f1a18d414d8498807302a40078897007219a41608339033d00e625182c105aa0afc1ad88b5117e186c41b87d10faa14540908039069215d201cc65b0b6a194c3cd834d03e216b46b6875307a20f34255805d08a9003e0548669001e0cc45d08039005e14bc1ea86730cfe1182007c6690a5e19cc16a82c10cfe0cec00780b10cb6186c2ea844305363c920cfc25d070604462ea884c801f14bc33486730cfe0cec33e80a9022238cc25781051b4e0f741ea83f91cb2057c3b8820d006208641288d59001e0b9a088c2c105aa128c3298111024f225c1a4821682231da43db88b71e1622fa04ac2cb012903fe32d865d11b502c64268383127d02a605880ff02222e8c09e846708f211fc0548126822303fc058819f02220a4427280a912fe15544ce4291916a155445d4111816214ec07f819f0222099c191827d0cee085c148831715d60d5c054899c86af164c2c4859115b22bb45ab8ae8852326842ab855912ea3c3c43e4217916e22ec46188bf1a1e3c2a0cfc6f504fa2414486890912021514446411186ae153414840ff8cd202c429d86730cfa0e841bf819f174601b464981111742095c08d81391c0203fc3c1846d0152119207fc19f066218241ba83a30f661edc79986530f4e16b43a480ff09d9067e10b839b04ce1824191819f0c12172c2d685b5127e26ac45f856f062e1304575437f8cd20f6c1988c9304ae0dfa1d0c669016214ec339867f027a16dc24b839b0742085e25b82170152127a1d0c5ad074216d449f44978cd204f41edc33907360dfe305890c824f049c48c855d10d5067e24b819f12fd0a461ed837f04b623c2058c291095202c426944c78662190a1bbc5db175e354c1bb80d102e502c6198866906460cf433080b11742324c09f86410236313c637837506f2129427b83a30802144c26389a112ca2672263c5ff0cc6260c4d585151a32131a331c60b062e25944bf89950a2a15c458646618cd20cc42928643816219061988c93174204fc0968c4f0bb5182e2ea89088a271904428433d86620cf446144d38cd20b0419c84d2895319a429786730cfe144c1988ba1192605143058c4f049212a2289c2c10676134e320833d0a260e0c054893e867b175445f433b8c9e0cec19e805309a604bc0a34641906e20f4054884c8a27384c47744a3917624ec1c18848853f20cc1c1886c8523095c649839a8347068c2898e450bb5068e1bb83751b0e068a032c2910946019450a429185360a4414f8a188c7b17544ce46338baa25fc683898a8aeb19e468a861b12ca21643b5876d05f62cdc3c58e5f0c6618d42ba89588c570cf43b145f38ca6156c315459d8ca618044f844c98032014c32785da84bf182412f434d8ca6172c389834d0ede1d1426441598c36196c3008b7f02b2061a12fc25f0b59163630d8d728a4f2fbc1d740238ace008c2c642ef85de172c5c2894104be24a2203c65317810e8612f84070742149a2b7c25f0a4d09b6028826c824f155409345278ca63aaa203c6091d7101b6088806c88033ad431e43ef92aa25021e9c9530be50ede01981ba82d72f1c0b543538562211219ac611075a0c0c0778400860733641e9833b06050436293810d02d6106c11a879d01de0ba41e98201076d0b4e37c814d07aa192c19240718cd60cc41a98261174200b42b7807103532ebc1bc41998a3a12bc198835300a20cd40cc80e907e22dc40d48bcf0b3905ae0b5863900de101c1f78baf05a5171e4ec80e8897b0ce403981c719ad04f609e8ba088030e2416943478dfe1c243b686530b8e19041a384bd0f2904be09784008a6f159411585368c7f15ac04c8e34885310a4018463d92f215344bd42198c72086231dcdf90d460aec0184639805e390a239c47307ed18562048e7e8abf182431c4499852a2162239c2bb07f50a8e30a82a30d450bae68a82eb0ed5058619f8160888716d43b787791cd23452206c31708e505862df8160851b12c4146409b803a026a19bc04b066d069e18b81a6864b00ec192842c84fb12bc335816b04fa038c0af83f107dd03be0778302850710242064091882a126201ac091006907fe2af844282f306ec0db81ff02f103be6b1828301dd02ce15980b281fb011407e452d98c62ddc172445188a23242288c52d0a0106ce651822103650ea628883a88c07180c300896e8c73096c2d6462b879e23e201cc03906a6098419a45118a9a155c46440fd97d203f45e744d789ae1442179c56b05e518a615a80d88c3b0aec06c445d9b6211721cac3950e25185e32a897c8c1704c40a28031077611822eac96512d2216222ac5b50ba9008e011845489ff13fc22a45ff8bfe181430489a68bff2434300890689733a8430f84b90f6d17f63298b848beb0f644b945f193de18d22f5c3cf1cce37c22f4c68719fa082c1c942158592085467e45e78ab635922ecc39117d60eaa0ccc3d507bd064e0c989ff03322a920c9c193031e28420bfc17f031e061454e417f954a) (q (ReplayFast.packedGroup 6 0x3904677867d06160c4c08481bb028e161429180130bba099400a888d1dba0b120a3c05100960b840b7401382ce034400d802b02ae05ec0b8801300ae05dc0a34157805605a40b383050afe0c4c18580d10bba39dc1d188a7106e055c243817902ea19cc32280e1117e095c45e896505b5055e453865f112e00ac00d83a319de19f42c28e51118218640ab88bc82ef00bc013801b03a20bfa0bac02f004e006c068868f05fe074420d41678756189c10081b902cd05be162888c82d72d1c3f0416983f20934144416780ae3ba441f415b8c361864473401189c6305c00886a0806f00dc0a5c51717f631820a4c14b029201445b440118e3e1b141f3801102b5043e0a58147021e13420b1c6530c021e6a0afc1691705056630883ed0c7e13ca002c60f198e0ad4326800480430fb401041579a061eec34f826f0c022d6c2f8834082a7194c20641178b66045a0a7c3330bb103a619980e8817b02f41b5405b8ca6016a09ec01b15cd04e630d865f166e1d4c71d835f08a904de3028f208267187c2fd82ea825f233447188e511c23b6446f412d842205ec007819d031e04bc5e7804502fe04b4554412f817e105c0bd800f030a06740c78ac518462aa2096c525024f05dc0ba80bf1911048e3008394823b149c72f41178c0a0e7c05882a3059d00ee66b864d007502c61cf80b082232e4c5be826a821b08c438540bd85ea02f2078c4530b6103be10a85a901721c2a076c0d5185d03a62ec83050fc102a65988e2d05c102166d8842c80db194c32a88d280bb229c0ab88b68067194c177400f9772003c02e803309e200bc212806c80670174007866b1b162e8464980510a460cc433880330152045c1bc8375029203b422d8261096a0fc41dd80e916e22f3c04240ed8cfa3804134824908ae0052054cc9300a2354c12180d101aa037c2c080e8806719ac2578b630331003e02e800f174600ca045c8e90073186472a400f80ba00cc334808b192600e4423842506622e840d283c101e20eec20c848b001e04f421389a3133626244d3897d0a1e02a2045c033027a19a45d08c93027210ec5ae8c6e80670cc43348033174204c41bb8c9280bb16e402e40858b8e106202ec05d0116003c042899b055235c429489a70cfa268c0b5865b0c360cd4181896f0c060e8c2478186810b0174045800f13360aa44c489a3134e186c78585730f6e1eec3de86ff0d3e1d9c042896f1e1e25f42aa850f1a3a1f8a039c79d01d9018e5f381b080bb022c007805d055235c433f82530cfa043202ec669001e0aa429d86730cfa135c4c489a7133610dc045806300b6048c08e805d087212f202ec05d01de106c7158e15076d018e334800f055214ec339867f0cfa022c08884391c6e01cc1d38e8b056207bc03141238ed21edc78589a2823b0adc4d341178cd618aa045c08b001e211c15440e78d8a1e5a045c00f01ce022c4d340e7801e266a045c08b001e045c23785ff04ce0c8c08e800f0a76039a08ec00f1179045e045800f099a14cc00785ff04ce0c8c45e80e7892a24f4483865704b20c5c3b4863715d604744d140b18c0a359c79040a98ae6165c6848e5e8117003c15440718cae228202ec2870732058a02dc6550cae251a020c69d09fd003e5dc86690b36003a019c331098e2e840d182611925003e0198401001d00ce007803301522e84649805104c20ec44c88da510dd00ce00784010066003c5c3813700823b3a019c4a3001e155401980b10522003a019c00f006615642a6855700ba016c09b804108d202d44db405d8ab21534431813700820ea2019c2c1001e15542ac85570cee02a433480710ce619f404580330a9619dc19d811101ce31fc234805d11650446077824308e209aa073c4c90bb600ac097408b853e2172038c00f0aaa19dc297803392fe017445a400f8cd200cc0078c930662095c31e89a0801f02a40078033084a0cc4334808b1b620f04649813d17422e8c1a88071005e0d0c0bd835b09e200e40b380f1083231cc4bf838513161c3c28785730e3e2c945458b20811714ec0074071992610940178ba1023604f4198866909e200e40a982570cb617544c1898f0926129c28785730e9500e619881a9029d00ce019899d117602d44d040338cd202a4007853b0ce619f401c8071127e19a4054800f0a7619cc33e803900e200cc4d580e70c02097425d86691316129c28785730cba048c045805b135204441a58339198e0e8c31941118ca60d342f38b73079639b44b8407180660444019825d016a202c4038071131e039e0b580ef0e6d01c632d85b5094e143c2b980710cf2181c1a3874d0eca1edc27384e90b32165c5d9823b07ca07dc0738623185901c632d85b50b5a0d142034033917e12ec4618033021a05ac0ac8335091e22ca01cc00f015201c401c893f0152003c0388039022302d44a14039807209f4058c983016a25fa01cc25d0162262c4bf89ab0cba15cc0458039135102c608880b1016a260a088c98f016b180402e40b18ae607cc05a852b06960d14058814c816b09747998039135902c625280b480e3003c038827d116901c645f8033806622da01cc0391e1e0b4a01cc66900e60ce429d86730cfa0ad466b8ec5022e001418685ba8067230c30081270b39003e0588669007202a45d08c9304c2098c198800f034614946c580df00e2) (ReplayFast.packedGroup 6 0x58a0b7c0190c1e0f5463f816682db183c135824902cf0acc0b1401982da0f5425780e309f205b41ea80191de2015200cc01902da0f5434084cf02ce059425780e3171a31fc171851d07d20ab40d982e91bee06d200cc16d07aa12bc0718b8d1de20fac0b88667003105b61ea851d07f2083c0b6816f171a31fc0078177010e05d20bbc51d041e0f545c68c7f001e0a9c15881758bba1084155416f895e038c5c68c7f020a1a0429e82e3071a0e241588741006105b628e83f9041e0f5425780e3171a10440ba816d0a3616040648b9102dd05b628e83f9041e0f5425780e3001e14140b683ea82eb14741fc84af1c621404324816507aa12bc0718b8d02e31bec0b7c15b006105b606383aa82cf041423a868107ba14f40184089811210a20b1c3d30bdd057e2da855e82b7091c1228e8516f903ce26c804501e5051e1fe8444803300ac00c85c1080504be4bb83490272058a038c65300e100fe260803f0a321c6c361411f90a20e044b1411382260a5414c8a06822728141508ab282231abc16b410f895e05b2084c99f12b6148445d41078ca6185a07dc5b504bd03ce08784d881cb015c032883681c3041433f8ba881bf38cc33f8d8a819b1544256857716fe397c3db876d0eae03341d740d7801e0b0a054cc41015102ce30780b281a3156c2f540a3898a26ba04fcba501ad025e3478523012314e442389db012216aa04ac11f073a15640e6408f9176003c4ef895a811b3ba41618381125901de26884d90c9e12c430e82a680c324ac78040479d421dd40d5404393823cac6f6403d9cf2027c73e8022807330ec61383be803f0e8c47a401380261f845b48b9300a2380c0098169003e2c24579835f114e004c00f8b0902d22bcc17d835f17260d0c2bf8be904fe2b8455f81ed030a00e41d2401f97260d0c0098169003e00f4021857f052a03cc13f8add0afa2ae46e08185007300e438b40439726004c711833302d2229c1af857d0b4a341448b8afd0d0a170c57f403d82d2004c00f80bf17262da40288e2302162e943f0824500620ccc57b8c57158a169463c8d0501be245c33383c10a01007e00f82951726004c711810b066605a4453857d0b4a081468281c6803f2e4c5b480510026388c5d287e1048a0ccc1a1816915ee0bc400f801302d22bdc2be8ab9114e07dc2bf83a5179e1c5c0bd80398e220e1200fc10b02d201dc1028c790afe199c06f806106e6189457f401380262e4c0b485dd16d2007c01c857f04fe00f40d68129066634145c5805104ae2e9473b8c69008e010c026880710fa26ac40582750c3e18843118add15e62ae472a80e503d60dc40aa831d0c763b740468974809b186c30c887b12fe26a432a837102aa18ec48481a712e1010e4b1861b12bd00e60098333172600f42ee803900ee06841058e211a0a057a01cc013066600f46828b9302d2010c2ec8313009a18a4453808b00710136009833300861764189803d1a0a2e4c2ee8b69003e05a476e804d00c3028c461404d95fe2c1c5878039047e2a62021c5dd00262da473b801f18d2010c357808a808705a457f8acb18ae2c3a01ec5dd00262da400f8b9300a20ccc73b8169179e043461480570afe20d441d8c691072186c01ccaff06c62b2a00fc21f01d1004e0098ee91e6d004e2ee80130072007c73b83a302d200f4313820b012a0c2c1828043011e199c677852302ca1044202867d1c2e14042c28e650a2212d400a80e105e6095c030804d117e25940974061802600f4313830b060a010c04a808f02ca33bc33e858502d20182047c20b0226348467e403d9cee004c6348169007900e60098e7702d200e413f8c69007b023c0b4804d117e186c57f8acb06c6229a01cc039002605a404a8097058601340da862706160c1401e80a38c3622fa04bc013012a05a4047c08f008d025673b8c68811f023c30d809506fa257a04ac08f0c3624fa030c04700c21864047ce51128501864a0837d12c100f657f8ae3160e2c3c01e80e504821a7415f86ee809b3944452403d95fe2b8c5568a99160e2c3c0e5803d011d011e04b83051c1d00e600985dd1cee0e8c0b4806104022fa41d58313060a010c5e7804702de095c026841b0b92148c34784fd082a192432286591c563af446a81c10b4e15b404a809707de00e4728409795fe0a545874095937e016c22c8095112a2294451897711410256728815b17f20d2c556404d9cee004c030804704020eac1828d950bba010c5e7822b02de0c4c5f482110746044413581d3063e385c17280fb0cfa19cc67781070cb21044200804d1ca22534275812f012a14fa026c3ef061e2caa023c0130bba39dc030820107560c140218bcf0626031c0268267058a1a740518db50456051c17f40438086011c17082c5009b2234477837d11ed004e0b4816706160c4c182857f00260b0c026810901a200640bc8cef0a4619f420d8097111a00542f782670c9a0b142278396812f025c17241578ac639ca068c167060a055c185801301a20134135816f85c2123462c86730442192467e415782ce0c2c18281690afe004c02681090586031c18985dd04ca2234162809f0146076c11581bf028f37e400a4109828e042413285791119042613582e118b202da026c16902ce0c142bf82c300260c2c0688e4119de19f4026816701a205a4182857f0586)))) (q (q (ReplayFast.packedGroup 6 0x1e00382b50a8e10cc21880d30015001e01c82730386003c00380930a8e01aa003c38b1cee01d2001c04f009200e403d807f011a0024003801104e629ec1c5800300eb10c404283150cd21082001c03900f6000c03f8477047239dc53b81e514b62e842c7856912f61f24090893a80230e3415a81dd047210c2004c039009e0234284807b0092000c04980751a3610cc2188009078a034c2418ec104aa02644008b3100220c9c197812117260c3a04cc07b00fe29f453d868514dd024e05388dd11ea36ac31c8324811b01f403d807f0a8e34d415a8a4c809f00e403d80490006020403f8a7506560e34541808d047229740498a950af6013c3e24093810201ec3428a9708fa2a442c787f6811b00e403d80810656070c2c08a950fea15c43fb404f810201ec0be8191149613bc54940498072020403d807f009e29d4195838d056a070c541804900b301ec040807f14ea36e42c08a970d0a2a52024c0390656075c040807b017201fc53a838d038a070c15882b5071e01e4061804903f60fdc0a08401088203b40ef404980f6020403f8a7500b20f0c400862500910166040807b065602e452e85d702e615ec5258a95064e060c5ed89fa809f00e402780d309020164035c433001709543fb800b0fd9016624180a7085601ac028816c809f029405580ad00f601fc218842d0c5e029c18a82b50b7a3b041428b7704e627e43438a6501ba291a024cca51ac629a201bc081006e20446cf881880730274040807b0fee00e4399803f901608dc3f640398fea1d5403e808119a500de03e808100f608dc04c87330cf6209a006c07d102a20ac41680591045002e405808100f608dc04c87330eaa1f7a004cb23096210ca000c1c9014a0024055807d010201fc2c3868f0aca000415e800b05be00fc56781d503a62a9c56f8535160a16c40c880370436287c36e840b0d8203d4581400b8d1e27a45dd85650016084c3478038801714d401f808100f60af416e8a6105b229fc347856500f22a4c0058a950b56169c11283ff07fa2a2426f800d14d20c241d9400d810201ec54480a5015e02ac056828f194a0462005c07b010200fc19582bd05ba298416c8a7f057e1a3c2c381c904120e34541800b1512003410e8a5d045a16841888a91152e18c4461400d810201ec14e840513f5002e195820900f6020454985650b0e07240058a69061207140068a5d181616c410e8279053a03dc4fd400d8656029405780ab015a01e4040807b03a208f40018a4b0302040a005c5870392020403d828f0016087452e400b86560824006800b010201ec116831115de2a5a01fc9e90d1e2eec2b280398a8e3c74410401194da2a6c2e78a8e8003000415e85650d1e14d404980111e06023401c804f03a616c201cc56505f2020403d807f03ca000c1168049007e29d44fd8d63007206545348a7f052e1f02046c68f15ae0a0a01fc08100f601fc5498a7915ae0ee42f28e8f0b4d00460468093100214d40008ba1057a0d0c2b28587039201ec03f801103ca078c001822b0d0e033c01f8a790bca2e046608e8d14d62a642e78a8c807f01ec03f803f14e229242f28b810302299c3e082750f8500fe0cb803e819f020403d8a871526292c0c0803e802314d40e480a5001201f403f80eb019e074c008844d15422b4456681251419033e29a856513b601e46798b27003a11aa008c0a5001201f4040801081271a3c04987fa80232b545078aa3024a2b4a000c08d057a1a3c00885350002036c067844903a20caa008c0110119036e2b281d901e1004609a82bd0aca1a3c29a80fd0002127406782770c1a036c20c81d1166a051c242832b07e210d2000c68f0a6a2e7c2b2813501fa04fc15e85870392004400081d10b6216ac605812b041226141e38c370666066a008c0b7040d00060528001015e02ac03e807b00fe0784526832b14aa27dc5e485e5148a3a340c5801114a102362b2868f00fa01ec03f8535011a0af422080e313b60da42d380db045a04141188b35149a0cac12785e5138610bc66d8e74820b159429a89db045a1a3c2d3810506ba1fb42ad8138820b14d403c808100f601fc6ad8ad700062a4c53a84bf020a203c09cc551103504162b28f0307ba0f541c684730c25038e15e808d0aca1a3c250849b020a089411585a10272038c141820281c70af4220808d020a08ac3f6855b01c504e603e807b00fe08c459a8a4d065617942184105894214d42b2868f0b0e07242d58d9d020a075420a812b130a0f1c017824f0a12029403d807f0a8e17942f1826d1d8227e452f82f714fa0a241498a6482570004055808100f62a4c52e814b13f5041603c85650d1e14d42d584a11b3a08241d981c9014a0024040807f195603ac0278cf3003a184c4c282b9154e287c58281251605023624e8369011a1f12071c08d0f8d0266040807b00fe08dc66a85de811315ac3068c8308be026404440cf893a108a059c1391e290236007817b011900ee2df80b28033037c00c851d001e12bc3338d8b0cfe1504082401981be12bc0718b8d18fe0f5400c80cf0ac2133c095803b02c6103c11a8b668077059473182cd0075058e28e80190c1e0f5463f8b591c62058c28483f3055e18b42f6412b8c1e16fc0b340cf820a04ac00c83d5095e038c63f80cf061a05bc02a40cf8c1e009c04380c7019e) (q (ReplayFast.packedGroup 6 0x13440a88bab09aa36ec00e803d017619fc34080110ce619a420a845105d208bc5c582331382011201ec4d10cfe054426a8dbb003a00f4339804b17160064135404b8cd2192400882330f3e04c402584190196071c67e404b93821014022c057002d00f62688bab1b76135433f8011007a028465180b7017e030c022403d89a219fc3408bab1b76007417184d5002200f41808e0f1ac203b407c804588320fd40ae801100d20d94720401d80220074029868107ba13540228051009600f41738301192203b42cf404d88c6019a021c53109620ec415381e8806708140fe81b880570ccc74340198056056a008c0e1175219fc71983d507961a3c02680190cce010c1338323095e053442980230b2a003c49883f9082201942858321002201540b080331179010e333851f001e010a026c51f001e199c5c580e10087043c1fc80de804f000c000c8c3117e22f43e888bb0002010a008c027002101260078168808f000c1c340438ca6048a020c98b111e236407d889a807f262c46c88c70be6233a01ec68105d100ee00188b6804b000c45d4023804614bc1ec8281028636942588cf90049008e0118da50c8e166a011c02307b21be400f40238a5e3694258864f05020f642b3803d027633e43be80770a0a09c4011827b007500f629783d919f20a046d286470c960a9402884b30a5e04f419b856707b203cc119800f18fe010c13885f508960bb40724025828a159c3be83df004a13ec01e403b8a620a341ec86f90ace31fc0208e788073000c45c402580560aec19f8e85004900de00188c28053121c7114025867e0d9a010c3bb08b9007e00180d6802f000c41b4011810e005c01480c71772004406280c90b0500462ec864d0c92100c5db83fa801b000c45a4001800215d2005c23300ad000e0078003166205ac0124003804a01245cb80030ce219bc6c7804880070094008800f1cee000c5c985dd0666012400480d880070094008800f16d22e4c02882570bba2e9473b83a31a7a105420b8be917162e5c0948c69007e007c200800b1356269c0998003135a0554486400b804a004400785dd16d234f420a841717262fa40068ba517162e5c0948e7718d2007c009827f080a014412b83a30cbe013434487b90f761de434f813700720ed40aa805f00b200ec08489a30016262200fc3331726003c0778096802300440108b93003e003c5f4804701f203a200fc049009e00dc00680110a7600fc0dc857d080a0db4030893d134e268c3fe8b8b04ea186c083897d0aba02c448383b500b226242718ab5157a007c3124061806e003429d81b9080a0db42be804f007e018c08d801100c2250c4d5880d171616d44c1855d00d6263c02c83b500062432035c4dd0a1e03444d085e112e901863298037001a14ec0dc8405082a15f4027803f00c6004405a893f171625fc2ae805f121211b418b825b058e054c2af803b022e25c202fc0b5002224fc5c5897f100614ec00783b500b2262c287899d0b92025c32480ee80b3199c25a8506809f00dc008804900c604d40104049801a0e040078048808f00dc006811306c60d840234037801a0e0400780370093047c42580b5109900de0128b97006e0092023ca1b05422bc201fc87d10f202d443d403b9352269405a89ac8073241408a890c806f398c7114025802200864a1893d016a24fa00acb6902221f82008c37d001b003c4af800f12c602d44ae400b8c3217e42b98491008e1eec14a878e80130c2c04383e3087d001e16e8e0080070e7c0af400190161fec00180070dfa00043ed839f0012154c3fa40078faa000c00087db073e01ec03f8605062e0b42000c0010fee1fd400380030022005403e808100f61fec0068607197a0f3c005875a802b154c347807d010201ec2a4875b0e6a0dbc2b087fb19ce1fba008c60f02ae1fb2003c07d0102001c3c2875d0fea32f42a4800d8d1e1fbc5d487f0800f020403f88050bbe1222000c0010f9a000403e8081001a0e743fa87e70666334c3ad877b0022201447a862907462e8400387ea802333ac3fd400d801a1564000807900fa020403d87e70fea334c3ad875f0e6a1b640fa8095039e1fbc3e2811b0a66004440280150fda213c405401587ae2c04015815b007500460408d9f101500362ac807d010201ec3fa8cd30ebe1b640e7811b1725002e39a81fe8013194c71c40038f9a00060008002800f01f40408cd318121e02001c7f5001e1fac3fb8003002a01f4040807b0a9a001c1998b970f8a334c2b880610eb61d743ab87f10e6a1ef43b28b9517321fbc1d1851507260bf42cb8cbf038a122c1e58089007d001e3f3837d0fa9000e01c8003000e002c6fd80088017001c2b5802500fa01ec03f80bf01a6070c526841d03c60ad41f18223086a388c1388e74801300e4001800700fa01ec03f8009149a295c1568e1d14b2003c1d58685149d00260018009071a3654007842080130d4c01c8003000e15ac0128009018203544a2809f075a3654135830711ba026a004c1c5000601e40ac400780f2020403d807f14ea0cac15681c30041000e01c807b0102001c03f8a75056a0cac0e180030ada1604006847b0fda2a44247880a8007001c040807b00722a5403f8a75056a0cac1c68a830386000c5cb8059001214a45498685152e11f4548858b011d002602f80370fed) (ReplayFast.packedGroup 5 0x840018015106e2e2c0038017068608440138033007f14340da811b007b22ec0068d070075009e00188ab115a011c454870f01ce341a010c0170006005441b8b8b0802001c0138021004e00ce0018015106e14ec2be4027804e000c00a88371716001c00b80310636005c0018015106e2e2c0188363000e08d420d8b5511f61384461862d1316186c57d4031915622b428788a8804f000c00a8837000e005c09a834f1a0a095c3278649004e1434339806f036a06dc208867f045210144618c6f0b9a22f41da83c9009a02f44b2898a804f005c0018015106e2e2c2008007004e008601088ac804f005c003800306c600e42bd803d15f1008668688aa802b000c02e817b000e00540968aaf17d234fc1ac4015800e005c0bd8003031216bc11c8d51158e00f401c4007801e0e8c71187e116d22e4c0858051002a14ec297814903ae001c3388682802b2e945c983a31c46042c5b487e1048a014401882570666005c1458b89000e0afc00a867f0cda104c01080a3004d00b65c98b690fc209145d28e230216014401883330cda36c200ac3a30fc22e4c5b48051000e388c5988333002e33bc3418d21042a00e400a88fb000600f200ac3a317262da43f082451712014400386af002a005c001803d116222f425c88ae802f1a3c5b4800f002e0e8c29a86730c92388c3f08b93174a042c1228051099600c400382bd0d0600b40778b2f082a00ca00bc017007e10542e4864906aa06b4025403f808a005c2e486491a0a196429c8b8b16d2148c3478003009e015402c803900a600fa02cc6491a0a119427a868280ab17dc34140538a9e154c430403f80da1a3c01f85a70ada2fe201fc06d093a39ec01f404f802e172429c800f0a46013c00e81b8809f19241aa8539001e168c0774045802e17243248b691726014434780450d06001c6828129005501160078b93025239dc2ee85c90c92341429c80ef005610540044017801e2da42918017136217745c98d3d0a6a0104022404b8a6a0ccc007868f01de16c2020c3330219005e0078b690a46005c020804b024e0ca40c9404193820102025c3191a7e05fa020c535002606245f4818c807b15dc2b888d68053140c28382c909b500765c9827f066616945e48d21005100662b38019003a1654001803d1179007600c8b8b0cfe0d942b485610ace004434086730c8e0074267841102f206ec7158072803319fc33986470c920064025801c803319fc2b48041003e057400c8b88808319fc33986490081012e267804186aa007a01ecb8b0ad2214c329854b00721e6c3aa8011008203fc25685771cf6150c1d181bd07260cb43c988be803b))) (q (q (ReplayFast.packedGroup 4 0x400188c300221004001801d004b225c010c003114e04bc45f401d800622f200bc5b50ed216342fe877709160f2c1f085d2802b111c44b40138006003c45f88a71186186c45e86010165002e01783eb05620e42004c04303cd001e32d865d1315000600780150022000c00b8525002600045cb8837004a14540064001802a14941998b930006005c00e8001106e17a40054001802a2e4c00e8d8b16d201445d283330cce000c003817b0252000406085dd0b86053c01682450d5e0a2c700841301160afc5888a25150a2c5c21e803480032e4c00a8b6900a2095c00b80110802000c00487e11c020afc0004009972604a400a801d0a4a39dc004802a803b1494199866704fe10140144015802a2e4c08d80170006001c297803c802b00545c98b690bba000c00e8021106e010469e80568043005c0098b8b0006003401d850f1175005600a8d211c4500560248003002a20dc0038021008a009c1088003002a20dc5c58007002e00fa013c007002a000c41b8b8b0042009c01888cf0066011629d8ac48067001c54e850d098206dc2088ac08063001c00a8003106e2e2c0108033083e0032013c0330042001c5578003002a20dc5c58017026a06bc11a841b00262d540188ac70ae6230c3168027131500ce00180171175009e30d8abc8043) (ReplayFast.packedGroup 3 0x22ca002c00f0002000c461801d000a023c00a854d007100560018024800b000400580031186004401d801d000a152c01c85630042033444c40058002007c347800b0006230c30d8011000a007430080710122089c12580010006007c3478011012208ac00a85c90c8e122c24e8615001235ca005c003117d00263478001003e000c008854b08b208ac04840058002007c0648e77000a00640058008800b000400d8e7701aa001431280030116009c008803b003a230c00f800d0a1e023c3478b3f093614dc22c8024804f000c58d8aff06be229a00dc027001e020c14481f90017006c0054027801e02a2008c00f0a46)) (q (ReplayFast.packedGroup 2 0x12742ca84150006002c00e84b7002d001e00280110002004c34780070006007c01d888d0016007425b88c300e214dc006800f019a00e2006c61b0c0a000c13b80230ada003472f811d1e0e130c2ae87b70202216a009c013000a004400080030076002c04784b71186123c00780230802167400e400f8006) (ReplayFast.packedGroup 1 0x6000429d801e8007001c00984090d1e19cc3238cdb093a00dc00480130002001c204868f0ce6191c66d805b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23679 : (runProg 6 (evenMask 217) (s23679,get4 s23679 0) p23679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h63 h64 h84 h93 h94 h96 h100 h109 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u100 Z2700 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2706 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2709 100) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23679 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),Z6744,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u116 (R u100 Z1852 100) 116),(R u62 Z2783 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5016 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z6988,Z943,Z943⟩,(R u71 Z2018 71),(R u126 Z3207 126)⟩,⟨⟨Z387,(R (R Z5238 u32 32) u96 96),Z387,Z387⟩,⟨(R u71 Z1158 71),Z7639,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2236,Z3546⟩,⟨⟨Z550,(R (R Z5613 u32 32) u96 96),Z550,Z550⟩,(R u28 Z1402 28),(R (R Z2451 u109 109) u127 127),Z3805⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4607,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z784 u32 32),Z6835,(R Z784 u32 32),(R Z784 u32 32)⟩,Z1893,(R u63 Z2842 63)⟩,⟨⟨Z295,(R (R Z5082 u84 84) u114 114),Z295,Z295⟩,⟨(R u28 Z987 28),Z7056,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u100 Z2074 100),Z3351⟩,⟨⟨Z456,(R (R Z5289 u109 109) u120 120),Z456,Z456⟩,⟨(R (R Z1229 u84 84) u96 96),Z7827,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2272,Z3644⟩,⟨⟨Z573,(R (R (R Z5635 u32 32) u96 96) u120 120),Z573,Z573⟩,(R (R Z1521 u29 29) u32 32),Z2489,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4800 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z6898,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1948,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z7257,Z1077,Z1077⟩,Z2151,Z3415⟩,⟨⟨Z484,(R (R Z5348 u32 32) u96 96),Z484,Z484⟩,(R u121 (R u93 Z1280 93) 121),(R Z2316 u61 61),Z3707⟩,⟨⟨(R Z625 u29 29),(R Z5753 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u65 Z1700 65),(R (R Z2556 u114 114) u115 115),(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z6953,Z895,Z895⟩,Z1977,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5172 u84 84) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z7440,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2196,Z3498⟩,⟨⟨Z519,(R (R Z5439 u32 32) u96 96),Z519,Z519⟩,(R u28 Z1347 28),(R u126 Z2386 126),Z3756⟩,⟨⟨(R Z702 u94 94),(R Z5799 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1765,(R Z2744 u61 61),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z6755,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u116 (R u100 Z1856 100) 116),(R u62 Z2790 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5037 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z967 u84 84) u115 115),Z7016,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u71 Z2023 71),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z7701,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2240,Z3564⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u93 Z1484 93),Z2455,Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4651 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z795,Z6885,Z795,Z795⟩,Z1903,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨(R u7 Z306 7),(R Z5092 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z7141,Z1046,Z1046⟩,(R u57 Z2089 57),Z3357⟩,⟨⟨Z469,(R Z5303 u115 115),Z469,Z469⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z7845,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R u124 Z2278 124),Z3651⟩,⟨⟨Z579,(R (R (R Z5643 u32 32) u96 96) u115 115),Z579,Z579⟩,(R u93 Z1591 93),Z2502,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4831 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z6909,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1956,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z5140 u84 84) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z7264,Z1082,Z1082⟩,Z2161,Z3425⟩,⟨⟨Z488,(R Z5382 u109 109),Z488,Z488⟩,(R u28 Z1299 28),(R Z2321 u61 61),Z3713⟩,⟨⟨Z652,(R (R Z5762 u109 109) u114 114),Z652,Z652⟩,Z1706,Z2585,Z4023⟩⟩,⟨⟨⟨Z141,Z4927,Z141,Z141⟩,⟨(R (R Z913 u84 84) u114 114),Z6965,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u7 Z1987 7),(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5184 u84 84) u115 115) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),Z7517,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2212,Z3505⟩,⟨⟨Z526,(R (R Z5599 u32 32) u96 96),Z526,Z526⟩,Z1379,(R u126 Z2393 126),Z3763⟩,⟨⟨(R u7 Z707 7),(R (R Z5828 u109 109) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1788 u36 36),Z2758,(R (R Z4318 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4523 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z6784,Z758,Z758⟩,(R u116 (R u100 Z1860 100) 116),(R u126 Z2818 126)⟩,⟨⟨Z270,(R (R Z5065 u84 84) u109 109),Z270,Z270⟩,⟨(R u28 Z972 28),Z7022,(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2052 u36 36),Z3318⟩,⟨⟨(R u65 Z424 65),(R Z5262 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z7775,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2246,Z3583⟩,⟨⟨Z559,(R (R (R Z5625 u32 32) u96 96) u109 109),Z559,Z559⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2465,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4711 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z805 u96 96),Z6889,(R Z805 u96 96),(R Z805 u96 96)⟩,(R Z1921 u109 109),Z2888⟩,⟨⟨(R u7 Z312 7),(R Z5098 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1054 93),Z7198,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u121 Z2117 121),Z3378⟩,⟨⟨Z476,(R Z5319 u109 109),Z476,Z476⟩,(R u121 Z1265 121),(R u100 Z2283 100),Z3670⟩,⟨⟨(R Z593 u92 92),Z5710,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u1 Z1666 1),Z2506,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4835 u32 32) u96 96) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),Z6925,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1963,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z5150 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1100,Z7339,Z1100,Z1100⟩,(R Z2183 u122 122),Z3443⟩,⟨⟨Z492,(R (R Z5394 u109 109) u120 120),Z492,Z492⟩,Z1322,(R u62 Z2356 62),Z3722⟩,⟨⟨Z679,(R Z5769 u115 115),Z679,Z679⟩,Z1732,Z2633,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4981 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z917,Z6974,Z917,Z917⟩,(R u7 Z1995 7),(R u124 (R u116 Z3114 116) 124)⟩,⟨⟨(R u71 Z364 71),(R Z5200 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z7579,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2223,Z3521⟩,⟨⟨Z540,(R (R (R Z5603 u32 32) u96 96) u115 115),Z540,Z540⟩,Z1387,(R u63 Z2404 63),Z3780⟩,⟨⟨(R u7 Z716 7),(R (R Z5857 u114 114) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1793 100),(R Z2769 u125 125),(R (R Z4435 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),Z6807,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u100 Z1866 100),(R u63 Z2827 63)⟩,⟨⟨Z291,(R Z5077 u84 84),Z291,Z291⟩,⟨(R u28 Z978 28),Z7033,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2058,Z3325⟩,⟨⟨Z436,Z5270,Z436,Z436⟩,⟨(R Z1203 u32 32),Z7791,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2268 u36 36) u60 60),Z3611⟩,⟨⟨(R u28 Z563 28),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R u93 Z1499 93) u125 125),(R Z2477 u64 64),Z3839⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4763 u84 84) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z810 u96 96),Z6894,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1925,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1064 93),Z7223,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R Z2131 u109 109),Z3386⟩,⟨⟨Z480,(R (R (R Z5344 u32 32) u96 96) u109 109),Z480,Z480⟩,(R u121 (R u93 Z1274 93) 121),(R u124 Z2287 124),Z3689⟩,⟨⟨(R Z597 u92 92),(R Z5733 u115 115),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u65 Z1692 65),(R u57 Z2516 57),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4880 u109 109) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z6931,Z875,Z875⟩,Z1973,Z3018⟩,⟨⟨Z334,(R (R Z5159 u84 84) u114 114),Z334,Z334⟩,⟨Z1106,Z7400,Z1106,Z1106⟩,(R Z2188 u122 122),Z3458⟩,⟨⟨Z514,(R (R (R Z5435 u32 32) u96 96) u109 109),Z514,Z514⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u62 Z2364 62),Z3737⟩,⟨⟨Z689,(R Z5783 u120 120),Z689,Z689⟩,(R u100 Z1749 100),Z2735,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4985 u32 32) u96 96) u114 114),Z194,Z194⟩,⟨Z938,Z6978,Z938,Z938⟩,(R u71 Z2010 71),(R u62 Z3192 62)⟩,⟨⟨(R u71 Z368 71),Z5212,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z7602,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2232,Z3531⟩,⟨⟨Z545,(R (R (R Z5609 u32 32) u96 96) u109 109),Z545,Z545⟩,(R Z1391 u92 92),Z2432,Z3787⟩,⟨⟨(R u7 Z723 7),Z6719,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u116 (R u100 Z1847 100) 116),(R u62 Z2774 62),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),Z6749,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1853 100),(R u62 Z2786 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5018 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,Z7003,Z954,Z954⟩,(R u71 Z2019 71),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z7661,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2237,Z3547⟩,⟨⟨Z551,(R (R (R Z5614 u32 32) u96 96) u120 120),Z551,Z551⟩,(R u28 Z1408 28),(R Z2452 u127 127),Z3806⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4623 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,Z6852,Z785,Z785⟩,Z1894,(R u63 Z2843 63)⟩,⟨⟨Z296,(R (R Z5083 u84 84) u115 115),Z296,Z296⟩,⟨Z1023,Z7062,Z1023,Z1023⟩,(R Z2080 u120 120),Z3352⟩,⟨⟨Z459,(R Z5292 u114 114),Z459,Z459⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z7829,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,(R u124 Z2274 124),Z3645⟩,⟨⟨Z574,(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),Z574,Z574⟩,Z1553,Z2495,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4827 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z6900,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1949,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5124 u32 32) u84 84) u96 96) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,Z7258,Z1078,Z1078⟩,Z2154,Z3420⟩,⟨⟨Z485,(R (R (R Z5349 u32 32) u96 96) u120 120),Z485,Z485⟩,Z1288,(R Z2318 u61 61),Z3708⟩,⟨⟨(R u93 Z628 93),Z5754,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u65 Z1701 65),(R Z2581 u52 52),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4913 u84 84) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z6955,Z907,Z907⟩,(R u7 Z1981 7),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5179 u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z7485,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2198,Z3500⟩,⟨⟨Z522,(R (R (R Z5440 u32 32) u96 96) u120 120),Z522,Z522⟩,(R u28 Z1349 28),(R u126 Z2388 126),Z3758⟩,⟨⟨(R Z703 u94 94),(R (R Z5817 u109 109) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1779,Z2748,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4459 u32 32) u96 96) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),Z6760,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1857 100),(R u62 Z2792 62)⟩,⟨⟨Z247,(R Z5039 u120 120),Z247,Z247⟩,⟨(R (R Z968 u84 84) u115 115),Z7017,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z2030,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5243 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z7708,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2241,Z3566⟩,⟨⟨Z555,(R (R (R Z5620 u32 32) u96 96) u115 115),Z555,Z555⟩,(R u93 Z1485 93),Z2459,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4659,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,Z6886,Z797,Z797⟩,Z1909,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u7 Z308 7),(R Z5093 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1049 u29 29),Z7158,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u57 Z2093 57),Z3359⟩,⟨⟨Z470,(R Z5307 u120 120),Z470,Z470⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z7850,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R u100 Z2279 100),Z3661⟩,⟨⟨Z581,(R (R (R (R Z5644 u32 32) u96 96) u115 115) u120 120),Z581,Z581⟩,(R (R Z1604 u96 96) u127 127),Z2503,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4832 u32 32) u96 96) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z6911,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1957,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z327 71),(R Z5141 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1087,Z7289,Z1087,Z1087⟩,Z2166,Z3427⟩,⟨⟨Z489,Z5383,Z489,Z489⟩,(R u28 Z1300 28),Z2348,Z3716⟩,⟨⟨Z663,(R Z5764 u109 109),Z663,Z663⟩,Z1712,(R Z2586 u52 52),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,Z4930,Z162,Z162⟩,⟨(R (R Z914 u84 84) u114 114),Z6967,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R u7 Z1990 7),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5187 u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z7518,Z1129,Z1129⟩,Z2217,Z3506⟩,⟨⟨Z529,(R (R (R Z5600 u32 32) u96 96) u109 109),Z529,Z529⟩,Z1381,(R u126 Z2394 126),Z3775⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1789 u36 36),Z2761,(R (R Z4319 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4524 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z765,Z6789,Z765,Z765⟩,(R u116 (R u100 Z1861 100) 116),(R (R Z2821 u114 114) u120 120)⟩,⟨⟨Z271,(R Z5066 u84 84),Z271,Z271⟩,⟨Z973,Z7023,Z973,Z973⟩,(R Z2053 u36 36),Z3319⟩,⟨⟨(R u65 Z427 65),Z5264,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z7778,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2249,Z3603⟩,⟨⟨(R u28 Z560 28),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2467,Z3833⟩⟩,⟨⟨⟨Z35,(R (R Z4738 u32 32) u96 96),Z35,Z35⟩,⟨(R Z807 u96 96),Z6890,(R Z807 u96 96),(R Z807 u96 96)⟩,(R Z1922 u109 109),(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,Z7216,Z1056,Z1056⟩,(R u121 Z2119 121),Z3382⟩,⟨⟨Z477,(R (R Z5341 u32 32) u96 96),Z477,Z477⟩,(R u121 (R u93 Z1268 93) 121),(R u124 Z2284 124),Z3671⟩,⟨⟨Z594,(R Z5725 u109 109),Z594,Z594⟩,(R u1 Z1672 1),Z2507,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4868 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z6926,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1966,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5151 u84 84) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1101,Z7371,Z1101,Z1101⟩,(R Z2185 u122 122),Z3445⟩,⟨⟨Z493,(R Z5397 u114 114),Z493,Z493⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u62 Z2358 62),Z3732⟩,⟨⟨Z680,(R Z5771 u120 120),Z680,Z680⟩,(R u100 Z1739 100),(R Z2634 u52 52),(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4982 u32 32) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z924,Z6975,Z924,Z924⟩,(R u7 Z1996 7),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩,⟨⟨(R u71 Z365 71),Z5201,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z7584,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2224,Z3522⟩,⟨⟨Z541,(R (R Z5604 u32 32) u96 96),Z541,Z541⟩,(R Z1388 u92 92),(R u63 Z2407 63),Z3782⟩,⟨⟨(R u7 Z719 7),Z6029,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1796 100),(R Z2770 u125 125),(R (R (R Z4437 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4559 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z6809,Z780,Z780⟩,Z1871,(R u63 Z2830 63)⟩,⟨⟨Z292,(R Z5079 u84 84),Z292,Z292⟩,⟨(R u28 Z981 28),Z7035,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u100 Z2061 100),Z3326⟩,⟨⟨Z440,Z5273,Z440,Z440⟩,⟨Z1205,Z7793,Z1205,Z1205⟩,Z2269,Z3613⟩,⟨⟨Z564,(R (R (R Z5632 u32 32) u96 96) u114 114),Z564,Z564⟩,(R u62 Z1518 62),(R Z2478 u64 64),Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4765 u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z6895,Z811,Z811⟩,Z1928,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1067 93),Z7224,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2136,Z3388⟩,⟨⟨Z481,(R (R Z5345 u32 32) u96 96),Z481,Z481⟩,(R u121 Z1276 121),(R u124 (R u100 Z2288 100) 124),Z3690⟩,⟨⟨(R Z598 u92 92),(R Z5739 u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u65 Z1694 65),(R u57 Z2518 57),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4905 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,Z6934,Z877,Z877⟩,Z1974,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z335 7),(R (R Z5160 u84 84) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z7414,Z1108,Z1108⟩,Z2189,Z3469⟩,⟨⟨Z515,(R (R Z5436 u32 32) u96 96),Z515,Z515⟩,Z1341,(R u62 Z2365 62),Z3738⟩,⟨⟨Z693,(R (R Z5790 u109 109) u114 114),Z693,Z693⟩,(R u100 Z1751 100),(R Z2740 u61 61),(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,Z6979,Z940,Z940⟩,(R u71 Z2012 71),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z5214 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z7604,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2233,Z3533⟩,⟨⟨Z546,(R (R Z5610 u32 32) u96 96),Z546,Z546⟩,(R Z1392 u92 92),(R (R Z2448 u109 109) u127 127),Z3789⟩,⟨⟨(R u7 Z725 7),Z6725,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1849 100),(R u62 Z2777 62),(R (R (R Z4447 u32 32) u96 96) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4455 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z6751,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 (R u100 Z1854 100) 116),(R u62 Z2787 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5030 u109 109) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),Z7008,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2021 71),(R u63 Z3231 63)⟩,⟨⟨(R u1 Z392 1),(R (R Z5240 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z7674,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2238,Z3548⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R Z2453 u109 109) u127 127),Z3808⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4624 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z788,Z6855,Z788,Z788⟩,Z1895,(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z302 7),(R (R Z5085 u84 84) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1027,Z7073,Z1027,Z1027⟩,Z2083,Z3353⟩,⟨⟨Z462,(R Z5299 u114 114),Z462,Z462⟩,⟨(R (R Z1231 u84 84) u120 120),Z7837,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u124 (R u100 Z2276 100) 124),Z3647⟩,⟨⟨Z576,(R (R (R Z5639 u32 32) u96 96) u114 114),Z576,Z576⟩,(R (R Z1574 u29 29) u32 32),Z2498,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4829 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z6901,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1951,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),(R Z5138 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,Z7261,Z1079,Z1079⟩,Z2157,Z3422⟩,⟨⟨Z486,Z5366,Z486,Z486⟩,(R u28 Z1289 28),(R Z2319 u61 61),Z3710⟩,⟨⟨(R u93 Z631 93),(R Z5756 u115 115),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u65 Z1703 65),(R Z2582 u52 52),(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z911 u84 84),Z6959,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u7 Z1984 7),(R u57 Z3034 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5180 u84 84) u114 114) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),Z7490,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2207,Z3501⟩,⟨⟨Z523,(R (R Z5485 u109 109) u120 120),Z523,Z523⟩,Z1358,(R u126 Z2390 126),Z3759⟩,⟨⟨(R Z704 u94 94),(R (R Z5818 u109 109) u115 115),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1782,Z2755,(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4460 u32 32) u96 96) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z6767,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u116 (R u100 Z1858 100) 116),(R u126 Z2806 126)⟩,⟨⟨Z267,(R (R (R Z5060 u32 32) u84 84) u96 96),Z267,Z267⟩,⟨(R Z969 u115 115),Z7018,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2038,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z7727,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2242,Z3570⟩,⟨⟨(R u28 Z556 28),(R (R Z5621 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u93 Z1487 93),Z2461,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4663 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,Z6887,Z799,Z799⟩,(R Z1919 u109 109),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z309 7),(R Z5095 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1051 93),Z7169,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u57 Z2095 57),Z3373⟩,⟨⟨Z472,(R (R Z5314 u32 32) u96 96),Z472,Z472⟩,Z1235,Z2281,Z3663⟩,⟨⟨Z583,(R (R (R Z5647 u32 32) u96 96) u120 120),Z583,Z583⟩,Z1659,Z2504,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4833 u32 32) u96 96) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z6920,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1960,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z5142 u84 84) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z7335,Z1088,Z1088⟩,Z2171,Z3428⟩,⟨⟨Z490,(R Z5387 u120 120),Z490,Z490⟩,(R u28 Z1302 28),(R u62 Z2351 62),Z3718⟩,⟨⟨Z675,(R (R Z5765 u109 109) u120 120),Z675,Z675⟩,Z1720,Z2629,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4939 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z915 u114 114),Z6968,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u7 Z1992 7),(R u124 (R u116 Z3102 116) 124)⟩,⟨⟨(R u71 Z362 71),Z5193,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z7519,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2220,Z3517⟩,⟨⟨Z535,(R (R Z5601 u32 32) u96 96),Z535,Z535⟩,Z1384,Z2401,Z3776⟩,⟨⟨(R u7 Z713 7),(R (R Z5832 u109 109) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1790 u36 36),(R Z2766 u125 125),(R (R Z4427 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z771,Z6793,Z771,Z771⟩,(R u116 (R u100 Z1863 100) 116),Z2825⟩,⟨⟨Z288,(R Z5073 u84 84),Z288,Z288⟩,⟨(R u28 Z975 28),Z7024,(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2055 u36 36),Z3321⟩,⟨⟨(R u65 Z428 65),(R Z5265 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z7779,Z1182,Z1182⟩,Z2255,Z3606⟩,⟨⟨Z561,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),Z561,Z561⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2472,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4753 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u96 96),Z6892,(R Z808 u96 96),(R Z808 u96 96)⟩,(R Z1923 u109 109),(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1058 93),Z7218,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u121 Z2123 121),Z3384⟩,⟨⟨Z478,(R (R Z5342 u32 32) u96 96),Z478,Z478⟩,(R u121 Z1270 121),(R u124 (R u100 Z2285 100) 124),Z3675⟩,⟨⟨(R Z595 u92 92),(R (R Z5727 u109 109) u115 115),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u1 Z1674 1),(R u57 Z2509 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4869,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,Z6928,Z859,Z859⟩,Z1971,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z5157 u84 84) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1102,Z7384,Z1102,Z1102⟩,(R Z2186 u122 122),Z3446⟩,⟨⟨Z499,(R (R Z5409 u115 115) u120 120),Z499,Z499⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u62 Z2360 62),Z3733⟩,⟨⟨Z683,(R Z5779 u115 115),Z683,Z683⟩,(R u100 Z1740 100),(R Z2635 u52 52),(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z926,Z6976,Z926,Z926⟩,(R u7 Z1997 7),(R u62 Z3190 62)⟩,⟨⟨(R u71 Z366 71),(R Z5205 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z7598,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2226,Z3524⟩,⟨⟨Z543,(R (R (R Z5605 u32 32) u96 96) u120 120),Z543,Z543⟩,(R Z1389 u92 92),(R u63 Z2411 63),Z3784⟩,⟨⟨(R u7 Z720 7),Z6713,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1817 u115 115),(R Z2771 u125 125),(R (R (R Z4439 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z782 u32 32),Z6814,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1879,(R u63 Z2834 63)⟩,⟨⟨Z293,(R (R Z5080 u84 84) u109 109),Z293,Z293⟩,⟨Z982,Z7044,Z982,Z982⟩,(R u100 Z2067 100),Z3328⟩,⟨⟨Z444,(R Z5274 u120 120),Z444,Z444⟩,⟨(R Z1206 u32 32),Z7808,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u100 Z2270 100),Z3620⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u62 Z1519 62),Z2485,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4771 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z6896,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1931,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5121 u32 32) u84 84) u96 96) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,Z7226,Z1072,Z1072⟩,Z2145,Z3390⟩,⟨⟨Z482,(R (R (R Z5346 u32 32) u96 96) u114 114),Z482,Z482⟩,(R u121 Z1277 121),Z2304,Z3691⟩,⟨⟨Z599,(R (R Z5740 u114 114) u120 120),Z599,Z599⟩,(R u65 Z1695 65),(R u121 Z2550 121),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z879,Z6940,Z879,Z879⟩,Z1975,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z337 7),(R (R Z5165 u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1109,Z7419,Z1109,Z1109⟩,Z2191,Z3471⟩,⟨⟨Z517,(R (R (R Z5437 u32 32) u96 96) u114 114),Z517,Z517⟩,(R u28 Z1343 28),(R u62 Z2367 62),Z3739⟩,⟨⟨(R Z699 u94 94),(R (R Z5791 u109 109) u115 115),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u100 Z1753 100),(R Z2741 u61 61),Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,Z6981,Z941,Z941⟩,(R u71 Z2013 71),(R u126 Z3201 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5236 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z7627,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2234,Z3534⟩,⟨⟨Z547,(R (R (R Z5611 u32 32) u96 96) u114 114),Z547,Z547⟩,(R u28 Z1396 28),(R Z2449 u109 109),Z3801⟩,⟨⟨(R u71 Z733 71),Z6731,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u116 (R u100 Z1850 100) 116),(R u62 Z2780 62),(R (R (R Z4448 u32 32) u96 96) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4457 u32 32) u96 96) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z6753,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1855 100),(R u62 Z2789 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5036 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z966 u84 84) u115 115),Z7010,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u71 Z2022 71),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z7684,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2239,Z3550⟩,⟨⟨Z553,(R (R Z5618 u32 32) u96 96),Z553,Z553⟩,(R (R u28 Z1418 28) u60 60),Z2454,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4635 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z791,Z6884,Z791,Z791⟩,Z1897,(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),Z7112,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u57 Z2086 57),Z3355⟩,⟨⟨Z466,(R (R Z5300 u114 114) u120 120),Z466,Z466⟩,⟨(R (R Z1232 u96 96) u120 120),Z7839,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u100 Z2277 100),Z3649⟩,⟨⟨Z577,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),Z577,Z577⟩,(R u93 Z1590 93),Z2501,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4830 u32 32) u96 96) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),Z6905,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1954,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),(R Z5139 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1081,Z7262,Z1081,Z1081⟩,Z2159,Z3424⟩,⟨⟨Z487,(R Z5376 u114 114),Z487,Z487⟩,(R u28 Z1291 28),(R Z2320 u61 61),Z3712⟩,⟨⟨(R Z647 u109 109),(R Z5761 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,(R u65 Z1704 65),(R Z2584 u52 52),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4924 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u114 114),Z6963,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R u7 Z1986 7),(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u7 Z343 7),(R (R Z5183 u84 84) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),Z7508,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2210,Z3503⟩,⟨⟨Z525,(R (R Z5598 u32 32) u96 96),Z525,Z525⟩,Z1378,(R u126 Z2391 126),Z3762⟩,⟨⟨Z705,(R (R Z5820 u109 109) u120 120),Z705,Z705⟩,(R Z1787 u36 36),Z2757,(R (R Z4263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z6773,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1859 100),(R u126 Z2807 126)⟩,⟨⟨Z268,(R Z5064 u84 84),Z268,Z268⟩,⟨Z971,Z7019,Z971,Z971⟩,Z2044,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R u65 Z422 65),Z5261,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z7729,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2243,Z3581⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5622 u32 32) u96 96) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u93 Z1490 93),Z2463,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4683 u114 114) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z802,Z6888,Z802,Z802⟩,Z1920,(R (R Z2877 u115 115) u127 127)⟩,⟨⟨(R u7 Z310 7),(R (R Z5097 u84 84) u115 115),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1053,Z7193,Z1053,Z1053⟩,(R u121 Z2112 121),Z3375⟩,⟨⟨Z473,Z5318,Z473,Z473⟩,(R u57 Z1239 57),(R u124 (R u100 Z2282 100) 124),Z3665⟩,⟨⟨Z585,(R Z5709 u109 109),Z585,Z585⟩,(R u1 Z1663 1),Z2505,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4834 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z6923,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1962,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z329 71),(R Z5148 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1098,Z7337,Z1098,Z1098⟩,Z2180,Z3430⟩,⟨⟨Z491,(R Z5390 u109 109),Z491,Z491⟩,Z1313,(R u62 Z2354 62),Z3719⟩,⟨⟨Z677,(R Z5768 u114 114),Z677,Z677⟩,Z1729,Z2632,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4980 u32 32) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z916 u84 84) u114 114),Z6973,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R u7 Z1993 7),(R u124 (R u116 Z3105 116) 124)⟩,⟨⟨(R u71 Z363 71),(R (R Z5195 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z7565,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2222,Z3519⟩,⟨⟨Z538,(R (R (R Z5602 u32 32) u96 96) u114 114),Z538,Z538⟩,Z1385,Z2402,Z3778⟩,⟨⟨(R u7 Z714 7),(R (R Z5844 u115 115) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1791,(R Z2767 u125 125),(R (R Z4431 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,Z6795,Z776,Z776⟩,(R u116 (R u100 Z1864 100) 116),Z2826⟩,⟨⟨Z290,(R (R (R Z5075 u32 32) u84 84) u96 96),Z290,Z290⟩,⟨Z976,Z7026,Z976,Z976⟩,(R u100 Z2057 100),Z3322⟩,⟨⟨(R u65 Z431 65),Z5268,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,Z7786,Z1195,Z1195⟩,(R (R Z2267 u36 36) u60 60),Z3609⟩,⟨⟨(R u28 Z562 28),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z2475 u64 64),Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z809 u96 96),Z6893,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1924,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),Z7220,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u121 Z2125 121),Z3385⟩,⟨⟨Z479,(R (R Z5343 u32 32) u96 96),Z479,Z479⟩,(R u121 Z1271 121),(R u100 Z2286 100),Z3677⟩,⟨⟨(R Z596 u92 92),(R (R Z5729 u109 109) u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u65 Z1689 65),(R u57 Z2512 57),Z3882⟩⟩,⟨⟨⟨Z87,(R Z4876 u109 109),Z87,Z87⟩,⟨Z864,Z6929,Z864,Z864⟩,Z1972,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z333 71),(R Z5158 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,Z7394,Z1103,Z1103⟩,(R Z2187 u122 122),Z3449⟩,⟨⟨Z503,(R (R Z5432 u32 32) u96 96),Z503,Z503⟩,(R (R Z1339 u94 94) u122 122),(R u62 Z2362 62),Z3735⟩,⟨⟨Z685,(R (R Z5780 u115 115) u120 120),Z685,Z685⟩,Z1743,Z2719,(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4984 u32 32) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z935,Z6977,Z935,Z935⟩,(R u71 Z2007 71),(R u62 Z3191 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z5209 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z7601,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2228,Z3527⟩,⟨⟨Z544,(R (R Z5608 u32 32) u96 96),Z544,Z544⟩,(R Z1390 u92 92),(R u63 Z2413 63),Z3786⟩,⟨⟨(R u7 Z722 7),Z6715,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1846 100),Z2772,(R (R Z4443 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z783 u32 32),Z6823,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1888,(R u63 Z2836 63)⟩,⟨⟨Z294,(R Z5081 u84 84),Z294,Z294⟩,⟨(R u28 Z984 28),Z7049,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u100 Z2069 100),Z3335⟩,⟨⟨Z452,(R Z5277 u109 109),Z452,Z452⟩,⟨(R Z1207 u32 32),Z7814,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u124 Z2271 124),Z3642⟩,⟨⟨(R u28 Z566 28),(R (R Z5634 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,(R u62 Z1520 62),Z2487,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4786 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),Z6897,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1937,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5122 u32 32) u84 84) u96 96) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z7244,Z1076,Z1076⟩,Z2149,Z3413⟩,⟨⟨Z483,(R (R (R Z5347 u32 32) u96 96) u115 115),Z483,Z483⟩,(R u121 (R u93 Z1279 93) 121),Z2310,Z3696⟩,⟨⟨(R Z620 u29 29),(R Z5747 u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u65 Z1698 65),(R u121 Z2551 121),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z6947,Z882,Z882⟩,Z1976,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5166 u84 84) u109 109) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,Z7428,Z1112,Z1112⟩,Z2194,Z3472⟩,⟨⟨Z518,(R (R (R Z5438 u32 32) u96 96) u115 115),Z518,Z518⟩,(R u28 Z1346 28),(R u62 Z2368 62),Z3741⟩,⟨⟨(R Z701 u94 94),(R (R Z5793 u109 109) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1756,(R Z2743 u61 61),(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5015 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,Z6986,Z942,Z942⟩,(R u71 Z2016 71),(R u126 Z3202 126)⟩,⟨⟨Z386,(R (R Z5237 u32 32) u96 96),Z386,Z386⟩,⟨(R u7 Z1149 7),Z7629,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2235,Z3545⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1397 28),(R (R Z2450 u109 109) u127 127),Z3803⟩,⟨⟨(R u71 Z736 71),Z6739,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1851 100),(R u62 Z2781 62),(R (R (R Z4450 u32 32) u96 96) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23679 ok23679)
