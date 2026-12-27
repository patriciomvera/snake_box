import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s13868 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119854821359706) (lf 155653) (lf 155653)) (lf 12282388643) (lf 2007229) (lf 8053850123)) (node (node (lf 1695889) (lf 747685501624123400) (lf 1695889) (lf 1695889)) (lf 869299194305052832) (lf 3440955) (lf 819749698234925100)) (node (lf 1279039888305586188) (lf 14027432081) (lf 85770967367708) (lf 8412634130898297126964)) (node (lf 11879637157) (lf 1099004218327990436) (lf 100062672109575) (lf 125351439925306))) (node (node (node (lf 7158066364012550996100) (lf 1103475376589717516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105015777091751) (lf 3547567) (lf 7527046286976412385308)) (node (node (lf 14026940557) (lf 828750302432985110) (lf 14026940557) (lf 14026940557)) (lf 125907840311491) (lf 3375445) (lf 8412634126500250615852)) (node (lf 10805829787) (lf 52232641372183) (lf 94567060373548) (lf 1035926877456089140)) (node (lf 26941055131685) (lf 876645) (lf 9060679738) (lf 981890278997311552))) (node (node (node (lf 581639) (lf 1103503964831989786) (lf 581639) (lf 581639)) (lf 34638576050203) (lf 3277077) (lf 8486322014807327686684)) (node (node (lf 12147925139) (lf 101166881767472) (lf 12147925139) (lf 12147925139)) (lf 120410416455883) (lf 3490145) (lf 981879284820557868)) (node (lf 12953329809) (lf 121510666272924) (lf 819754091852234763) (lf 918834387595395126)) (node (lf 3154468903) (lf 1704112) (lf 1035940071326973963) (lf 8412697194487219961932))) (node (node (node (lf 1663115) (lf 134705074077790) (lf 1663115) (lf 1663115)) (lf 35738356211743) (lf 3309863) (lf 1026906484061798428)) (node (lf 101165808402580) (lf 5436465223) (lf 3506553) (lf 819754096281436212)) (node (lf 15369281699) (lf 7181459523) (lf 98965375500340) (lf 100063612059702)) (node (lf 1450157) (lf 2007269) (lf 8053751819) (lf 125351037239380)))) (node (node (node (node (lf 548899) (lf 8053932128) (lf 548899) (lf 548899)) (lf 169328347856916) (lf 16040845503) (lf 125353654567012)) (node (node (lf 1302663) (lf 108858631045128) (lf 1302663) (lf 1302663)) (lf 15235326147) (lf 3375425) (lf 94564442914860)) (node (lf 8117414157133615939732) (lf 6107603027) (lf 1035913685262712860) (lf 98964100251700)) (node (lf 12349391012) (lf 57731273252903) (lf 105557411708939) (lf 918839882871832640))) (node (node (node (lf 4630585349) (lf 1103503964429336596) (lf 4630585349) (lf 4630585349)) (lf 9076626847213796245654) (lf 3227913) (lf 8412490002516081475612)) (node (node (lf 1543675923) (lf 891813891356016662) (lf 1543675923) (lf 1543675923)) (lf 125907840311429) (lf 3539285) (lf 94563772039212)) (node (lf 12819095703) (lf 1558297154224275530) (lf 94567060471852) (lf 100062672142390)) (node (lf 3020251173) (lf 827437) (lf 105562176651328) (lf 8486529200181396406336))) (node (node (node (lf 1188959098322862084) (lf 1103475378200330276) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1414162721943142426) (lf 3277079) (lf 864776896133988380)) (node (lf 810733704834072708) (lf 1679437) (lf 3391851) (lf 1026915280154820652)) (node (lf 2886000675) (lf 53332690001951) (lf 864790088797028363) (lf 1035927976699134006)) (node (lf 11745452199) (lf 1666396739890462770) (lf 112159246712908) (lf 112158239883340))) (node (node (node (lf 95118293082253) (lf 134702925938750) (lf 95118293082253) (lf 95118293082253)) (lf 12953575599) (lf 3211569) (lf 7527082324569524437036)) (node (lf 85232590831888008332066826) (lf 14966989007) (lf 3416479) (lf 98963160514612)) (node (lf 15369412773) (lf 15369789603) (lf 100059450884107) (lf 981896874993221690)) (node (lf 1581233) (lf 8121147479) (lf 9060679766) (lf 125352379449428)))) (node (node (node (node (lf 1335429) (lf 126451891126374) (lf 1335429) (lf 1335429)) (lf 9002839869819446395028) (lf 3162371) (lf 126452897759334)) (node (node (lf 5435957261) (lf 765688909446594572) (lf 5435957261) (lf 5435957261)) (lf 15235375299) (lf 3522881) (lf 864785692227010604)) (node (lf 2214846491) (lf 14698569923) (lf 85769960259595) (lf 8412697181293080428596)) (node (lf 58827831877675) (lf 1071983720075411622) (lf 125353386082362) (lf 918839884214009920))) (node (node (node (lf 4630814725) (lf 1103475377260806166) (lf 4630814725) (lf 4630814725)) (lf 12416639157) (lf 3178765) (lf 8412526031313100505116)) (node (node (lf 10403094675) (lf 828753601639006240) (lf 10403094675) (lf 10403094675)) (lf 12027736546106338197510) (lf 3359067) (lf 94565114216492)) (node (lf 53330676293663) (lf 122610379350171) (lf 1035922479140667403) (lf 8412580088802280210486)) (node (lf 846773498580123812) (lf 16040911023) (lf 1026926277485690944) (lf 105561170198592))) (node (node (node (lf 1138699) (lf 1103478677137915946) (lf 1138699) (lf 1138699)) (lf 12685058221) (lf 3375389) (lf 918820093004709916)) (node (lf 12282159251) (lf 114912724082885) (lf 3424627) (lf 94566053920812)) (node (lf 11476983971) (lf 193520556818512) (lf 981883683873701940) (lf 1035927976699150390)) (node (lf 16040452263) (lf 2007219) (lf 119855827861588) (lf 1035940071595622476))) (node (node (node (lf 6346382602072256233604) (lf 134703462809670) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 864796144030826654) (lf 3424565) (lf 810742498980167724)) (node (lf 120407060603027) (lf 14966972615) (lf 9060401163) (lf 864790090273521716)) (node (lf 8412526040113556504708) (lf 57731139264581) (lf 100061195714571) (lf 7114227770)) (node (lf 3959857203) (lf 7986667575) (lf 119855828107354) (lf 125351037239382)))) (node (node (node (node (lf 1204363) (lf 134703328296968) (lf 1204363) (lf 1204363)) (lf 34638307581975) (lf 3260675) (lf 9060679786)) (node (node (lf 3288604689) (lf 6124994653782087483412) (lf 3288604689) (lf 3288604689)) (lf 55531042021381) (lf 3260743) (lf 918828887621337132)) (node (lf 2080595991) (lf 1531270608053633044) (lf 94567328596012) (lf 98964100350004)) (node (lf 783720904639398026) (lf 197920146923622) (lf 7114014727) (lf 105561170018368))) (node (node (node (lf 1105927) (lf 1103490770423824406) (lf 1105927) (lf 1105927)) (lf 12953526453) (lf 3244303) (lf 819740899725983772)) (node (node (lf 46732801187861) (lf 7305766428382346068006) (lf 46732801187861) (lf 46732801187861)) (lf 1712325) (lf 3539291) (lf 94565114232876)) (node (lf 10805829789) (lf 999919527894007962) (lf 94566053412875) (lf 8043699250522946633782)) (node (lf 846773498580074636) (lf 1949904) (lf 105562176946240) (lf 112158239785036))) (node (node (node (lf 614411) (lf 1103503966308384816) (lf 614411) (lf 614411)) (lf 1564735) (lf 3277089) (lf 8412697168098940895260)) (node (lf 1515671) (lf 990906280989769924) (lf 3375481) (lf 819754094670823476)) (node (lf 55528894275619) (lf 6913040483) (lf 1035926877187244043) (lf 100062672453686)) (node (lf 1369129474381430800) (lf 1859795) (lf 126450682986507) (lf 8053768276))) (node (node (node (lf 253969) (lf 101165136265224) (lf 253969) (lf 253969)) (lf 175926223028256) (lf 3408183) (lf 819749695953223724)) (node (lf 18143888236565) (lf 1513254010252525584) (lf 810733703893778460) (lf 918833285667848244)) (node (lf 12282290339) (lf 57731139018789) (lf 1026920777309929479) (lf 1026940568519524410)) (node (lf 3691405331) (lf 206716307161192) (lf 126450683084811) (lf 125352379449430))))) (node (node (node (node (node (lf 286725) (lf 1035953265466703968) (lf 286725) (lf 286725)) (lf 12282388627) (lf 1810621) (lf 1035953265466703883)) (node (node (lf 1302667) (lf 101165807435784) (lf 1302667) (lf 1302667)) (lf 869299194036617376) (lf 3506491) (lf 864785690750566444)) (node (lf 88521223397517) (lf 1712273) (lf 1026906483658555399) (lf 918833287144243252)) (node (lf 101166882275492) (lf 134155788124324) (lf 100062672109579) (lf 125352379449402))) (node (node (node (lf 872488965) (lf 1103478675124649996) (lf 872488965) (lf 872488965)) (lf 105015777091735) (lf 3383707) (lf 774704903452196892)) (node (node (lf 11879587985) (lf 7305631311597431685142) (lf 11879587985) (lf 11879587985)) (lf 15369609413) (lf 3391829) (lf 8486421102795223040044)) (node (lf 12819112095) (lf 12618104422856248672326) (lf 94567328809004) (lf 98964100431924)) (node (lf 26941055131661) (lf 876621) (lf 8053538827) (lf 1026926274868412480))) (node (node (node (lf 1237127) (lf 134702523744288) (lf 1237127) (lf 1237127)) (lf 1414164371814629418) (lf 3162391) (lf 819740901202378780)) (node (node (lf 99516339626131) (lf 891817192172601406) (lf 99516339626131) (lf 99516339626131)) (lf 120410282221763) (lf 3514795) (lf 1026915279752134700)) (node (lf 864779649745649808) (lf 1826911) (lf 98965106671668) (lf 100061330178102)) (node (lf 11879702699) (lf 974931) (lf 112157300195335) (lf 981896876067078220))) (node (node (node (lf 1155085) (lf 16443179112) (lf 1155085) (lf 1155085)) (lf 106115691372719) (lf 3195179) (lf 1026906485001322524)) (node (lf 1269787) (lf 6376005711) (lf 3539321) (lf 864790088797077556)) (node (lf 125905692565667) (lf 7181459491) (lf 98965107179572) (lf 105559559241786)) (node (lf 12953460909) (lf 2007221) (lf 119855827861590) (lf 7114326100)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265735155812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 169328347742228) (lf 16510730462) (lf 125353386246244)) (node (node (lf 1433735) (lf 828743704692031500) (lf 1433735) (lf 1433735)) (lf 13624729795) (lf 3408193) (lf 1026915279751823404)) (node (lf 8117414157133615939724) (lf 6107619411) (lf 1035913683047514123) (lf 1026919677798563892)) (node (lf 12349472934) (lf 56631493189671) (lf 112155286781963) (lf 918839883542921280))) (node (node (node (lf 4630618117) (lf 134700107366420) (lf 4630618117) (lf 4630618117)) (lf 9076653869361651826838) (lf 3260681) (lf 774704904928591900)) (node (node (lf 1812111379) (lf 101165136936982) (lf 1812111379) (lf 1812111379)) (lf 56630687883331) (lf 3359063) (lf 981879282807242796)) (node (lf 14966579351) (lf 1558297154224209946) (lf 1026915279751708679) (lf 100063611666486)) (node (lf 26941055082509) (lf 630829) (lf 105562176667712) (lf 1026926275271098432))) (node (node (node (lf 1188959098322862084) (lf 1103478676735262756) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953559221) (lf 3326231) (lf 8412580074508629049372)) (node (lf 47832446984211) (lf 5436448843) (lf 3285391) (lf 1026915281094344748)) (node (lf 6644097059) (lf 14967070927) (lf 918833289090400308) (lf 100062672355382)) (node (lf 12819226795) (lf 2023669) (lf 112158239719435) (lf 8486529206778466173004))) (node (node (node (lf 112710479126669) (lf 1103503967650562116) (lf 112710479126669) (lf 112710479126669)) (lf 12953575583) (lf 3309873) (lf 810742497369554988)) (node (lf 85232590957989897410068490) (lf 16040730831) (lf 3383707) (lf 98964100038708)) (node (lf 15369281669) (lf 1035953273856082082) (lf 864791193073483830) (lf 1026932871938015290)) (node (lf 1450129) (lf 8121147447) (lf 1026940570868416602) (lf 8053932116)))) (node (node (node (node (lf 1597573) (lf 134700106678280) (lf 1597573) (lf 1597573)) (lf 9002857884217955877012) (lf 3187075) (lf 126450951569419)) (node (node (lf 2214731785) (lf 101164465848332) (lf 2214731785) (lf 2214731785)) (lf 1613893) (lf 3547567) (lf 8412580083304722071596)) (node (lf 2214846487) (lf 14698569875) (lf 810742500255236140) (lf 981883681927544884)) (node (lf 58827831894059) (lf 1108012517094375590) (lf 125351036928011) (lf 105559559405632))) (node (node (node (lf 11074117765) (lf 1103478675795738646) (lf 11074117765) (lf 11074117765)) (lf 12953526455) (lf 3244301) (lf 810733701947621404)) (node (node (lf 1220629) (lf 891813892027105312) (lf 1220629) (lf 1220629)) (lf 1035941177349128326) (lf 3391835) (lf 94566053740588)) (node (lf 53330676293661) (lf 999920078253867210) (lf 94565113888779) (lf 864791191127326774)) (node (lf 792728653582860428) (lf 1958095) (lf 1035933474257109003) (lf 112156629172300))) (node (node (node (lf 106507) (lf 134702523875376) (lf 106507) (lf 106507)) (lf 12685058205) (lf 3391773) (lf 1026906483659014172)) (node (lf 12282224791) (lf 114912724082829) (lf 3506547) (lf 7084369478396991160372)) (node (lf 12013887651) (lf 193520556818464) (lf 98965106982964) (lf 100062672371766)) (node (lf 16040583343) (lf 2023651) (lf 9060483156) (lf 1035940072535146572))) (node (node (node (lf 7526974222789667537028) (lf 134705073422430) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1581121) (lf 3506485) (lf 819749694074175532)) (node (lf 120407194820755) (lf 16040714439) (lf 119855827861515) (lf 8412580087702768582708)) (node (lf 56628540137507) (lf 6778806341) (lf 100064618528822) (lf 6443155514)) (node (lf 3557187619) (lf 2023655) (lf 119854821228555) (lf 7114326102)))) (node (node (node (node (lf 1335435) (lf 134703462531080) (lf 1335435) (lf 1335435)) (lf 11437512784544503578662) (lf 3318163) (lf 8053932043)) (node (node (lf 5436219409) (lf 7305631310497920057364) (lf 5436219409) (lf 5436219409)) (lf 11953940561512599404548) (lf 3293511) (lf 918828887755554860)) (node (lf 4228112411) (lf 186922681532436) (lf 864785695515344940) (lf 8486529193584326639668)) (node (lf 95669055742090) (lf 7181459531) (lf 9060565050) (lf 105559559422016))) (node (node (node (lf 73735) (lf 1103503964563554326) (lf 73735) (lf 73735)) (lf 12953526453) (lf 3260687) (lf 819740899860201500)) (node (node (lf 46732801122309) (lf 909828291207708714) (lf 46732801122309) (lf 46732801122309)) (lf 13960265924) (lf 3318163) (lf 94566053756972)) (node (lf 12953329823) (lf 14832853197) (lf 94567329103916) (lf 8412634131997808754742)) (node (lf 3288719403) (lf 1949872) (lf 105561169854475) (lf 1026932871938097228))) (node (node (node (lf 1155211) (lf 134702926594110) (lf 1155211) (lf 1155211)) (lf 35738356244535) (lf 3227941) (lf 1026906483659112476)) (node (lf 1319061) (lf 936861435992506508) (lf 3408249) (lf 8412535051706494795828)) (node (lf 10773348923200854310916) (lf 7181492323) (lf 98963160465415) (lf 8486529194683838267446)) (node (lf 11879702701) (lf 1859763) (lf 9060565076) (lf 1026940568519524436))) (node (node (node (lf 81605370723245044590002182) (lf 855766396733407240) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 175926222913568) (lf 3522871) (lf 8412535047308448284716)) (node (lf 1279039888305635348) (lf 14027448525) (lf 819740903148535836) (lf 918833285802065972)) (node (lf 12282355879) (lf 6778560549) (lf 1026920777309929483) (lf 119853881704506)) (node (lf 12282405043) (lf 25233924214) (lf 9060565088) (lf 8053932118))))) (node (node (node (node (node (lf 548869) (lf 125351439925344) (lf 548869) (lf 548869)) (lf 1482805) (lf 16376365244) (lf 125351439925255)) (node (node (lf 1433739) (lf 108863999754248) (lf 1433739) (lf 1433739)) (lf 869298094524989600) (lf 3522875) (lf 918828887084318764)) (node (lf 6936696433977169445004) (lf 1728595) (lf 1026906486007955484) (lf 1026919677798547508)) (node (lf 101166882275492) (lf 1892455) (lf 100064887128118) (lf 8053932090))) (node (node (node (lf 1409359877) (lf 1103478675661520916) (lf 1409359877) (lf 1409359877)) (lf 7010591510958326464662) (lf 3178761) (lf 774704903586414620)) (node (node (lf 14027071633) (lf 828753600967917590) (lf 14027071633) (lf 14027071633)) (lf 13758931077) (lf 3424597) (lf 918828889097732140)) (node (lf 14966595743) (lf 12618104422856248672278) (lf 94567060389932) (lf 918834384642457654)) (node (lf 3288703019) (lf 876589) (lf 918839886160166976) (lf 1035933474257371200))) (node (node (node (lf 1368199) (lf 1103490771094913056) (lf 1368199) (lf 1368199)) (lf 1414164371814629402) (lf 3211543) (lf 1026906483658801180)) (node (node (lf 12147990677) (lf 104465953521726) (lf 12147990677) (lf 12147990677)) (lf 927853687049044106) (lf 3539297) (lf 94565114314796)) (node (lf 1335331) (lf 53332690034775) (lf 98959939239947) (lf 100062001266742)) (node (lf 12819243183) (lf 974899) (lf 112157300195339) (lf 1026932871938179148))) (node (node (node (lf 81000833945388945089052676) (lf 1103490773108179006) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106115691372703) (lf 3244331) (lf 85769960898588)) (node (lf 32437539397651) (lf 5302214727) (lf 3187075) (lf 918833285130829876)) (node (lf 12148121765) (lf 15504023779) (lf 98964099989515) (lf 1026926274868150330)) (node (lf 11879686289) (lf 2023543) (lf 9060483158) (lf 1035953265466703956)))) (node (node (node (node (lf 1138821) (lf 1035953266674679908) (lf 1138821) (lf 1138821)) (lf 9002857885867424759972) (lf 16510730430) (lf 125352379449355)) (node (node (lf 1695879) (lf 828744804203675660) (lf 1695879) (lf 1695879)) (lf 14161600707) (lf 3440961) (lf 94565114003500)) (node (lf 8117414155484147122316) (lf 5839151171) (lf 85771235967004) (lf 98963160743988)) (node (lf 12349472932) (lf 1108016365720846534) (lf 9060384826) (lf 8412634137495366893632))) (node (node (node (lf 2483200005) (lf 1103469879702585366) (lf 2483200005) (lf 2483200005)) (lf 9076653868811560468630) (lf 3293449) (lf 774704905868115996)) (node (node (lf 1812127763) (lf 7453250302382673575962) (lf 1812127763) (lf 1812127763)) (lf 56630687948871) (lf 3408215) (lf 94564443127852)) (node (lf 14966841503) (lf 1558295504352788506) (lf 1026915279751708683) (lf 864791189650931766)) (node (lf 3020201997) (lf 1957999) (lf 105562176749632) (lf 1026926276210622528))) (node (node (node (lf 145136138895364) (lf 1103486373450989606) (lf 145136138895364) (lf 145136138895364)) (lf 12953559213) (lf 3195163) (lf 864776897476165660)) (node (lf 10256632915856606773254) (lf 5436448837) (lf 3359091) (lf 1035922479409578028)) (node (lf 11208532131) (lf 14967070879) (lf 98965106884660) (lf 100063611879478)) (node (lf 16040452267) (lf 2007267) (lf 112159515148364) (lf 1026932872340865100))) (node (node (node (lf 112710479093893) (lf 134703328591940) (lf 112710479093893) (lf 112710479093893)) (lf 12819292335) (lf 3375413) (lf 8412526040109193527340)) (node (lf 87421711769747) (lf 13893198023) (lf 100064618266635) (lf 7527136372163099492404)) (node (lf 125906229502117) (lf 1876069) (lf 100061195714567) (lf 112157300195386)) (node (lf 1466419) (lf 7986798679) (lf 1035947770123173978) (lf 1026940568519524438)))) (node (node (node (node (lf 1138823) (lf 134700240912392) (lf 1138823) (lf 1138823)) (lf 9002857885867424645268) (lf 3195139) (lf 126452897874022)) (node (node (lf 3288473609) (lf 909804097522712588) (lf 3288473609) (lf 3288473609)) (lf 55531042021443) (lf 3178821) (lf 8486367059599694495788)) (node (lf 4228128799) (lf 186922681647172) (lf 819749699509993516) (lf 1026919677798645812)) (node (lf 90068884478223274941366282) (lf 1108016365720617126) (lf 126452897726522) (lf 1026926274868314176))) (node (node (node (lf 13221601413) (lf 134702523662358) (lf 13221601413) (lf 13221601413)) (lf 12953526455) (lf 3162383) (lf 7084369465202851627036)) (node (node (lf 46731190509587) (lf 7305766425083811184672) (lf 46731190509587) (lf 46731190509587)) (lf 1630405) (lf 3440987) (lf 94564443144236)) (node (lf 53330676293649) (lf 999920078253867162) (lf 94567328989228) (lf 918834385179476022)) (node (lf 846773498580123788) (lf 1958063) (lf 105562176831552) (lf 1026932871938080844))) (node (node (node (lf 221195) (lf 1103489672657010736) (lf 221195) (lf 221195)) (lf 12684992669) (lf 3440925) (lf 85769021194268)) (node (lf 819742003734659206) (lf 121510062301381) (lf 3539315) (lf 7527091336166825705524)) (node (lf 15235113123) (lf 193520556703776) (lf 1026919680147488820) (lf 100063611895862)) (node (lf 1450033) (lf 2023635) (lf 125353386082388) (lf 112158239965260))) (node (node (node (lf 7527046280383705464964) (lf 720658405899026440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 35738356162593) (lf 3522869) (lf 7527091331768779194412)) (node (lf 981871590588432522) (lf 16040845519) (lf 126452897726475) (lf 8486367063997741006900)) (node (lf 56628540203047) (lf 7047258181) (lf 981884783385329718) (lf 125351037157434)) (node (lf 3959873587) (lf 2023607) (lf 125353386082400) (lf 1035953265466703958)))) (node (node (node (node (lf 1335443) (lf 134705073340424) (lf 1335443) (lf 1335443)) (lf 11437512784544503578646) (lf 3449251) (lf 9329115242)) (node (node (lf 10805715085) (lf 828747003898052630) (lf 10805715085) (lf 10805715085)) (lf 13758931139) (lf 3342663) (lf 8043699245025388494892)) (node (lf 6375596055) (lf 52232641470535) (lf 918828891043889196) (lf 1026919678201331764)) (node (lf 95668988559498) (lf 7181459499) (lf 7114014731) (lf 1026926274868330560))) (node (node (node (lf 188423) (lf 134700241584150) (lf 188423) (lf 188423)) (lf 1515701) (lf 3178773) (lf 819740900531290140)) (node (node (lf 10182836931262867980292) (lf 101166479114282) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1663051) (lf 3408225) (lf 8412697176895033917484)) (node (lf 12953329821) (lf 14832853149) (lf 819754091852234759) (lf 8486421108292781178934)) (node (lf 3288719399) (lf 15973613744) (lf 112159246417996) (lf 112157300277324))) (node (node (node (lf 1269899) (lf 134703329247300) (lf 1269899) (lf 1269899)) (lf 35738356244527) (lf 3162407) (lf 85769021292572)) (node (lf 1515669) (lf 990906280989769868) (lf 3424633) (lf 8486322028001467220020)) (node (lf 11611185315) (lf 6913024067) (lf 98965107064884) (lf 1026920777712959542)) (node (lf 1450159) (lf 1728691) (lf 9329000532) (lf 119853881704532))) (node (node (node (lf 1187975) (lf 891795194289242120) (lf 1187975) (lf 1187975)) (lf 869299194305118384) (lf 3359035) (lf 8486322023603420708908)) (node (lf 1279039888305635340) (lf 1712335) (lf 918820094950866972) (lf 8043699249423435006004)) (node (lf 15503646887) (lf 134155788370116) (lf 1035927978913873974) (lf 125351037239354)) (node (lf 12148170915) (lf 25233924200) (lf 9329000544) (lf 1026940568922259546))))) (node (node (node (node (node (lf 548883) (lf 125352379449440) (lf 548883) (lf 548883)) (lf 169328347856932) (lf 16577716415) (lf 125351439925259)) (node (node (lf 1695883) (lf 891817184522125320) (lf 1695883) (lf 1695883)) (lf 4765294659) (lf 3350935) (lf 94563637608492)) (node (lf 8117288054694580748428) (lf 5839167571) (lf 1026906483658555403) (lf 98963160727604)) (node (lf 11812520100) (lf 57731273482311) (lf 100064618807350) (lf 918839882737614912))) (node (node (node (lf 2483101701) (lf 1103490770289606676) (lf 2483101701) (lf 2483101701)) (lf 9076653869361651925142) (lf 3211529) (lf 8043555121041219354652)) (node (node (lf 14027202705) (lf 855785094336987158) (lf 14027202705) (lf 14027202705)) (lf 15369543813) (lf 3490133) (lf 918828890037256236)) (node (lf 12819095707) (lf 12618104419007622332438) (lf 981879286095626284) (lf 1026920777309962294)) (node (lf 24741897609229) (lf 827469) (lf 918839886428602432) (lf 105560230592576))) (node (node (node (lf 1630343) (lf 1103503965234642976) (lf 1630343) (lf 1630343)) (lf 1414164371814563866) (lf 3227927) (lf 85769020981276)) (node (lf 12147925125) (lf 981897982089117834) (lf 3309929) (lf 8486529189186280128556)) (node (lf 2885984291) (lf 53332690001999) (lf 864790093561856052) (lf 1026920777310175286)) (node (lf 16040468655) (lf 679987) (lf 112159515033676) (lf 112157300359244))) (node (node (node (lf 81000834017446539126980612) (lf 1103503967247908926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12953575607) (lf 3178801) (lf 6715425585324827770924)) (node (lf 50031738724379) (lf 6375989319) (lf 3219847) (lf 1026919677798334516)) (node (lf 15369347237) (lf 15369789635) (lf 100064618299446) (lf 105560230330426)) (node (lf 12953460881) (lf 8121147495) (lf 125353386082390) (lf 125351439925332)))) (node (node (node (node (lf 1204357) (lf 125352379498596) (lf 1204357) (lf 1204357)) (lf 9002857885867424759956) (lf 16510599358) (lf 125353654681700)) (node (node (lf 7600842271574581133446) (lf 7453178237092054122508) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 15235342531) (lf 3506497) (lf 7527136367765052981292)) (node (lf 8117414157133615890572) (lf 5839151123) (lf 85770967646236) (lf 98964100268084)) (node (lf 1400875) (lf 1108016365720846502) (lf 9060401210) (lf 8486421113790339317824))) (node (node (node (lf 4630683653) (lf 1103473178237517846) (lf 4630683653) (lf 4630683653)) (lf 12416639157) (lf 3326217) (lf 6715425576528734748700)) (node (node (lf 5570224147) (lf 101165405372442) (lf 5570224147) (lf 5570224147)) (lf 12027664488512300269574) (lf 3424599) (lf 1026915279752036396)) (node (lf 1318945) (lf 122610379350219) (lf 1026915282369413164) (lf 864791189785149494)) (node (lf 97318390243469) (lf 1958119) (lf 1026926277217255488) (lf 1035933474525855808))) (node (node (node (lf 145136608681990) (lf 1103503965637296166) (lf 145136608681990) (lf 145136608681990)) (lf 12953559197) (lf 3277083) (lf 8412634117704157593628)) (node (lf 10256777031044682629126) (lf 44535388872717) (lf 3391859) (lf 1035922480349102124)) (node (lf 11476967587) (lf 122610177917086) (lf 98965106901044) (lf 100062001283126)) (node (lf 12819226791) (lf 2007251) (lf 9060401236) (lf 1026932873280389196))) (node (node (node (lf 112711552966797) (lf 1103503967784779846) (lf 112711552966797) (lf 112711552966797)) (lf 12819292319) (lf 3391797) (lf 810742498040643628)) (node (lf 120407194837147) (lf 14966972619) (lf 9060171787) (lf 864790090139303988)) (node (lf 125905692565637) (lf 7047258211) (lf 100064618512438) (lf 125351037141050)) (node (lf 3691421747) (lf 7986798647) (lf 1035947767908483083) (lf 119854821228630)))) (node (node (node (node (lf 1597575) (lf 16443179016) (lf 1597575) (lf 1597575)) (lf 1499191) (lf 3227907) (lf 126451891093515)) (node (node (lf 5435957257) (lf 5903633724897170210836) (lf 5435957257) (lf 5435957257)) (lf 55531042086981) (lf 3162439) (lf 864785693569187884)) (node (lf 6375612447) (lf 186922681647124) (lf 94561892663303) (lf 98963160825908)) (node (lf 96218878664867) (lf 66527500755045) (lf 126450682773515) (lf 105560230494272))) (node (node (node (lf 13221666949) (lf 1103486372377247766) (lf 13221666949) (lf 13221666949)) (lf 1515703) (lf 3211535) (lf 7527091322972686172188)) (node (node (lf 46732801122323) (lf 891813892429758502) (lf 46732801122323) (lf 46732801122323)) (lf 1712327) (lf 3490139) (lf 1026915279752052780)) (node (lf 10625756950164884652048) (lf 990912328639266970) (lf 94567060668460) (lf 918834385313693750)) (node (lf 846771849111306380) (lf 16040911023) (lf 105562445267008) (lf 112157300260940))) (node (node (node (lf 352267) (lf 1103490772168654896) (lf 352267) (lf 352267)) (lf 864795044384964764) (lf 3490077) (lf 1026906483659030556)) (node (lf 1319063) (lf 114912724033677) (lf 3252619) (lf 819754093999734836)) (node (lf 1351717) (lf 1859683) (lf 1026919677798285323) (lf 1026920777310273590)) (node (lf 1369121227842879504) (lf 2023603) (lf 126452897726548) (lf 7114244180))) (node (node (node (lf 7527046286980976582794) (lf 747680004065902600) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 175926223028272) (lf 3359031) (lf 819749695819005996)) (node (lf 1286173) (lf 1712209) (lf 9060679691) (lf 864790091615698996)) (node (lf 10847144907794593103878) (lf 7047258149) (lf 100064618610742) (lf 7114244154)) (node (lf 3691405347) (lf 206716307161192) (lf 126452897726560) (lf 125351439925334)))) (node (node (node (node (lf 1597587) (lf 1103472078054785036) (lf 1597587) (lf 1597587)) (lf 11437512780695877238806) (lf 3514795) (lf 774704901707366428)) (node (node (lf 11879456909) (lf 6125039690877872898070) (lf 11879456909) (lf 11879456909)) (lf 15369543875) (lf 3178833) (lf 918828888426643500)) (node (lf 6375858207) (lf 47834326425623) (lf 918828891312324652) (lf 1026919679140855860)) (node (lf 1417261) (lf 13355938164155175485482) (lf 9329000506) (lf 105560230510656))) (node (node (node (lf 319495) (lf 1103490770692259866) (lf 319495) (lf 319495)) (lf 1581241) (lf 3195157) (lf 8412535038512355262492)) (node (node (lf 10537312403) (lf 909820590197129258) (lf 10537312403) (lf 10537312403)) (lf 58829979623499) (lf 3440993) (lf 981879283881033772)) (node (lf 106113677893777) (lf 14832738461) (lf 819754097288069172) (lf 918834386655871030)) (node (lf 4228259887) (lf 15973613744) (lf 1026932874555457612) (lf 112158239801420))) (node (node (node (lf 1400971) (lf 134703463465030) (lf 1400971) (lf 1400971)) (lf 35738356211759) (lf 3211559) (lf 8486529180390187106332)) (node (lf 1515681) (lf 990906280989720716) (lf 3449251) (lf 819754095341912116)) (node (lf 12148056227) (lf 6913024035) (lf 98963160465419) (lf 1026920778652483638)) (node (lf 12953460909) (lf 1108019663920054450) (lf 9060679764) (lf 119854821228628))) (node (node (node (lf 1302673) (lf 82470351585288) (lf 1302673) (lf 1302673)) (lf 869299194305118368) (lf 3391803) (lf 819749697295401004)) (node (lf 1279038238836817932) (lf 1712333) (lf 85770967351324) (lf 918833286473154612)) (node (lf 8486322024707295297670) (lf 134155788370084) (lf 1035927976698888203) (lf 7114326074)) (node (lf 12148170899) (lf 2007261) (lf 9060679776) (lf 1026940569861783642))))))
set_option maxRecDepth 524288 in
private def p13868 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x77c14245c182ca08322d9c06f0371165e05080748aff07bc2acc475040d14c625183148a1705b410944f583d20eea09fc481027e247226fc36906ce008225bc317062a02cc149810f05be12c609782f706a9123e1f084048663076c48a40fd81fa17e2197c3b5011d08ee1f483fb0217072413c40ff817203fa07ec5970216120c25b823b0a16014c22b805501fa04bc27385b30806243c29881e3047e0a1211dc05500b20cf411d410b8b2e042c285833f0b820e8c309423b8bde0cb42ec410b821616cc2738457091e1144258813304760cae12c82788477165c26f805500b2103c1a1832b0c2617bc1d1857e8217165c20184df09ea015402c805300ae185c207840d06860bd411d845109620cac2f7833b06620cbc1a685c1115a223c1d581cd021614c413fc1e3050108ee201805500a603fc07e812f04fe08ec2ac80b90bb1165e30185971246142c02a805707c21014487853104a2237c2ac85b303e2139c124846108a1248e49186038c060e84309492387c2101412a8531121f0e94309461780aa015c12c82470b2d15fe19d85c089d707c412444e9829e066213ec1df04f9139e02a805309cb04cc07e44df8c2e0fd41f2857f0b2e015402b81f50492120426e83fa865b0c24196410b80b60274047406b867e01ac127808f00b6042a26bc33b066d0b3e01a8072856304940528922851f00a404a804880cf0ac421a80488057024401582cf00cd0a36147828d07bd12d625784b5065113561d9840a88670c241944137868a04da032c1fb0419008e01182cf009210cc032422b84aa06da053c1c5025a029a0adc147032a08ac0ad4129850e0aba083c1290086041a269c4d304e11106220800a89a7074c20544d1850e0ac2265c2ff0781116e05082d700e9075e0dd81a1028e075c0ca422b88b61192112c22507ae08aa002c0410009131e089890e83b306fc0ec44c38226249220dc1c10835013601d804c80cf014c033419580ae0652074c05501d103ae02a80ea8563010415842af80820aba067c03d019d033601e80cc80cb014c03244af89be134224ec4df095d114e2748452882f135c20b445b89ae116a249c4e50939104627284108923124c24844858926121223ac49308e9130626184c0896f130c25b44a78986129a22bc4c308ad10662758418897712ec26344598996116220ac4e708290f2626a83c8899b134c1e44419899a0f22005c4190015105e20b800a882b105400544118822002a493c1cb033901d602d807486ff0f841bf421187c60842109c3e304250b1603082c482ff01140bf419d80be06720ccc05f0331035602180d480e7016c039407180b601c203bc05b00ed0e0e1f0838287030f841c0420f87c6083a10ac3e3042908361f1820c91930114464410783a611a2082c10708060412159c0470565249605480cc91a7017c4694919813624620bbc03f02ed10ee17483be80f710ec03d40a7814e248e174808e8883132c2204435892e109217cc07b05f210d248bc1dd011d000600080498076012248ac1e5011d133e03d8917019d0b1e03082c6893b10d403d427589d2133c1e440278076009a027c03b009d009e013804883b309d40ec4437801601ec21b8414890f017c48a447f890e12720a8c05f02a110e60e4827a886710a421941af89d211fa04fc05b013e06bc21c41c989ba12320a8c15103920672490c3091219107e20f84a691cf239c1a944b389d212ca48fc44708c9137626f84dc894713a4251491d83e2082223ec1cd0775108e13b842308f9241e4838206923707c4103490983d209f224dc4750926138c1fd446985d6023a231c1f108c510a626b842888c7081c47a824488c313ac23e445f920e0fe20ebc46308d2075a22ec90907f110e601980708837015c01f81491236065422f84e708c5104e01f891a800b117423084130836109424d8004809710e403d4005800a012a48dc14902ed246603d84350826119c0eb446989ce11a2223c4d7088d245e22384d7087111ae20d846a800b0014158444389ca110a487c03d004e024c024807b121e1092227c4cb089d1136273844c922b053c0ce449789ca125a21bc4e7086d244e22184e5084910fe273843e922307a4142419b80be066a264c4e90991066e0e5819a921f139421a40f580ba03d223dc3af08191086210847a91eb23d423e406b849e0cfc035490d862e129c1fd841f883e1382485c1e9078123be477847c92130824483c4db08df13a4237490589b60fea47fc3e311fd127e181808e883b137420e848d04ed0be6209849f05f1240e18383169203094c20248ff83f6083a47ec3c70411122609983528847108c24448fb891e107c260835291f309e410e848908ef13ac23b48f7826609e2238c47104f2107424648f589d611b2479c1ef041123c619d840489a313441e444a589be1292258c4eb096123be27584d8895713ac255445588aa04fe26f847080d704fc035810a91db093c20248eb87ee23a61a888e789ba137c25f437d87c20df2472c3070629238e03082ed05160b1a470c1d708ba139423348df849a1012224c4cb08912376043808d0041236e03e8089028523661f181690705235e19f82550809235619f840491a707340cd48d187d20fea467c3eb07f523361fd83c5040d232e0fa825b048523260a881c902fd231e1a2830b0651) (q (ReplayFast.packedGroup 6 0xfda482c3eb12091afe1d483a10d7d27661d789aa93af07ac18183bc899b0fc40f784cc895f07bc1f884ae93ab0d141a9428d851a0aca4e6c29f06f90bbe17782c4892b0ecc17e83b88537104424a829a93930d0c20749a3874a19d2474c8e907f51ac64d183ab07461ac24d1c7b7074a1a624cec9a3133914c629889cd07460e9434e469f8d3e27224e9c16b0705274615083808e930fac1f3874892870a8c1be406d867e01b44a146c18d8220024e7c1ef07d6086a4e0c9c10fd526961d187608387070c0cc47d5934a1f524e6c6bf07561f0a34fc3a507461a7a4e5c75d074e1cfa4e4c7c707561b124e3c3a90d2d072609981c8938b239c1fd49c386d205841bf473b87461cea354c30b0d51107620e83f893830e9435949ad83aa26b2325c9930c951fbe18387ee937f1ff41d387c289bb04bc26e490583de09d448246c1874a1b024dac3a1136926f60f783ef083126ee4dd89bd07521f9a4dec3a513771abc1d086b093731c8c1d28670936f0d5c0ab837e8c2f0c1c30b88f2820304041d089b6820304043304907920e233a4dbc3a90c5526d61d286928c530e84080c3a50c51018e031810093670e9436549b1874a1b0a4d7c9a90cde0ea438e49ad825e09ea48bc1eb122d26ae17f83b893530e841d2866c8c430e8c31049a783de081a4d2c3a3074a1a9a4d1c3a5074619a24d0c1d505ee0f02352c99f13420ea41d386a493431b241d587cc8fab1b441d587d4933f0e8c1d083a50d41267633783ab0e05266e0198072931307bc4c4478787461e1a4ccc3a307421ed24cbc1d5036126561cb83c4932702e44acc3c312b125de0f089769323263c40283a70f8d263e1d183a10f8925f64be8660930326043d5498d87460e843e7498b87460e843c6498982ae081a4c3c3a30f6926161fa840e91fb1c041d1871c863323f418c4983874e1eda4c0c3a70f2125fe1d387d492fb0e9c328497b852e23924bcc3a10746193a4bbc16703611fb618483070fd9241e0f7890692eb08fc0c2494f849a253a1cac39507f525ce099897184b617e24b7c06f04aa25b625b83fc92d325a43f5496b8546222a21cc43907f525a61d087e892cf0e843ff496583c206e24b1c3eb07f1258614882c6896f0cfc26d84e10946130425b495f861207c4466c35b07ce23320aac155029e0dfa4aec2a30a25256e149837c92b30fec49ac4db08de128c49a46178c2e0c5a4abc90707f924f60ef893c872b0e5426d49558952124413b495381360be20e4c27b03920fe24a6c30712991e8e1d087a2921b0c1c48648f589d623d448d495183e20d6c20c494f83be06e24a6c0b9121b0fa4486448d891a240a46ac8d5119d252e154816f0701252617f82a30575251e090808e928b078c1df494385520b7a4a0c167070524fe0b3837e927b059c0dc493b87421e5a49cc7e107421f8a49bc71507421c5a49ac8fd062d24ce38f83a10e4524ae1d086f281230fa449540238122008a0ecc09903b1222e19f888a898700f4261439b84a20e6a487c3ab121d083e062820e8b27164c498c05500ae13aa20fc41f11a124be1338584925b081c1e3831492270f74114400592260122001c003000924ae1838326925305340bf492586120c52298c3090a6123e620e83fc89e3111c06744cf823a0c84067400185ce00e408e832109e202540de8493099e109400044138382104a24dc49b1239235626d846f11e523361fb88c18832136245dc41f07ed22b61b2837e8c270f8c30948938a1e04cc2dc439588de082a1c8c39507a60e42445c06f05bd019e1f9888a801317bc02440038012000c033488f825e0382013c027084a05d4249410f84aa043a445c047008a0ebc1ca461384a623522fec33d08091776022804303f608a20bbc25f0435001600281768237046408d88f88b0b0fd420644a582160ff2246c4a5091914ee071824486e311b423a841909c60dc41fb4527875e0fcc20543c587ce0fda1e1c3c3078a223a107c231041d148e1fa8267081d144e1b2837c88f7095403781b4853f0a7c153802085bb0b7400a439b80b6017c0b681b685bb016c02f81df02ca06ca16ac8bd1126068c4604015802a233428c4015802a0216042853a835b0fcc23d4085874a187200ac39b074a00542fe4019899a129c18a4015873600643098015025e018402d852309820d5417b83ab115a01ae19f82dc802b021c0428083002a017403580c9875622b200cc01907360e942ee4019873608fc00c83a50752182200cc523094e03dc02d8019001a0b5410280b901920c5c1e183fb111606b426d42d587c20eac28988ad03d2092c46c840505aa0f02291c4e1119e16121cdc23f0736145226bc16906fd0e6e29181f507d6018402f83fb09b6243c28f84d704ea14d41cd839d1175135e030805d060a0c2426b85269247243c28f491589360822487c3a30a69237e0b381b2919b0e942cf48ad874a171a239c473094e240a447c3170412185e23a84a88c0709343014613874a1432301c05b00be180a289c513074a1582301c1df036910861f5821d07f610842714585874a161206ac019010603522ecc24d0bb106b623781ad0415054e0a9815507bd048e091808e8147028c092808e89bb09e4245848d08de137446645f98216233a2f7c415084d133e01e84ce841f07ec129820e821f0cfc037810e8bb3) (ReplayFast.packedGroup 6 0x7bc0ba8173071610dc1e48019006215fa104c46f0946269c472829302ae0dec1c0860a80130c1c0f78353097a12fc262846f0946127424889a704122394192830f04f609e40188219110209d404a8008820b005c013808d0a520f9402385df060e0c8c256849d094612fc4aa408d802e17a2013c0170bd2005c29483f50ac6154c2dc83f30c2a0d142f8834706920d0c1f2808d004e0c8418e82ab0b0e07bc27b8529008a010c01c80df01ba177c082821f1132227c43b8479016e02ec09a827500130d7c00441058b0e13dc021803902e605d40828875112e02dc05d85ef009904162c384f7011602240218039026a124c2d08271084a096c027887a804f005c2c385630aa616e427b83e50a52011c02185df04ba0c1c082832710fa037c25688a308de04d401389a684bb161c0458089008e01142d0827104b622e2082c0170b0e08640ba8553002e158c1ea85df09ee14a40458089008e037c06e8105067a16841388335116a221c07184c708c5041602388930a1e02e444d408d8b0e022c0448047008a010c04688a9116e086413889f6811b01140218321114a0e2445540178aa6005c2a383e507a616ac1fa856b120e055c1fd84db0946241c2d488e505260dec1c085ae802f17ec29483e507a614ec1fd84db08de128c1fa8017068a15cc4d381570b9e2494149837b0702179a00bc0170bf614a429d83f307ea0f941fd84e30922136c251846f07a6011c02180390bc615d42f684f306920d1c4d381570ba22394149808d026a097412f8493084a013c0828381072e17aa046c0450bfe09ea00bc529002e0cf419d83e507f6138c24884e10982136c251808d026609ec0a3c9a106a902361e984ff09fa14044728293052e0df4282401787ca14a429d83fb09b606bc2fd834307aa0cd40718017022e04d404681470b1e096c2e941478a5217ec29d855307aa0d0c19a80e3002e045c09a8147011909760ab804511d9051e294834707ca0fec26d846f134e07bc10b81af09de138c24884d908ee022c044804704e2051c4e78277084206f426389f4828f0f9429481ef122a010c1a383fb09b611bc4d3802d02ae04d408b84a307a6011c01c825f04b6124c21283f30092280c2ca88e5052604141c083970b21023629483e507f6136c0d784ef08de00e417c834707ea02342b3856f140207c42e9891b04ba13ac18380b70176012c0a3827506ba105a17cc3f50ae5005e2fd80170a7502361f9857c802f0f9429483fb09c6124413d84e109820d5404d803904f206fc08f82e307aa0d0c26d81af09de0ccc046801705f20b24162453b8bf60d0c29483d507ea14fc46784db09c606bc248854f068a154429d825b0a8514ee4ff833d0a860cd40fa853a93ff23dc27c49f7808e010c4538321118517ee1fa85fa861f02a418783248bf714a41f283fb09c213042fd84db094627fc4fb854c93ff14a41f285fb07f6138426084db0946011c4ff89550add27fe29483e50bf60fec27084c109b6128c023895507ca27fc1fd84db08de269c0ab84e3092201144768a0384b61632500c3fb09b6128c481891503de15ba4ffc5fb0a52154c1f285a907f6138426084db094627de023895591ca0d4414982f7057517ee1fa855307ca0fec271849109b611bc022854f0b5615cc4d381570bf623b613b85ff83aa061a2fdc25b0b1d17de0d785d28beb02e447944ef926213ba2f2c33d11d9174e0f882448b5b0d7c20c4577920612a423a891d0b41154e11f89fe8a53179429480670bed14a62ff85ad0aee2554294855303de174c46685fa8a53011411e818902d205942fa83a90a5125562ff8045072e17d44aa855302d208f40c449558b5a15dc2ff83970bea174c1f481ef07f6136c26c84a313ee0d5c20c45d3860e174a2d6c237140227fc0228043044a09640c581d503c214a42d683a90be916b62d6895513ed2806022804307b60f4c11449ff808a07a40c549fd83e2106210dc1f504b6086a4fdc1e3077527e603981b893ef17941be829311ca174a4fac321110d24f6126893c842b094c10a49e78496279a078c33d01e1009e01f80268237044408d49f3822611c24f8c0290091170612885c0876f0fcc1db840c93df276c0d649ed86fa270c14f496584a21012234c0a508d1115622a891c8217042c1fc432f87660cba0e3c2c10665028e0e380a289af0d9426b47df84aa01bc0b389648d2f017403083368a630344114444d84b609da154c2a913a50ec63ef8696871f1134213436989b614c4358416386d2058c1bf412182a204841c7415582aa0672090c3b1033903d609080f491bb0da41bf4889836e06e40ed819c8d2f1a5c43fc3a30d1d1fbe0d082768fbf0eac1d2879081e303c44f544718152033a22dc471040d0b0e16182d886170cf418980f106160bbc19b430b867a27b419a82c501e2237209cc30b0fde1f7a077c0ef066904260fe81ff004100d601a845a820b21fc190888881db03bc09c8108817f03b405f8139020901ae037806a842b031410a49ed867a0cca4f5c313066927a603481b48307055c0c149e7847224422acc55909511aa618486a893cb0ea4338430b86120c2c3ec437187d60dc24f1c2ff1215278611f891093bf0e943d549dd8d960e9440749db875e149c1dd80a707710de61d483a10da10dc60f7841900320dc426c820706f2))) (q (ReplayFast.packedGroup 6 0x11542d783a70752169416b851a88ab011c4a485a5074616d2223c293057510f61f483eb0ae5050611f8140887707c4237891b136e09d20a8c15103610c4602e8946846307ec118822683830f7c1898311004105260a481c103290136173804c82df015c0dd804a809b04a4014804c82c705bc0b1829e86f30de44ee410584aa10ea071c0e3020910ee21d81b383c20eec12a81670366250221dc6630742199221bc0b105b110d631b83a70c7d032e09980ca88470e8c380442192761e52065c3fd094a138412c84c1019504160828278882300c4252432b8656103a203c35707010b3e0b381e107060eec0d9c16307820b3c0d943dd84b6042a0b7c16f06f903ee1d0807281cf039c05c80fa82df137c0b783828433096c10c43298e2a18c409986f281f7115407d430b8f461e9a17cc2931281056e0dd815a82471b9c3b7864513261e0a090c3db07ae0f740a981208223259c40040a5814a048a012c1110049013e04a804e85c3007417042d985b206b2144c23d05f1021e11982888107020c043413b846a04ea167c0a1059d0b86007830a85b3019c4ed42c386760b0a076c33d01d9073646881f1118105ce0e684e8828f0f5448940f185460b62039c0f10e461c5c03986f70e1a0fa446884e10982051c21c40f181e21c741d383a90e060b5c33740f18e1a01cc37b8717026618cc391855d0ac205cc1a183450e2603c41c742bd86a20ca417b82bd026d078e18384b680e715842ae81e30e3a04f40f4838f13c60aac0078073127a26720f1c72303c6149c390899509b60d6429186df0e1a0fa417082850dd1078e2ae8561075219bc0f18421025e024c134826b0812101c208830c88430d0c38b8723004e1c32208c945074e0c0438142e1860e1c1a0bbc3af125d05ce383870d060e0fa438b855b0abe1bdc1fd89c509b613642708133026a04c425184770956130448188e5064a0c8c1878351005e0a1c05e82e1087a125c221841109260c9c261817303ee05da20fc2591309048e175812284fb093413e40fb817203ea0f3c3a1138d06ce12281b28147028c1e041cf839e05fa0a0c14103cd0a160fa827483cf079c142420187b6080c10089cc882f0a8c1c142df85be0cec16382da8793134c207439589be05b41c04215847a0852096c12d03590ab61d383a10f8507760ee82ac871f27b44e184df053e274a1c6c1e30781042612881090425090646288bd048222ba1c5c2510a150196128816500c9030e12881ff0186142a1a7c33b066f0f8c4b2433382ce22b2169c2e3023e124a091c1d3024501de1698076864f0b8426842f385e60aca08ac115037e124a18ec0d3044d0c36047832f08761352177c1eb03190abe0f082ee836f004403981b281df0cf40774137867e0b6208cc0d9102d003600681b681d30464224844f08b2033c09b80e88457037440b4007800e0aba058c30d045602c215ac365075e0fcc15a838c861b0c7418683a1075214d2186c31d061a0bfc1d383a10b8d0c7619381e1063a132c2df43278a5e0e9430440b180c202c218ec3a707461822115c1e1063905c646788ef1195018617f80608037016c02f822a801b003400d81708163032448780b082e307840b8406180c2016c15182da856b0ad4289431d80b6017c46f430d83c20f0217cc16504290bbe128816503610056301801485db0fac22f89a685af0784265404d886a0132167c2d7059d025e04b89f082170fac08542ad876a0eea0bdc1dd02f6062a051c0a307710aae18183c0810f0ffc1e7808705231a5c1a7428b84b6232c13b818f132d01a603481b885130934133827c81470bd4051427f87d20d1447540338066165a032c22f00c909160e6819c843f232c12d842280070e24001421983ea091201fc2ed05160aca01ec03d007e087a0efc24d03be06c2104c447082e0c342384175849a08fc48440b184fe1a9c05886690a3a147c104868f03d208fc0c5818d02ae0864350839702ea1a8a10cc1e9047e06340c5851309ea0a240e8892884131a9c13f80b10cd2086433a890702ae08241c186a084131a9c28e851f072e082210cc0b10cd21a6c353827f11a2136c23783e90a3a147c11b82910d420e5c351817d0312055c10c4291846e0df44e989c307060f6c1e983670042055c0688395044e02cc12c84dd01c10a2611b81e909ea0f040c5813b03a20bf424f427f8d4e1a64149869b04bb107c472413d827a093c4f0421992361a12104c9ef0d4505d60be89070ce902c635380b10cea05d435183970d4205a446c837f05260f6c1048698806f08f401b4209919e136c251831b016608f410841758a3a147c4f740b18d4e07ec117817501621a8a0bac4d70d4902c628e851f07ce0e5c3508169041a08441bf83831386100c059829f01621a640ba89210d3900de0b489c311b20dfc1088289006e0304010417587b20cd419b829105dd04ee09d82650505024e126827e804b009405580f9012603a41c78048820b17dc24540cb93920d4a046c473123900c612c89c8804f239c46840058126130c0128004802f055c0c440098aa60f4c2948017004e158c04683f50b0e04142ef8009025e0d4c10484bc80130f9429485b907e618541fa85870bbe0c1c15582ad09ee0f4c0228039001204c409a820908f212b40ba8325019600c20bac3f50b0e0f9410d85a08063) (q (ReplayFast.packedGroup 6 0x73438a400b81a6085c0ce81db07ce083c03587f70fce18143038781001601ca035c1db033a01ac0e5835b07ce0fec4cc83a309b21eec3b5812f860e27f2035c0d3033a0fd405889ab09960b5c1d9812f04de103c1a683a50d6e1abc03586bc83b706740bc880b03b60b5c1d286c683b70e8c3e54163875a1612069c19d01a6196c3f088050fe2253438a80651361034e0ce80d30cc2038631482d712f1034e0b183e7033a03840ed83f5016212540f2807300ca1a9406984ca83cb0fd40e583a509960b5c33680d3825e09bc069823083b704cc4c984390fce0754265898683970e8c4cf80650e0103860ce80e10f560e8c4da82d70f19058e0ce817902c6019436383a510150706097807d06020f020cec39702f205ec16b8191874e0e843e8417b87520e843664031891200c447b400b83e2256418388d1017602dc26d84d904ea12ac005413b8162022c1e040e1816203840c8890a81c313d40f4813b046a05ec05883c101c20a0a0c8c26504c6060a0c4c26f04da060e17e830300f905f61d0865482f305f405883af0a4e06b4137826d07220bc44eb807c819b079c0bc4091840614c2005c30707ce0e1c1af835d01220c8c005811d089203320bcc9df0d25057e0bc815f0311058e3f2871b1326197a023c309008d053e05c845c81470224051414782ae010a0a1c9a711e6055c0598043821e26b4021400180020702098c00102c5029600080a481470004051412f8002245a086c001040104260008108820700041ca4037800200da07ac0010619038e00084de81c3000423440a780020cba04bc001071d023e000829e81170004198408980020ac203ec001011d0086000802080f30fa418381f500f20dbc1ba801880f30fa418383f709b6128c142837311c901ae18488d1068a136c27084a30966130449282930579019e46b83cb03c2010c23d814f0093067412281cb0819011e14283731249011600083f50b0a029c205401d800201bc02181db03ca0cfc087810d06220bec03582c11112007407a40018aa60002011c3070509005e18380188013096c3f788ca8003000411b8001047a008c00b8009008a055c03385d50bbe15342eb839705d9011602381670a4225241d585bc804701140f08022808b002402280170a4211542c6821f0322176a021c2550b6500260048043008b0754011c045030d002600b807907d6008c000815701c20fec26d846f0946037c4d380dd0092002403940798086075426585c907461862021c00101be000411e8023002e115406e804307d60fec26d84e308de128c2488049001211342cd4049808a043c0f0818702ae059c4d385550a9e25ec2a540098a520fec26d84a30012022402383c9068623a417b82bb052623941d28524808718641d28537008a07840c381670c320e84305403980f20122011c04300fa005c1f58043004600e404b40438046005c1f7808b0072010a070c23d000100e622a8039119e14a426d84e109c604cc4e284530982124413c827b09ce0d54130825f01570b8c4a940438116000411e80428117143c023802309fa2524282899509b6128c17f8501088e2392011c0230115025e033850881170e8c033861080fb019c30a40238a52005c00083ef047a008c28780438ac602e422c402388aa233c26d84a30012008c09984f90a02241c472897b02ae0a4c1c185048047271401885f8802f13b422a80390a5215cc2c3856f11a20fa4183801709b6136427084a309561304472802f004611cc191832509120d441878131050e0334222844b087e105423f80bd03e616b419340238a52022c0448343068a15d401184fb067a09c420783cb12020022011c001132608f429f40178ae6240c25384e111a2161a000c02308aa01f429485cf07d2234427084c1002e13fc09980010911005e2e783e90086005c07080b3018a153424d858c802f173c46884e3092204bc00b854d041e15bc055858c802f173c46884e309220114102827b0012075400b856f0306241a03ec5df0047115401180e30ac601f40458089008e010c2948097041e0314070812f04e217a445388c304f20c8447d40978a521154011807d0086236c44980e104f217a4059848c80fb01140218259044a161c12d85a0804714a422a80e30086008c097813301c201f4059890c8047010c0228023044a09640718455012e083c2ee83e50002271204bc23b0a9d008e22a8023012e10f42b983fb09c612442c780ab84b609e2000c455008e011402188db114222cc4588883000210e204bc02308aa038c097813300fb010c2a78501018a0382011c04311a20c1c26d84a3062e02cc447830711a2136c251831711ca00bc05984e10982038c044807d008611cc1aa8463012e109c21f80e1028603dc01180bd015202ac44681031139038e22a8043040a117c05985290012038409784790686038c00b843d07f6138c248832a802f01140218225045209640f6801681c7115422f8529008602cc070812f08f20d0c044807d028601142f483450be20cf422d8225028e096419a80e30b41116e22a845f008602cc29480e1025e11e41a18205001201142c381ef081e096400bc01708b511e6022804306a612f4262846f092209e413d825903aa089423985870306269a239c43d1389118e023804310f20c84442445f92b211662bb85e888ab) (ReplayFast.packedGroup 6 0xe8c358869b0d0a0c1c075c171073a0a1205bc6a5003a02dc1d08169131e25cc4bc40bd83f207dc22040b78512008a047c0eb09c901fe25183eb060e240c13a81f90179008e03f8023026e02da03fc023016e01fc167899c80ff008c05b83eb001e0fe426d82ed02ae0e941d18383059e0a4c0e5869a804702dc011806d87c225744a182a305fe0f6c1e9806d0fbe0732011c0b700fe0fac00783f909b60e8c37c86fb004607d4372407f816e003c176808f08060cf41d283a302ae0dfc1ab890500fe050a047c0b7001e0bb40ab88dd06fe0d5c482808f074a0e8c09181438d521a72091c25500fd023e00f837f07060f6434b808e816f00740a180b707420ca44b88122816f050c1f5801d001e0fe4271849107420e8c0b08993016d05863f0865311ee096c09141438742003c0a187150e161c1418383a3135225bc380414387420fac00e800f07f2138c24884db035e11bc0f782ed02ae0e940a189bb0d861adc183868b119a05aa0a1c3a304aa050c145876a8187240c14980b301860e02087c0c106360a4c08140c387b60e2a00ec10f018600740098137030d004e1cd8012821f003c1d085b10f3a1e54183810f05b21ea2087c3eb07f2136c1ad82850ec9030e00e800f0186043c09bc94307a60f6c17f895d05460f8416782a90399043e1f583f709b604dc23783eb03de1e1c01185f50c91030e00e892b0742192c3ca402389460c1c47281db04e9007600e800f07d60fdc26d80230f261e6c18383a30f1625743d2835b050a1d8a011c01d001e0fac1fb84e10982136c25180c312ba06e40b0810f074a062434880230d05058620b8157120e184c377410f92d612c408740c3803a003c1f583f709b6128c0dc87870746061c3c485a7060e058406182d902f105861f581ef02c207aa061c39b02da030c1c583db03fa023c1c041eb919a1e3a0bcc3070dea05e4466401d8616003c1f583f709b6262c0f5801d04a60e843ca879d060e26d4037896c803b003c1f583f709b611bc1d086f3134e26d40ab801c83d7128c0dcc0b3018a235437789030de106de1d0873a82f307bc0bc41b393061f9a0c9c33f091d061e1d2887e82f307d4371416987461daa0b2c28b0eed057e0b48416827704ec364415d8746268a0a8c3ab0cfd0456117815e803b095400e401f803e0b82069c36701a502be057820881d302b4074409981320452081c39b020504ee0048780826f0e8c37640d1826e0944068413789ae0ebc4d586a481130b740f489e7047a092c48483af0a4e09a404483bc812f05a40ff823d0422030404b406387f610e426d81d508a6018c0dc4131860e0dc205dc1f5049102de1f583fb09b6128c28385030ca6195c098830711ca02ec05b890506c60d8414d41318ca6240c32b407185d20bac20540378e8e1b6c4c9863e801f003c16b800f00e20a2401b4071801e00dc12a800b00e201fe0f08333032501c6007800b006e09540f0843700fe055c098807300e2108a098c00b00e204c423a84e307f60fac1f3875a8263246c4d38726813f1de41a2877480470d6c011407f830e23240d84037801e00dc040830300fe04ea01bc00f03c20b5c1dd809f049a00da04fc00b001e02c416c8165001e078416783c105ee0b5c0ee80b105b2002c04f8157030e23240db817e813f08541fd84e10982002c03880bf06aa0ca4483809e817f263c402409f886a264c3a3407582a2061a038c397032100de01b8245007f00440ae89f8806f09340bc81de802704c4128816d03fe0304109400f8026125421b80b1006e025c0ee800f007e079c03e8075017d00fe17f833f054603c401f82ba806f004c24a8071041a02c404b81dd003e00dc1628257091e0d040f68313069a03cc19c407185fe105c15189430996027c1b382de80270834352800b086e06cc00982ff099604dc24a861303aa0acc15d829307f6138c24884db0946002c0668185137626bc13b88e5120e096c1bb877480271a9424a84cb03d607544d582ff040610dc00581b3002601c4107829307f6138c2488101019a06144dd843904ee0974099825b0ee5083e17f82db041e0b7a10fc7e71326198210ac00b07d60f9c3a4864113261b720d9c3e70365004e00982f3054a0aea0ffc3db03fa07fc047837c826f0bfc14e8137041f0b0c47182ba806f07fc01b420d801610dc102c23f0315080e4f186a4831707a40c6818b125207441dd41cb894623943584185830a19ec1d0867e830b0e941d4875c82cb0abc0b281e1119208f40c241b387d20fac3a8419382ce25dc464818683131ebc1d28694830305a410a416b919e138c24884d908ee0fac12d817112e2086c13b8193082604d4470416187f6136c251846f06ca0df4456829302ae24b2090c3a500e503461f18165047a0abc090820c812302241414045836625da005c237001601140b5816107ea02c408681cb01a20244113818103120f02022c00b008a0ecc0f2823707ea02c41bf82ef07b601f4100c26f0639011605883b9008a0eea0f9c12b045907b603e81e783d60aaa0f2c26d076a16120edc35712b5073615d803f051a04dc16d808100e1072e058808f01c60df20cec3a300e505e64cd81b48043008407180d385420df2052c9fb071a029413e406b86020bec03e400b82f2002c069819d100620143f083e706b61fc410783070efa)))) (q (q (ReplayFast.packedGroup 6 0x1a64c6880e807b00f436740638192248a023c013049608e402388ff01b62442023c2390112062a01ec3a5102100de2ec8603014900b61d0875e803b0e844064013802600743ac8733005a190c01e82c9026616042c1800f07fa129427084e3098212441aa8353006e09ea01ec01d00261cfc0a8802d059e007400989ca805b00740098753002600743a583e90026007400783f709b6128c4728293005a0bfc445867f075201b43ae402d802600741f4800f07ee136c25188e505261cfc1d3875d06fa0e0c1ab803d005a01ca01ec013003a1cfc1d3875d02da0542016c00f07d20fdc18384d913fa1ca2015c1d108190076009800f003a00ac016803d074a145404b403d84a201a40b680b3018a0304063810305260ff426d84a306361cb43a286390266018c4568748805b00ac00e82c90026003c1fe84e109c60e8426084910e6215e42bd87570c2618fc099848906aa09ec01b8278805700ac00e8013001e0ff426d84d9094600f401687450db21d3c4a687df0c7900f61d28013005619dc3338679060e23941f482930a2619cc4a8867c805b0ff4271849109c21304164802d0fbe00f429e85410dae18bc099848906aa129413d82e3069206fc4a9403d8fbe00f43a189930c7500f63ef802d07fa138c24884e10982136c25182c9007a0be4472403d87d215b42b88639026623dc24481c906aa00de0df811f015500b6369872d0e5e264c183896f0c6900ae00e8013001e0ff426d84e308de12441d081850e621d5c36d80370e8e25bc4ac83c70166051c103401d801e004c00e802b07fa0e8c0ae84db0e6a128c061873680570e8c0ae87350daa264c31b8255091e0ad419e87250e7a257c39c401d836e004e009801d008e00b401583eb001e01bc1fc84db09c606bc24880790efe00f4362407980f204cc4b8859f012d01e6286809680df00ac00e802d0b6e025a023c02d030200aa016c01d00e60fac00783f909b611bc4d38157094600ac1b6802d008e03b43b8404787d60fe426d846f134e138c24881af001202da016c9a702ae1e5c04f879e80570fac015800f07f2138c2488013003a00b40238661100a04cc13c825b0f01011e00783a902021b14346813307b900f612d88cb034a09da016c013005a184c352402d803a004c0158073001e0bb41f583f909c6124426d81af02760fac00783f909b606bc26c847703de1174176802d007a0ea40ac85330d1a096c10c88cb0436107410e811b0376065420d846506b202bc4fe402b819a004e00e83eb001e004c03f8251005605b403480b30182031c0818293008e0fe426d84e3035e128c248828b06361dc2023c00f0f2e22ec045402b80de067c00e804700f20fac00783f909c6124426c847709b6128c0d7802b0fc61dfc0fa825b0432232c10d821d04f2046c072814901f2119448184f080570fac00783f909c6124427084c109b6128c229813309ce09ec085826104be096c3b8859906aa271404d82d305c610c403d844f0eee04cc1aa825d1206275401580b5011d01e61f5800f07f2136423b84db035e198432a864703ea096c10c88cb043601e410e811b015a052448f80ce808f007403f801307d6003c3d587670f2e0fdc26d8047069e1e82023c4a3008d02de1f583f909c6124426d81af05da07bc22e802d04b6232c0ad827680ff0074037807303de0fac007807f07f2138c248845d016e02e43f188f704b61dc205bc3eb001e01fc1fc84e30922136c0d7807305da1974323825b119625c413b813503ad01fe03981ef07d6003c326814f0f2d004e05b8013003a01bc03f897d017a1f1c09989710ed902f600e806f00fe25f41d38805074e04cc4b88780816f007403782cf07d6003c1fc84db08de01cc4be85f5036501fe03782cf016d01be033807f01d601bc00e83eb001e0fe426d84e30922128c0d78255017a01cc1768157051603b63bb809f860e027c47240bd87d6003c1fc84e30922136c25181af02da030c0b2407f81d60fac00783f909b6128c07b801d01da17143e687bd0b860c1c4728299052a0dcc098807f017a09d2076c3eb001e0fe426d84a301d6007408483a70fee240c05988e509c2130412a82cd04fe0d444df8343067a03b420283cb079104263f9897b100903ae1f5800f07f2136c259801d01d61f8c3db87d704aa003c247833d0fba231c165827e81d700740d940b7803a2602037c01d0f3e095400e83eb001e1e9c1fb80b70f2201bc0f18796816f0fac00e800f07ee136c2518797074e239417c87aa813f2414149840680d305b4109806907b62742045c0b3018e043a034c16d0736084c08483db1295003602f805b001a06d2011c33d091d006e00d808b00d201f200ec023003a003c05b8123013e004c1f583f909c2130426d8453074a050c0b080eb026612242738971094a10e41aa82e30a2e098412f891881d70e9435a80eb0d1105861d2861f0c4a03ae18380ea82871a1c31189730d59030e0b680c2813f0b2404f83eb001e0fe427084c107420e9431486b70d8614b429581330912129421c8355068e0d2412f8952813f0fac00783f909c2130426d83a10286027c3ba865712e61fc204fc30701d619143be8489066e0cec04f40eb87d603aa0a1c76f127225cc32941238046184c05bc023003a02dc00981228187030c472412387d6003c1fc84db074a) (q (ReplayFast.packedGroup 6 0x1b425a407780c601d61e9893f0fa901c6031809f0f9101b61ac835b101d018e03182d706f1018e1e98942806b011c384870f07ea1b841f9801d07ca0f4c01a871f06fa01cc149835b0156005a01ac04713ca011c1e9893f1265005601a8205035a09ac1338085075e00540f480c080b30fb4097405780ae0a4402c406187ea09bc0f9840e80bf10843cc805b80da00c400940098062004c00e80090d020e943b0400980b60024149837d06ae0e0c0ab80470062004c4dc83ef03de269c236805f074a26f418386ba80bf1fec183841880b700c400989c080130fbc018801300b607bc02e83a50f621fec3c283070012239202ec6bb00ea1b42004c43b094212a4245846108ea00244d3405b808e00c400989b880b3015c03e80a707760714206403183ca125411b81e7006201840314031821a00c202bc3b300e20ee202ac1670d660eac3dc405382ce270200fc01f0131014600f8414808b03e40744043825a149a000c00102221b0401bc04503ba055201ac233006d000601a80470002067437e400180860ab4028815700021f041d187fc80a307c40078956806b011c028803501f61c4201ac053006a0ea416b86ab1326189a01ac0350fb5014e03386bf0d7a0e943fe4051826e0cfc4a182ff01e212544b040438ef60e8c3b4403593261962019c033034e06ac42840339092068c4254023870a003c1cc401f8046007c139801300a2015402b804700b6136c27181af0992124401980fd0086096402e8035075a0e8c13b82470b1607540354043806603f402d84db099206bc0238023003e09cc009805d02c600d602c8057012100ce02882d8803f008c02f8033001e007c05d89630af5007e011805f0086007c0bb80b28067008c00780431216008c036803509ea014c02b8077006605cc4484077808613d448582eb1386008c036807700b2015c06982c7014a22fa01ac02300b2014c007800107060b4401a88948167265407e40778176010c05983e10bca008c02c805300ae01b448589c3018a02944488077117d031600780228167008c021801f00be02ca05dc0230016017c0218177078a03f2059c8cf0af5017e021805f09b606bc02380b3035e0e8402e40b38b26155a02fc04709b606bc02f84c900b2015c4978177075a017407e809186b60e7a02fc1af08de015402b804700be24c405d854080bf011c011805900ae15142b489a702ae0e0c48581dd001e00040aa82d1117d017603989310b39010e02d804309b5016e011800f07f9010e0d780470a9224c42c440238086144401185bb0c02139c228846100ba168a021c5a3004616ec023856500b614e402a80571262017c47a81af0166055c24580430b960e8c30d40238b46016402a80230be6178419684b9090a0176498805c80bf04fc498405d808e159202dc3a50c35008e02a8053008e15942d189310906115c011851101fe1782011c0230c1a0e8430d4023849e008a01bc03703d2099c04880b100b6017c02e824105aa146205bc125016d028600583fc80ef028403b40278676009a00dc255003501b60b3806d000101d61ad8074815f031438c80c70dfe0e9c0578714818f031406387df126d031e07d81370e290316090866a8137026c01c40c3846e218a060c183077902fe0ee81c0814b02940cc40bd8fbe02ba035c1e5077e01ac2c2403980721ab43f18939074601b43d94039874a1f8a017c02f0252126423f8449085e00e4238409983b2026423340b785ea01f205ac82b080902be0b3800080db1f7c167403d80261ec43b0825b0f0900760368811003a00f2036c03d00ce01b200ec2cf003902b611088c8815707d4375407b80f619c2025c24f0325000e17380028083010402c82e5009502960e1847c800702540de8002800f110c24b832105ce001c267409f87462022010c9c305520082048c1e503d2099c29180910781023e33280b90fd501ee35980b90c5901d618383ed003101ae137806a806301ec03e40278696071a00fc13d0026278c023800f01f60e9c00f815707420bb439f401f803e000403a808f0f1a193c3e281330062002c3dd8027094a0d0c20f408f8002007c03a803100160e8c3d586610fee02fc1fa81330822009a03ac047074e01d407d83a113261eda03ac3a10ca100fe05c820b06f60c62018c013003f00040f486a503be09340ba8141007e249a000c031000209540f0807480030e0c04783f5054e0a4c018800f06fe23741ec83db013e0f8400f833d0d2e000204fc36907f9025e0ea88f88063023c00783fd09c6124427084c107ea027c04b80a5074a00c204bc08f001e0ff4271849109c213041fa809f075600c616783b1012e00c434f40a589c6124427084c10f8e1e440188650813f023c0f482330319026e05c83c3126a0fda04bc6210c55023e00988ad03d207744e1817f12e90006071800081171f3c3ff82bf101d02260a98048810b09a41db407f900e198c09987ac808f08f402385c1055e0f5c0fe8048808f011c1bc8047010a025a03dc3f5040101e61a680f313d501b640883a30fa500ae0bf81cf00550196469819b0819011e0368065008d01be1a680ee80db01b40af806d00c6025a036c0d1008e002c08a86a505fe07ec1f183f5092a0a3415d8293053a0dac1ef830513760c5425384e107ee0f141f4817b0fe901a6034898d12fd) (ReplayFast.packedGroup 5 0x10ac216846b0976008c0018839104e21140ec886503a6060c0938045107d000e027842d08d610a4212809500760b9c0018007105e20b408b81d902de20dc056883080430ffc200887110da20f401080b4804f003c42a885710662094010c2e7064200ba00fc22301aa041a00dc019002a006c430802110860c0c007885300760adc1dd886310be02c41738107003e216a010c0d70037218441a801500360c8415b885e8037005400c82b70572217c026885c8033207408c8815023a005415b82b91036206419082e70252126422484710456204a00ac00f0781004e00780331046207c0d08820801f07a400a8013001e030a00ac1e107c20de2006c08d0ff5002e02380190142136c23784a3001a0054005801b007e01ca00dc3a10019002e005800d06da0e841d3810105ae194200ac00d001605f400a805f0072003c00b80ca801b003c005804700420034329801b0e09003601080470016009c070800b0042005c4c9800c804f087c039401b802a005c04d89930196017a006c015008e003c057863101961bca005c019001602f4013400b804e028427084c109b612cc0238067001a09bc021898506860d344c88351003623f4016876b03e2002a016c2cb07461f9c21987fc8017002c3da87cb0f9a1fb4466401b814213641d383a103221edc03987bd0eda0d6402c400d804e011c12a800d03ca005c016801b0102078407a402d804e011c12a800d03ca005c24381e104aa27a407a4027802a028426d802708de005c01886a5019a26ec032802d006a0e84346891b06f6097435c4035801614bc34586c9006a06b41d78259012e01aa01ac0a109b21b1c1ad80590d6d00b605084db08de002c1d483a50f02246c0d482371179009e0238031135d008600a805a802f005c1fa8019802a004a00bc3d3002e014c4b4401780c6015400b83d506761a5c01383f3003a01b40108079017d005e01a801900c60f5402a833b0d2e009c00b87fb060e13342538317011e01bc05f4017806a0064031805507ca0f4c1e583a1074a07bc478802d060e005c2668293094e0df418b837901720412016c7f9127e1aea00cc03507e600741fa83e507a61d343aa8761060e0d6c39581f100320a4c1be802c80ab01541fa8741074e01d43af405580e20f4c3dc83a70fd201541bf407180e200d40f783d300d20df41bf829302ae156447240718f7e0e8c3fd4063806a0fcc00e83f507ca0f4c09c806300e21f643aa81ef00ee00641ad87fa80ef1efc149829706fa1fe2038c06307ea01c44d2874080e3018c038836d00d1014e029837e80e30004038803503de018c09c83f3003a0f941a280770116))) (q (ReplayFast.packedGroup 4 0x23c0064003801604f430e8003006e0b640044003801600041d486d100ce01a2000c0690002001433180470e3e1fa405c87f9011a1e0a000c0010006011c38f8783000e198c03f80e70fd1001e40780671365000e1bc80870ebe011c38f87830c1e203c3fc82d9003a0d6c3f4801700b2000c23689888007077c0c7894f03e201240018197060a12bc240824304b2024c206840f013a02da002c00504aa0de2001c003011100162fe80038796001c001800f07c20f44200801506060bfc0418011001610341da80a7014601841408005131a00f2002c011079600141e680070726002c00e8865109a0e2443440118006003c20483ba800f005417f8003001e0f841e5840107c6001c005808305b200ac464801d002205340d8859700261a0435986a70d9619c40f7829700b9001e00a83ff00060c0c00783bb08120f2c1e883cf00ae04ac11b8226800b0adc00a40038036006401d8015001e0c0c15b82b90776000c42c886b10de21cc04a8029050e0a3c0588425084e10b4214844308d612ec01180071076037406f8829108e02a4002811303b227cc028821710ce0fc418f814503ee074c0bf8183109e049c0de814b1082010425a8024800f003c42c801f10ce076406b88468007003c1dd82b9056e036406e80df004e0254010804f0162) (q (ReplayFast.packedGroup 2 0x1400380110096003a004c013001600240024013806e0002007c013008e005c30b800e8017276416c800b002900061d0800080170e8c00140018016000200bc00b00f5005600585cc8027002c359401180161a02007c00b0d7500360058670800f002c3ea400580160de2001c00b0f0a011c03980030fd6) (ReplayFast.packedGroup 0 0xc0008005006e00c2002c003008e004c00283a5001900160098009074a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13868 : (runProg 6 (evenMask 217) (s13868,get4 s13868 0) p13868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h84 h93 h100 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s13868 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5833 u117 117) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1276 121),(R u126 Z3206 126),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u71 Z322 71),(R Z6780 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1656 u128 128),Z3593,(R Z5220 u124 124)⟩,⟨(R (R Z678 u30 30) u46 46),(R u120 Z2072 120),(R Z4086 u107 107),Z5367⟩,⟨(R u84 Z997 84),(R Z2611 u118 118),(R Z4353 u117 117),(R (R Z5573 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6054,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1372,Z3339,Z4926⟩,⟨⟨(R u71 Z364 71),(R Z7192 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1744,Z3707,Z5262⟩,⟨(R u71 Z733 71),Z2207,(R Z4214 u106 106),(R Z5408 u117 117)⟩,⟨Z1077,(R u62 (R u54 Z2777 54) 62),(R (R Z4414 u93 93) u124 124),(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6282,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1461,Z3417,Z4961⟩,⟨⟨(R u76 Z469 76),(R (R Z7695 u28 28) u116 116),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1899,Z3762,(R Z5290 u124 124)⟩,⟨(R u76 Z801 76),(R (R Z2396 u106 106) u112 112),Z4255,(R Z5462 u124 124)⟩,⟨(R u7 Z1141 7),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z4535,Z5726⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6558 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1559,Z3505,(R Z5043 u117 117)⟩,⟨(R u76 (R Z593 u68 68) 76),(R u7 Z1984 7),Z3863,(R Z5325 u124 124)⟩,⟨(R u84 Z894 84),(R u57 Z2524 57),(R Z4300 u117 117),(R (R Z5504 u117 117) u124 124)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u126 (R u121 Z2996 121) 126),(R (R Z4583 u106 106) u124 124),(R (R Z5768 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5848 u112 112) u117 117) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u127 Z3257 127),(R Z4680 u117 117)⟩,⟨⟨(R u71 Z327 71),(R (R Z6867 u68 68) u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1695 65),Z3614,(R (R Z5228 u93 93) u112 112)⟩,⟨Z701,(R u57 Z2089 57),Z4102,(R (R Z5380 u106 106) u124 124)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z2623,(R Z4371 u93 93),(R Z5599 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6158,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1391,Z3353,Z4931⟩,⟨⟨(R u1 Z389 1),(R Z7250 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1757,Z3715,(R (R Z5268 u106 106) u107 107)⟩,⟨(R u71 Z748 71),(R (R Z2316 u46 46) u61 61),(R Z4226 u112 112),(R (R Z5427 u93 93) u117 117)⟩,⟨(R u54 Z1083 54),(R u62 (R u54 Z2790 54) 62),(R Z4430 u106 106),Z5638⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6354,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R Z1472 u30 30) u61 61),Z3427,(R Z4982 u107 107)⟩,⟨(R Z491 u106 106),Z1924,Z3803,(R Z5299 u117 117)⟩,⟨(R u1 Z823 1),Z2408,Z4263,(R Z5468 u106 106)⟩,⟨(R u71 Z1167 71),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4546 u124 124),(R (R Z5736 u112 112) u124 124)⟩⟩,⟨⟨⟨Z287,(R Z6594 u116 116),Z287,Z287⟩,(R u127 Z1588 127),Z3546,Z5197⟩,⟨Z621,(R u71 Z2012 71),Z3875,(R (R Z5336 u93 93) u117 117)⟩,⟨(R u84 Z905 84),(R u121 Z2542 121),(R Z4315 u93 93),(R Z5534 u93 93)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u57 Z3021 57),(R (R Z4614 u107 107) u124 124),(R (R Z5777 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5864 u117 117) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1338,Z3317,(R Z4694 u117 117)⟩,⟨⟨(R u7 Z338 7),(R Z6980 u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1704 65),Z3619,(R Z5238 u107 107)⟩,⟨(R u7 Z707 7),(R u121 Z2126 121),(R Z4115 u124 124),Z5391⟩,⟨Z1032,(R Z2662 u116 116),(R Z4398 u93 93),(R Z5604 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6186,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u76 Z1423 76),Z3372,Z4946⟩,⟨⟨(R u65 Z418 65),(R Z7413 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1788 u36 36),Z3733,(R (R Z5273 u106 106) u117 117)⟩,⟨Z768,Z2325,Z4235,Z5437⟩,⟨(R Z1124 u118 118),(R u120 Z2858 120),Z4448,(R (R Z5648 u117 117) u124 124)⟩⟩,⟨⟨⟨Z194,Z6450,Z194,Z194⟩,(R u126 Z1544 126),Z3451,(R Z5008 u117 117)⟩,⟨(R u76 Z522 76),Z1951,Z3837,(R (R Z5308 u117 117) u124 124)⟩,⟨(R u65 Z849 65),(R (R (R Z2475 u44 44) u46 46) u64 64),Z4282,(R Z5476 u107 107)⟩,⟨(R u71 Z1174 71),(R u121 Z2953 121),(R Z4558 u106 106),(R Z5743 u117 117)⟩⟩,⟨⟨⟨Z294,(R Z6646 u116 116),Z294,Z294⟩,(R Z1600 u93 93),Z3566,(R Z5206 u124 124)⟩,⟨Z632,(R u71 Z2021 71),(R Z3939 u107 107),(R Z5343 u107 107)⟩,⟨Z915,Z2563,(R Z4331 u106 106),(R (R (R Z5547 u93 93) u106 106) u117 117)⟩,⟨(R u57 Z1242 57),(R u57 Z3034 57),(R Z4642 u124 124),(R (R Z5796 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5998 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1358,Z3323,(R (R Z4714 u117 117) u124 124)⟩,⟨⟨(R u7 Z342 7),Z7040,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1732,Z3647,(R Z5258 u106 106)⟩,⟨(R u7 Z716 7),(R (R Z2161 u46 46) u58 58),(R Z4200 u93 93),(R (R Z5401 u112 112) u124 124)⟩,⟨(R Z1072 u117 117),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R Z4405 u93 93) u117 117),(R (R Z5615 u106 106) u124 124)⟩⟩,⟨⟨⟨Z88,Z6206,Z88,Z88⟩,(R u84 Z1431 84),Z3385,(R Z4956 u106 106)⟩,⟨⟨Z459,Z7598,Z459,Z459⟩,(R u108 (R u100 Z1855 100) 108),Z3741,(R (R Z5281 u107 107) u117 117)⟩,⟨(R u76 Z785 76),(R Z2347 u125 125),(R Z4247 u124 124),Z5456⟩,⟨(R Z1128 u118 118),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z4462 u124 124),(R (R Z5715 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6522,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1553,Z3472,Z5030⟩,⟨(R u108 (R u76 Z582 76) 108),(R Z1971 u118 118),Z3858,(R Z5320 u112 112)⟩,⟨Z873,(R u57 Z2509 57),Z4295,(R (R Z5490 u112 112) u117 117)⟩,⟨(R (R Z1207 u20 20) u56 56),(R u121 Z2961 121),(R Z4571 u106 106),(R (R (R Z5759 u106 106) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6754 u28 28) u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3574,(R Z5213 u107 107)⟩,⟨Z653,(R (R Z2053 u36 36) u56 56),Z4058,(R Z5363 u106 106)⟩,⟨(R u84 Z945 84),Z2576,Z4345,(R Z5560 u93 93)⟩,⟨(R u57 Z1251 57),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4655 u112 112),(R (R Z5805 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5838 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1277 121),(R u126 Z3209 126),Z4675⟩,⟨⟨(R u71 Z324 71),(R (R Z6783 u28 28) u68 68),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1657 u128 128),Z3595,(R Z5222 u93 93)⟩,⟨Z680,(R u120 (R u100 Z2075 100) 120),Z4097,(R Z5369 u117 117)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z2612 u116 116) u118 118),(R Z4355 u117 117),(R (R Z5575 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6058,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1373,Z3341,(R Z4927 u106 106)⟩,⟨⟨(R u71 Z368 71),Z7195,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u100 Z1750 100),Z3708,Z5263⟩,⟨(R u71 Z739 71),(R Z2210 u44 44),(R Z4216 u106 106),(R (R Z5413 u117 117) u124 124)⟩,⟨Z1079,(R u62 (R u54 Z2780 54) 62),(R (R Z4415 u93 93) u124 124),(R Z5632 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6310 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1469 u30 30) u61 61),Z3422,(R Z4962 u117 117)⟩,⟨⟨Z472,(R Z7734 u28 28),Z472,Z472⟩,Z1902,Z3763,(R Z5292 u112 112)⟩,⟨(R Z808 u112 112),Z2401,(R Z4258 u93 93),(R (R Z5464 u106 106) u107 107)⟩,⟨(R u71 Z1158 71),(R u57 Z2940 57),(R Z4537 u117 117),(R Z5728 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z6562 u28 28) u116 116),Z247,Z247⟩,Z1584,Z3519,(R Z5045 u124 124)⟩,⟨Z599,(R u7 Z1986 7),Z3864,(R Z5327 u93 93)⟩,⟨Z897,(R u57 Z2525 57),(R Z4306 u124 124),(R (R Z5514 u93 93) u112 112)⟩,⟨(R u120 Z1223 120),(R u126 (R u121 Z2998 121) 126),(R Z4590 u107 107),(R (R (R Z5770 u106 106) u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5853 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4686 u124 124)⟩,⟨⟨(R u71 Z328 71),(R Z6891 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1698 65),Z3615,(R Z5229 u93 93)⟩,⟨Z702,(R u57 Z2095 57),Z4103,(R Z5384 u107 107)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z2629,(R Z4379 u93 93),(R Z5601 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6162 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1392,Z3355,(R Z4933 u117 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z7255 u28 28) u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1779,Z3716,(R Z5269 u106 106)⟩,⟨(R u71 Z749 71),(R (R Z2319 u46 46) u61 61),Z4229,(R (R Z5429 u93 93) u124 124)⟩,⟨Z1088,(R u62 (R u54 Z2792 54) 62),(R Z4434 u107 107),(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6358,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u126 Z1539 126),Z3430,Z4985⟩,⟨Z509,(R u54 Z1927 54),Z3823,(R Z5301 u124 124)⟩,⟨(R u1 Z827 1),(R u127 Z2441 127),Z4270,(R (R Z5469 u106 106) u117 117)⟩,⟨(R u71 Z1169 71),(R u121 Z2949 121),(R Z4547 u124 124),Z5738⟩⟩,⟨⟨⟨Z288,Z6618,Z288,Z288⟩,(R u127 Z1589 127),Z3550,(R Z5201 u112 112)⟩,⟨Z625,(R u71 Z2013 71),Z3881,(R (R Z5338 u93 93) u124 124)⟩,⟨(R u84 Z906 84),(R Z2556 u117 117),Z4318,(R Z5536 u93 93)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u57 Z3022 57),Z4626,(R (R (R Z5784 u106 106) u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5958 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1339,Z3318,(R Z4695 u117 117)⟩,⟨⟨(R u7 Z339 7),(R (R Z6999 u28 28) u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1712,Z3620,Z5241⟩,⟨(R u7 Z710 7),(R u121 Z2128 121),Z4192,(R Z5393 u117 117)⟩,⟨Z1038,(R Z2663 u116 116),(R Z4399 u93 93),(R (R Z5610 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6190,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1425 84),Z3375,(R Z4948 u117 117)⟩,⟨⟨Z440,(R Z7446 u28 28),Z440,Z440⟩,(R Z1817 u107 107),Z3735,(R (R Z5275 u106 106) u124 124)⟩,⟨Z774,(R Z2342 u125 125),(R Z4239 u117 117),(R Z5439 u117 117)⟩,⟨(R Z1125 u118 118),(R u127 (R u120 Z2859 120) 127),Z4451,(R (R Z5710 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6494 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1545 126),Z3452,(R Z5015 u106 106)⟩,⟨(R u76 Z525 76),Z1954,Z3840,Z5314⟩,⟨(R u65 Z854 65),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4286 u112 112),(R (R Z5477 u107 107) u117 117)⟩,⟨(R u71 Z1175 71),(R u121 Z2955 121),(R (R Z4562 u106 106) u112 112),(R Z5745 u124 124)⟩⟩,⟨⟨⟨Z295,(R Z6702 u116 116),Z295,Z295⟩,Z1606,Z3569,(R Z5208 u93 93)⟩,⟨Z638,(R u71 Z2022 71),Z3943,Z5346⟩,⟨Z932,(R u54 Z2566 54),(R Z4334 u107 107),(R (R (R Z5552 u93 93) u107 107) u112 112)⟩,⟨(R u57 Z1244 57),(R u127 (R u121 Z3055 121) 127),(R Z4643 u124 124),(R (R (R Z5798 u107 107) u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6002 u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1363 u28 28),Z3326,(R (R Z4715 u117 117) u124 124)⟩,⟨⟨(R u7 Z344 7),Z7075,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1735 u36 36),Z3649,(R Z5259 u107 107)⟩,⟨(R u7 Z719 7),(R (R (R Z2162 u44 44) u46 46) u58 58),Z4202,Z5403⟩,⟨(R (R Z1073 u93 93) u117 117),(R u54 Z2725 54),(R (R Z4406 u93 93) u117 117),(R (R Z5618 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6222,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u76 Z1432 76),Z3386,(R Z4957 u107 107)⟩,⟨⟨Z460,(R Z7646 u28 28),Z460,Z460⟩,(R (R u100 (R Z1867 u68 68) 100) u116 116),Z3756,(R (R Z5283 u107 107) u124 124)⟩,⟨(R u76 Z790 76),(R u126 Z2382 126),(R Z4248 u124 124),Z5458⟩,⟨(R u7 Z1132 7),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z4463 u124 124),(R Z5719 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6534 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1554,Z3491,(R Z5036 u112 112)⟩,⟨(R u108 (R u76 Z585 76) 108),(R Z1973 u118 118),Z3859,Z5321⟩,⟨(R Z887 u20 20),(R u57 Z2518 57),(R Z4297 u117 117),Z5494⟩,⟨(R u120 Z1212 120),(R u121 Z2962 121),(R (R Z4574 u106 106) u117 117),(R Z5762 u106 106)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6755 u68 68),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3579,Z5216⟩,⟨(R (R Z675 u30 30) u46 46),(R u120 Z2059 120),Z4062,(R Z5364 u107 107)⟩,⟨(R u84 Z948 84),(R u54 Z2579 54),Z4347,(R (R Z5562 u93 93) u117 117)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4658 u112 112) u117 117),(R (R (R Z5812 u107 107) u117 117) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5839 u112 112) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1288,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z4677 u117 117)⟩,⟨⟨(R u71 Z325 71),(R (R Z6841 u28 28) u68 68),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1658 u128 128),Z3596,(R Z5224 u93 93)⟩,⟨Z699,Z2083,Z4098,(R Z5376 u106 106)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2613,(R Z4356 u117 117),(R (R (R Z5582 u93 93) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6126,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1388,Z3351,(R Z4928 u107 107)⟩,⟨⟨(R u71 Z369 71),(R Z7217 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u100 Z1751 100),Z3710,(R Z5264 u117 117)⟩,⟨(R u71 Z740 71),(R Z2212 u44 44),(R Z4218 u107 107),(R Z5420 u93 93)⟩,⟨(R u54 Z1080 54),(R u62 (R u54 Z2781 54) 62),Z4426,(R Z5633 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1470 u30 30) u61 61),Z3424,(R Z4973 u93 93)⟩,⟨⟨(R u76 Z478 76),(R (R Z7739 u28 28) u116 116),(R u76 Z478 76),(R u76 Z478 76)⟩,(R Z1920 u117 117),Z3764,(R (R Z5294 u112 112) u117 117)⟩,⟨Z811,Z2402,(R Z4259 u93 93),(R (R Z5466 u106 106) u112 112)⟩,⟨(R u71 Z1163 71),(R u57 Z2941 57),(R Z4539 u117 117),(R Z5732 u112 112)⟩⟩,⟨⟨⟨Z269,Z6574,Z269,Z269⟩,Z1585,Z3521,(R (R Z5052 u117 117) u124 124)⟩,⟨Z605,(R u7 Z1990 7),Z3866,(R Z5329 u93 93)⟩,⟨(R u84 Z901 84),(R u121 Z2535 121),(R Z4307 u124 124),(R Z5515 u93 93)⟩,⟨(R u120 Z1224 120),Z3018,(R (R Z4594 u107 107) u112 112),(R Z5774 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5855 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1336,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4687 u124 124)⟩,⟨⟨(R u71 Z329 71),(R Z6907 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1700 65),Z3616,(R (R Z5231 u93 93) u117 117)⟩,⟨Z703,(R u57 Z2097 57),(R Z4108 u117 117),(R (R Z5386 u107 107) u117 117)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z2660 u116 116),(R (R Z4382 u93 93) u106 106),Z5602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6174,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1393,Z3357,(R Z4935 u124 124)⟩,⟨⟨(R u1 Z398 1),Z7337,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1782,Z3718,(R (R Z5270 u106 106) u112 112)⟩,⟨(R u71 Z751 71),(R (R Z2320 u46 46) u61 61),Z4231,(R Z5433 u106 106)⟩,⟨(R u54 Z1095 54),Z2825,(R Z4442 u112 112),(R Z5641 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z6414,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u126 Z1541 126),Z3443,(R Z4987 u117 117)⟩,⟨(R Z514 u12 12),(R u54 Z1936 54),Z3833,(R Z5303 u117 117)⟩,⟨(R u65 Z840 65),(R u127 Z2443 127),(R Z4274 u106 106),(R (R Z5471 u106 106) u124 124)⟩,⟨(R u71 Z1171 71),(R u121 Z2951 121),(R Z4548 u124 124),(R Z5739 u117 117)⟩⟩,⟨⟨⟨Z291,(R Z6622 u116 116),Z291,Z291⟩,(R u127 Z1597 127),Z3563,Z5202⟩,⟨Z626,(R u71 Z2016 71),Z3915,Z5341⟩,⟨Z908,Z2560,(R Z4329 u106 106),(R (R Z5538 u93 93) u117 117)⟩,⟨Z1235,(R u57 Z3032 57),Z4630,(R Z5790 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5962 u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1340,Z3319,(R Z4702 u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z7025 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1720,Z3632,Z5242⟩,⟨(R u7 Z713 7),(R (R (R Z2157 u44 44) u46 46) u58 58),Z4196,(R Z5397 u112 112)⟩,⟨Z1046,(R Z2664 u116 116),(R Z4402 u93 93),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6194 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u76 Z1426 76),Z3382,Z4953⟩,⟨⟨Z447,Z7454,Z447,Z447⟩,(R u108 (R u100 Z1846 100) 108),Z3737,(R (R Z5278 u107 107) u112 112)⟩,⟨Z778,(R Z2344 u125 125),(R Z4240 u117 117),(R Z5454 u106 106)⟩,⟨(R Z1126 u118 118),(R u127 (R u120 Z2860 120) 127),(R Z4454 u117 117),(R Z5711 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6502,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1546 126),Z3454,(R (R Z5017 u106 106) u117 117)⟩,⟨(R Z545 u107 107),Z1961,Z3841,Z5316⟩,⟨(R u65 Z856 65),(R (R (R Z2480 u44 44) u46 46) u64 64),Z4290,(R (R Z5479 u107 107) u124 124)⟩,⟨Z1182,(R u121 Z2956 121),(R Z4566 u106 106),(R (R Z5748 u117 117) u124 124)⟩⟩,⟨⟨⟨Z296,(R Z6749 u68 68),Z296,Z296⟩,Z1614,Z3570,Z5211⟩,⟨(R Z651 u93 93),(R u71 Z2023 71),Z3955,Z5347⟩,⟨Z935,(R u54 Z2572 54),Z4338,(R (R Z5553 u93 93) u107 107)⟩,⟨(R u57 Z1248 57),(R u127 (R u121 Z3057 121) 127),(R Z4650 u112 112),(R Z5802 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6018 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1364 u28 28),Z3333,(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u71 Z362 71),(R Z7178 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u100 Z1739 100),Z3651,Z5260⟩,⟨(R u7 Z723 7),Z2200,Z4210,(R Z5404 u117 117)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u54 Z2726 54),(R (R Z4407 u93 93) u117 117),(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6226 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 (R u76 Z1434 76) 84),Z3412,(R Z4959 u112 112)⟩,⟨⟨(R Z461 u12 12),(R (R Z7650 u28 28) u116 116),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1871,Z3759,Z5286⟩,⟨(R u76 Z796 76),(R u126 Z2384 126),Z4253,Z5459⟩,⟨(R u7 Z1135 7),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z4514 u106 106),(R (R Z5721 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6538 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1555,Z3498,(R (R Z5038 u112 112) u117 117)⟩,⟨(R u108 (R u76 Z588 76) 108),(R Z1974 u118 118),Z3860,Z5322⟩,⟨(R u84 Z891 84),(R u57 Z2521 57),(R Z4298 u117 117),(R Z5495 u117 117)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u121 Z2963 121),(R (R Z4576 u106 106) u117 117),(R (R Z5764 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z6757 u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1654 u128 128),Z3589,Z5217⟩,⟨(R (R Z676 u30 30) u46 46),(R u120 (R u100 Z2062 100) 120),Z4078,Z5365⟩,⟨(R u84 Z952 84),(R (R Z2607 u116 116) u118 118),Z4350,(R (R Z5566 u93 93) u112 112)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4660 u112 112) u117 117),(R Z5824 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5841 u112 112) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u127 Z3256 127),(R Z4679 u117 117)⟩,⟨⟨(R u71 Z326 71),(R Z6849 u68 68),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u1 Z1663 1),Z3613,(R (R Z5225 u93 93) u106 106)⟩,⟨Z700,(R u57 Z2086 57),Z4099,(R (R Z5378 u106 106) u117 117)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z2616,(R Z4362 u124 124),(R Z5598 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6142,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1390,Z3352,Z4929⟩,⟨⟨(R u71 Z370 71),(R Z7248 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u100 Z1754 100),Z3713,(R Z5266 u124 124)⟩,⟨(R u71 Z745 71),(R Z2213 u44 44),Z4224,(R Z5425 u93 93)⟩,⟨Z1082,(R u62 (R u54 Z2789 54) 62),Z4428,(R (R Z5634 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6338,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1471 u30 30) u61 61),Z3425,(R (R Z4975 u93 93) u117 117)⟩,⟨(R u76 Z480 76),(R Z1923 u117 117),Z3799,Z5298⟩,⟨(R u1 Z817 1),Z2406,Z4262,(R Z5467 u106 106)⟩,⟨(R u71 Z1165 71),(R u57 Z2947 57),(R Z4540 u117 117),(R (R Z5734 u112 112) u117 117)⟩⟩,⟨⟨⟨Z270,Z6590,Z270,Z270⟩,(R u127 Z1586 127),Z3545,Z5193⟩,⟨Z609,(R u7 Z1995 7),Z3868,(R Z5334 u93 93)⟩,⟨(R u84 Z903 84),(R u121 Z2541 121),(R Z4314 u93 93),(R (R Z5517 u93 93) u117 117)⟩,⟨(R u84 Z1225 84),(R u57 Z3020 57),(R Z4598 u107 107),(R (R Z5775 u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5858 u117 117) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1337,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4688 u124 124)⟩,⟨⟨(R u71 Z333 71),Z6926,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1701 65),Z3618,Z5236⟩,⟨Z704,(R u57 Z2099 57),(R Z4114 u124 124),(R (R Z5388 u107 107) u124 124)⟩,⟨Z1023,(R Z2661 u116 116),(R (R Z4386 u93 93) u107 107),Z5603⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6182,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1422 84),Z3359,Z4937⟩,⟨⟨(R u1 Z402 1),(R (R Z7360 u28 28) u116 116),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1787 u36 36),Z3719,(R Z5271 u106 106)⟩,⟨Z758,Z2323,Z4232,(R Z5434 u107 107)⟩,⟨Z1114,(R u127 (R u120 Z2856 120) 127),Z4446,(R Z5643 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z6438,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,(R u126 Z1542 126),Z3446,Z5006⟩,⟨(R Z515 u12 12),Z1937,Z3835,(R Z5305 u124 124)⟩,⟨(R u65 Z843 65),(R (R Z2449 u107 107) u112 112),(R Z4278 u107 107),(R (R Z5474 u107 107) u112 112)⟩,⟨(R u71 Z1172 71),(R u121 Z2952 121),(R (R Z4554 u106 106) u107 107),(R Z5741 u124 124)⟩⟩,⟨⟨⟨Z293,Z6642,Z293,Z293⟩,(R u127 Z1598 127),Z3564,(R Z5204 u117 117)⟩,⟨Z629,(R u71 Z2018 71),(R Z3919 u93 93),(R Z5342 u106 106)⟩,⟨Z909,(R u54 Z2561 54),(R Z4330 u106 106),(R (R Z5545 u93 93) u106 106)⟩,⟨(R u57 Z1239 57),(R u57 Z3033 57),Z4631,(R (R Z5794 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5990 u28 28) u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1341,Z3321,(R Z4703 u124 124)⟩,⟨⟨(R u7 Z341 7),Z7038,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1729,Z3642,(R Z5243 u117 117)⟩,⟨(R u7 Z714 7),(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4197 u93 93),(R (R Z5399 u112 112) u117 117)⟩,⟨Z1050,Z2668,(R Z4403 u93 93),(R (R Z5613 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6198,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 (R u76 Z1428 76) 84),Z3384,Z4955⟩,⟨⟨Z450,(R Z7590 u28 28),Z450,Z450⟩,(R u108 (R u100 Z1849 100) 108),Z3739,(R Z5279 u107 107)⟩,⟨(R Z780 u12 12),(R Z2346 u125 125),(R Z4246 u124 124),(R Z5455 u107 107)⟩,⟨(R Z1127 u118 118),(R u127 Z2869 127),(R Z4456 u117 117),(R (R Z5713 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1547 u93 93),Z3456,(R Z5023 u107 107)⟩,⟨(R u108 (R u76 Z579 76) 108),Z1963,Z3854,(R Z5318 u107 107)⟩,⟨Z864,Z2507,Z4291,(R Z5488 u112 112)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2957 121),(R Z4570 u106 106),(R (R (R Z5757 u106 106) u107 107) u117 117)⟩⟩,⟨⟨⟨Z297,(R Z6751 u68 68),Z297,Z297⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3572,(R Z5212 u106 106)⟩,⟨Z652,Z2030,(R Z3967 u124 124),(R Z5348 u117 117)⟩,⟨(R Z940 u20 20),(R u54 Z2573 54),(R Z4342 u112 112),(R (R (R Z5555 u93 93) u107 107) u117 117)⟩,⟨(R u57 Z1250 57),(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4654 u112 112),(R (R Z5803 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1365 u28 28),Z3337,(R Z4923 u93 93)⟩,⟨⟨(R u71 Z363 71),Z7189,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u100 Z1741 100),Z3689,(R Z5261 u112 112)⟩,⟨(R u7 Z725 7),Z2204,Z4212,(R Z5406 u124 124)⟩,⟨Z1076,(R Z2745 u61 61),(R (R Z4408 u93 93) u117 117),(R (R Z5621 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6266,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 (R u76 Z1437 76) 84),Z3413,Z4960⟩,⟨⟨(R u76 Z467 76),(R Z7676 u116 116),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1879,Z3760,(R Z5288 u117 117)⟩,⟨Z798,(R u126 Z2394 126),Z4254,(R Z5460 u117 117)⟩,⟨(R u7 Z1137 7),(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4532,(R (R Z5723 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6542 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1558,Z3500,Z5042⟩,⟨(R u108 (R u76 Z591 76) 108),(R Z1976 u118 118),Z3861,(R Z5323 u117 117)⟩,⟨(R u84 Z892 84),(R u57 Z2522 57),(R Z4299 u117 117),(R Z5497 u124 124)⟩,⟨(R u84 Z1219 84),(R (R u121 Z2964 121) u125 125),(R (R Z4582 u106 106) u124 124),(R (R Z5766 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z6762 u68 68) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1655 u128 128),Z3591,(R Z5218 u117 117)⟩,⟨(R (R Z677 u30 30) u46 46),(R u120 (R u100 Z2068 100) 120),(R Z4082 u106 106),(R Z5366 u112 112)⟩,⟨Z969,(R (R Z2608 u116 116) u118 118),Z4351,(R (R (R Z5568 u93 93) u112 112) u117 117)⟩,⟨(R u121 Z1271 121),(R u126 Z3205 126),(R (R Z4666 u112 112) u124 124),(R Z5826 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13868 ok13868)
