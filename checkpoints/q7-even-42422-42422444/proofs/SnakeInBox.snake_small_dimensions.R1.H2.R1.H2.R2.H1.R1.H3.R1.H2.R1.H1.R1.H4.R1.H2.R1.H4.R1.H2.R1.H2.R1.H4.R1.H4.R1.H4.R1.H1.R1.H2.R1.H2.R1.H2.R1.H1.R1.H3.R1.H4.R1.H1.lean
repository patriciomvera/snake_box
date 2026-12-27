import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30984 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9059926040) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 17046683692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 6493947543058389352456) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 8560181045397803286550) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155211) (lf 1026920779927552054) (lf 1155211) (lf 1155211)) (node (lf 59926403964965) (lf 139651667968076) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 8560262102494514708488) (lf 1728595) (lf 1728595)) (node (lf 8121032793) (lf 7305658340891777351716) (lf 8121032793) (lf 8121032793))) (node (node (lf 10134659219) (lf 15704342552) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 8634031101774372962380) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698504347) (lf 7453376395475658784780) (lf 14698504347) (lf 14698504347)) (node (lf 3375389) (lf 7453367408067613327408) (lf 3375389) (lf 3375389))) (node (node (lf 119857170497674) (lf 1080963973643681820) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042086981) (lf 765696606900404250) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 7969786154746709934100) (lf 57731273498665) (lf 57731273498665)) (lf 3490135))) (node (node (node (lf 1335435) (lf 9328492572) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 1117004865827602476) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 6493992579054663139336) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 7305649328194964455450) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 385041) (lf 1026940571136852058) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 15033221216) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486509076) (lf 8781316788803793485836) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529086) (lf 7453376408669798318116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981046450943836164) (lf 954875276826345496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405189058061467672) (lf 9371972926716181774420) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 193520556769360) (lf 7453160227091591118868) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162411) (lf 8560199081786545356862) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 954855485616783400) (lf 10805829783) (lf 10805829783)) (node (lf 6912794691) (lf 909831586588475454) (lf 6912794691) (lf 6912794691)) (node (lf 8121032745) (lf 8781587009179482718228) (lf 8121032745) (lf 8121032745)) (lf 3424613))) (node (node (node (lf 9463472261) (lf 9328607276) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 131948912361516) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893198023) (lf 8781397851398063046664) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7674728324857902694426) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 131948911755288) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (node (lf 729173) (lf 7231817308207136849932) (lf 729173) (lf 729173)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))) (node (node (lf 100066162565254) (lf 125351171489816) (lf 100066162565254) (lf 100066162565254)) (node (lf 17114325175) (lf 9371972933313251541088) (lf 17114325175) (lf 17114325175)) (node (lf 15369789603) (lf 6051252713483388846100) (lf 15369789603) (lf 15369789603)) (node (lf 3309881) (lf 8560262142076933308496) (lf 3309881) (lf 3309881))) (node (node (lf 15100813471) (lf 131952670539816) (lf 15100813471) (lf 15100813471)) (node (lf 7047094343) (lf 7453115184498247565320) (lf 7047094343) (lf 7047094343)) (node (lf 131407411962027) (lf 7674566193072293806102) (lf 131407411962027) (lf 131407411962027)) (lf 3408241))) (node (node (node (lf 1237127) (lf 14630871130) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 14227767354) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096337) (lf 8560145008904202862600) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 7305766425083811184672) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 116553870049304) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 9150666024534118629430) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 7969732107153134878732) (lf 8120901657) (lf 8120901657)) (node (lf 3260687) (lf 7969786166841337839658) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233353) (lf 360476) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 9150666053121420951658) (lf 13356277955) (lf 13356277955)) (node (lf 127558718603460) (lf 7969732111551181389844) (lf 127558718603460) (lf 127558718603460)) (lf 3490121)) (node (node (lf 8338730055520019054755) (lf 1080956277062680616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535097922191368) (lf 5903633718300100444168) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7315497005) (lf 7453250300183650320406) (lf 7315497005) (lf 7315497005)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 9328492568) (lf 155659) (lf 155659)) (node (lf 100616656707747) (lf 100062403674156) (lf 100616656707747) (lf 100616656707747)) (node (lf 8634058123378647646346) (lf 7969687068957837836296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485231) (lf 7969930271034297679894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 119856096297018) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 14227914836) (lf 59926672416781) (lf 59926672416781)) (node (lf 745555) (lf 5903624713299868942348) (lf 745555) (lf 745555)) (node (lf 16712122600) (lf 8560036937906308562980) (lf 16712122600) (lf 16712122600))) (node (node (lf 10403111059) (lf 918834384642424856) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 9150593979034708475980) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101288607) (lf 8560199054298754662412) (lf 15101288607) (lf 15101288607)) (node (lf 3244321) (lf 7674755358550294872112) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 1144026463994478620) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 765699905435287584) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032807) (lf 7305793440084505690132) (lf 8121032807) (lf 8121032807)) (lf 3473755))) (node (node (node (lf 1597603) (lf 116557561364508) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1080980466318344236) (lf 7046766631) (lf 7046766631)) (node (lf 114362968211596) (lf 7674584199774221926408) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192074417) (lf 7969741122048971030554) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647215) (lf 123154362843232) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 139653010145376) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 6493929530858903093260) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114783983) (lf 8560262117887677497380) (lf 17114783983) (lf 17114783983))) (node (node (lf 14228299922) (lf 1053954470104891416) (lf 14228299922) (lf 14228299922)) (node (lf 11585104751532957909018) (lf 1144030862041202772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272273) (lf 6051225691885624573972) (lf 15101272273) (lf 15101272273)) (node (lf 3309867) (lf 7674737355146901635140) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 1053934678895329320) (lf 12819095707) (lf 12819095707)) (node (lf 5302181955) (lf 1044943973456347206) (lf 5302181955) (lf 5302181955)) (node (lf 136905372803241) (lf 5903651740395191353366) (lf 136905372803241) (lf 136905372803241)) (lf 3359079))) (node (node (node (lf 10000375941) (lf 123154631229484) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 1144050653250650156) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714439) (lf 7674611221371986198536) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8560181047596826542106) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 11274616856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695639569) (lf 981884780365168694) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967257) (lf 7969687071156861091852) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 7453376409769309945894) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 1144039658134208536) (lf 1677910037) (lf 1677910037)) (node (lf 140200551833759) (lf 1080989262411513956) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 7231844334202947633172) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 2617548835) (lf 9150404808059149271080) (lf 2617548835) (lf 2617548835)) (node (lf 7047012361) (lf 5903624711100845686792) (lf 7047012361) (lf 7047012361)) (node (lf 130857655943338) (lf 6493992586751244533782) (lf 130857655943338) (lf 130857655943338)) (lf 3506545))) (node (node (node (lf 2751668233) (lf 1138790) (lf 2751668233) (lf 2751668233)) (node (lf 90067113590792198824411146) (lf 835642) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595533) (lf 7969876220142187741192) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147447) (lf 7674728328156437577760) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 128649974349848) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1144026463994478650) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 7674611223571009454092) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195157) (lf 7674728333653995716650) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 475164) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624729795) (lf 909801899774525448) (lf 13624729795) (lf 13624729795)) (node (lf 127558718357668) (lf 8781397857995132813332) (lf 127558718357668) (lf 127558718357668)) (lf 3457357)) (node (node (lf 88255274378863047984037892) (lf 9372026945722454507560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 7010438362724686807048) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574823) (lf 7305766419586253045782) (lf 69826572574823) (lf 69826572574823)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 100064886702104) (lf 1138821) (lf 1138821)) (node (lf 783718705347707014) (lf 112155286781996) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921869) (lf 7305631303900850290696) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788145326) (lf 6125039693076896153626) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 81000834017446539126980612) (lf 1026932874555457612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 139652204838996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 8560054952304818077732) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 100062403674136) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9150611993433217990732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114554527) (lf 8560262104693537964044) (lf 17114554527) (lf 17114554527)) (node (lf 3227941) (lf 7305793463174249873470) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 131948912361500) (lf 1302559) (lf 1302559)) (node (lf 1026937276964839618) (lf 792723702222815268) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584161893) (lf 7453376399873705295892) (lf 7584161893) (lf 7584161893)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 92368305225768) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 1117012562409111596) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 6494001586253917896712) (lf 7449747535) (lf 7449747535)) (node (lf 132507124957360) (lf 7453277323980437848090) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302673) (lf 1144042957541720170) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 118761551593620) (lf 7674521151578461880332) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204243271870) (lf 7305703377987562766374) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1237015) (lf 1008922871206674456) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 8855464095949909688410) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709555343520) (lf 7010456383720266088468) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178801) (lf 8560226106682844512324) (lf 3178801) (lf 3178801))) (node (node (lf 1564831) (lf 11274764328) (lf 1564831) (lf 1564831)) (node (lf 13356253318) (lf 5460866824533992112136) (lf 13356253318) (lf 13356253318)) (node (lf 136355549880488) (lf 6493947550754970746902) (lf 136355549880488) (lf 136355549880488)) (lf 3359083))) (node (node (node (lf 13221666949) (lf 131950724382764) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 123157516910646) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750412365) (lf 7453277314084833198088) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 8781559990880253329434) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 92365822165016) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 9371864823832450269238) (lf 11879702697) (lf 11879702697)) (node (lf 8120901657) (lf 6272613637970259607564) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 7674755353052736733222) (lf 3178765) (lf 3178765))) (node (node (lf 1677910025) (lf 1117021358502264856) (lf 1677910025) (lf 1677910025)) (node (lf 12819243169) (lf 9150639028225121796196) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076773038304280644) (lf 7969714097152671875092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244351)) (node (node (lf 11476967587) (lf 8412634124301227360296) (lf 11476967587) (lf 11476967587)) (node (lf 7047159877) (lf 7231790284410349322248) (lf 7047159877) (lf 7047159877)) (node (lf 7315742821) (lf 7969732112650693017622) (lf 7315742821) (lf 7315742821)) (lf 3506547))) (node (node (node (lf 756683911430455428) (lf 16644104312) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95668988559498) (lf 17046683706) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 7969885227341442498568) (lf 132505178579089) (lf 132505178579089)) (node (lf 974951) (lf 8560181050895361425440) (lf 974951) (lf 974951))) (node (node (lf 14027071633) (lf 12214255640) (lf 14027071633) (lf 14027071633)) (node (lf 4228309015) (lf 1117012562409111610) (lf 4228309015) (lf 4228309015)) (node (lf 1794139) (lf 7969786150348663422988) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 8781541985277836836906) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 15033171996) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 720652914045222924) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 7453250299084138692628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829)) (node (node (lf 92370051022980) (lf 14227767340) (lf 92370051022980) (lf 92370051022980)) (node (lf 99740291233317385788735498) (lf 7674521149379438624776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 7305793441184017317910) (lf 69826438324327) (lf 69826438324327)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 128652189450264) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1008918473160097836) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 8560009900915381501960) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913457) (lf 7305631313796454940698) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918813498284261508) (lf 1008922874092453972) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 7453151215494289850380) (lf 1744981) (lf 1744981)) (node (lf 958573) (lf 7969786163542802956324) (lf 958573) (lf 958573))) (node (node (lf 46731190542357) (lf 1144014369366392856) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120508441) (lf 8855491109851092566092) (lf 8120508441) (lf 8120508441)) (node (lf 1144037465285836958) (lf 6272568606372032331796) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3260711) (lf 7453376422963449479230) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1144050653250650140) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 891809491094913072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258153) (lf 8781541973183208931348) (lf 7047258153) (lf 7047258153)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 92368305700904) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 1053967664244621356) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448523) (lf 7453232278088559411208) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 7674701303260138422298) (lf 958563) (lf 958563))) (node (node (lf 1433739) (lf 119852807454744) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 16643981414) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419557378146326) (lf 6125012663782550487052) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3227907) (lf 7305766428382346068006) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 1117012562409111576) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732696719070564040734) (lf 9150639022727563657306) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 7674539170375017906196) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 8781587036667273412678) (lf 3309873) (lf 3309873))) (node (node (lf 87046200935750735069642768) (lf 123156577386536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973270597) (lf 6272523563778688778248) (lf 5973270597) (lf 5973270597)) (node (lf 109412288176133265261609002) (lf 6272613643467817746454) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391))) (node (node (node (lf 188423) (lf 1138746) (lf 188423) (lf 188423)) (node (lf 1044931881915957384) (lf 131953610063926) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 7231979435594699227144) (lf 62128917192783) (lf 62128917192783)) (node (lf 135255098540210) (lf 7453223284083444187168) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5435957257) (lf 1144006672784883736) (lf 5435957257) (lf 5435957257)) (node (lf 16174686377) (lf 9150593966940080570422) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 7453205258689818394636) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 7969930279830390702118) (lf 3293453) (lf 3293453))) (node (node (lf 2214797333) (lf 92362869375004) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 1117021358502264934) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 7231862348601457147924) (lf 128108474425541) (lf 128108474425541)) (lf 3547567)) (node (node (lf 12013854883) (lf 8412670153098246389800) (lf 12013854883) (lf 12013854883)) (node (lf 5973352457) (lf 7969660047360073564168) (lf 5973352457) (lf 5973352457)) (node (lf 7584194637) (lf 8781397859094644441110) (lf 7584194637) (lf 7584194637)) (lf 3424633))) (node (node (node (lf 106507) (lf 954863185889493046) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 13691043916) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 8560199052099731406856) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130743) (lf 8781559994178788212768) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 14630469656) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 1144039658134208570) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558312547386998810) (lf 7305793435686459179020) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195163) (lf 8781559999676346351658) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 16107044892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 936825696159399948) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 7231916391796985692180) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 125355601207428) (lf 835628) (lf 125355601207428) (lf 125355601207428)) (node (lf 120410282221763) (lf 5903651732698609958920) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332567638062) (lf 8560172038198548529174) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 9328361496) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 918834384642424876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 7305604282303086018568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735759) (lf 7674755344256643710998) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269899) (lf 1053942377691824182) (lf 1269899) (lf 1269899)) (node (lf 59926403964941) (lf 119860995244116) (lf 59926403964941) (lf 59926403964941)) (node (lf 696403) (lf 8781695088973470040072) (lf 696403) (lf 696403)) (node (lf 13872496543863466164312) (lf 7453232293481722200100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 16107044888) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 8855392030659290234956) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 7674737324360576057356) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522845) (lf 7674728336952530599984) (lf 3522845) (lf 3522845))) (node (node (lf 981871590588432522) (lf 128649974464540) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 909811794976522266) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 7305766418486741418004) (lf 66528037642343) (lf 66528037642343)) (lf 3359067))) (node (node (node (lf 1597579) (lf 1105948) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 1144026463994478636) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260804) (lf 7231862342004387381256) (lf 114362968260804) (lf 114362968260804)) (node (lf 13577312605488242360368) (lf 7453223280784909303834) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 647185) (lf 1053962168901124186) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 128657893703776) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 5682272791614206427148) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884832141374) (lf 7674737337554715590692) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10182981046451145187332) (lf 1008918473160097816) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638576050203) (lf 1053958868151615572) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556769312) (lf 7674521155976508391444) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195179) (lf 8781560010671462629438) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 1008898681950535720) (lf 12819112095) (lf 12819112095)) (node (lf 647239) (lf 1044939575007182910) (lf 647239) (lf 647239)) (node (lf 136905372803301) (lf 8560262109091584475156) (lf 136905372803301) (lf 136905372803301)) (lf 3457381))) (node (node (node (lf 10000343173) (lf 112159514787884) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 1080992560946429996) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695947) (lf 6494019600652427411464) (lf 1695947) (lf 1695947)) (node (lf 1007715) (lf 8560172040397571784730) (lf 1007715) (lf 1007715))) (node (node (lf 1433759) (lf 136347495137304) (lf 1433759) (lf 1433759)) (node (lf 26941055115281) (lf 136355548954736) (lf 26941055115281) (lf 26941055115281)) (node (lf 8120901717) (lf 7305604284502109274124) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 7453367402570055188518) (lf 3482023) (lf 3482023))) (node (node (lf 819742003734659206) (lf 1053967664244621336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325167) (lf 1117015860944093280) (lf 17114325167) (lf 17114325167)) (node (lf 15772442819) (lf 6125039689778361270292) (lf 15772442819) (lf 15772442819)) (lf 3359035)) (node (node (lf 15100813457) (lf 136350717116456) (lf 15100813457) (lf 15100813457)) (node (lf 5436399625) (lf 7674476113383164837896) (lf 5436399625) (lf 5436399625)) (node (lf 131407411765419) (lf 7969714098252183502870) (lf 131407411765419) (lf 131407411765419)) (lf 3441009))) (node (node (node (lf 1368199) (lf 15033524320) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 14630469690) (lf 32438613270563) (lf 32438613270563)) (node (lf 6510223377) (lf 7305793433487435923464) (lf 6510223377) (lf 6510223377)) (node (lf 8523817079) (lf 7453340377673756033056) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 123151745122328) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 981896874993221690) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 8560027917512914272268) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 8560081977201117233194) (lf 3293455) (lf 3293455))) (node (node (lf 5972959257) (lf 112155286667292) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 9372063010803357253738) (lf 13624713411) (lf 13624713411)) (node (lf 127558718603428) (lf 8781388850795878055956) (lf 127558718603428) (lf 127558718603428)) (lf 3195211)) (node (node (lf 1351717) (lf 1116985074618515496) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593280008) (lf 6124994647185017716744) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1957999) (lf 7969759134248457289750) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 1105944) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 1053942375476805676) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 8559982879317617229832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144046262788374734) (lf 8560226081394077073430) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 42334217805837) (lf 139647305891898) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 128657088397396) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586627) (lf 6051198665889813790732) (lf 6107586627) (lf 6107586627)) (node (lf 16712122584) (lf 7231889378995314442276) (lf 16712122584) (lf 16712122584))) (node (node (lf 12013723795) (lf 954863182198259736) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 1026932872072429644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17114603727) (lf 8781559983183671934988) (lf 17114603727) (lf 17114603727)) (node (lf 3277089) (lf 8560199074089963962416) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 1117009263874179100) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 909815093511405600) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 7453367392674450538516) (lf 66527500754985) (lf 66527500754985)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 125353654517788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1144030862041055276) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 7969732104954111623176) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 7453250302382673575962) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 1053967666459263076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 15301656676) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 7231799293808627335180) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204310388927) (lf 7010528451209908797478) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558232961156) (lf 1080976068271767576) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 8855491114249139077204) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272225) (lf 6125012668180596998164) (lf 15101272225) (lf 15101272225)) (node (lf 3326251) (lf 7969885260326791331908) (lf 3326251) (lf 3326251))) (node (node (lf 1302683) (lf 1080956277062205480) (lf 1302683) (lf 1302683)) (node (lf 56630151012419) (lf 972891876573773904) (lf 56630151012419) (lf 56630151012419)) (node (lf 136355549880548) (lf 6051225692985136201750) (lf 136355549880548) (lf 136355549880548)) (lf 3408231))) (node (node (node (lf 11074117765) (lf 125353654517804) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 12214288438) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 8560054936911655288840) (lf 1958095) (lf 1958095)) (node (lf 111830139851395718072385586) (lf 7674755346455666966554) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 92362869375000) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 8412634131997808754742) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288921) (lf 8781343810401557757964) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 136347495743512) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019320927797406) (lf 1117018059967348836) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 59930162520133) (lf 7305631310497920057364) (lf 59930162520133) (lf 59930162520133)) (lf 3506491)) (node (node (lf 2885984291) (lf 92365822312488) (lf 2885984291) (lf 2885984291)) (node (lf 5973352517) (lf 6051198663690790535176) (lf 5973352517) (lf 5973352517)) (node (lf 129207784521898) (lf 7305649325995941199894) (lf 129207784521898) (lf 129207784521898)) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 15704580202) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 15704342586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 8560172030501967134728) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800679) (lf 8560172043696106668064) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 131948911886360) (lf 11879456905) (lf 11879456905)) (node (lf 4228309043) (lf 1053958868151468090) (lf 4228309043) (lf 4228309043)) (node (lf 16644776148) (lf 7969759128750899150860) (lf 16644776148) (lf 16644776148)) (node (lf 3227925) (lf 7453376411968333201450) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 13690830876) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161600707) (lf 972852294557827080) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 6494019607249497178132) (lf 61029942616103) (lf 61029942616103)) (lf 3490125)) (node (node (lf 10773348921001831055364) (lf 12214255660) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979623499) (lf 7231799291609604079624) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 7453340372176197894166) (lf 62129856897103) (lf 62129856897103)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 116557292929048) (lf 1204357) (lf 1204357)) (node (lf 819747502366670982) (lf 131948912001068) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 42336231399437) (lf 7453205256490795139080) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696787118) (lf 6272613645666841002010) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 81000834017453136398098442) (lf 1053954472319729740) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068532859376786243596) (lf 123159932829786) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 7010429357724455305228) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 7231916400593078714404) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 1053942375476805656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691323417) (lf 9371972922318135263308) (lf 3691323417) (lf 3691323417)) (node (lf 139653010899150) (lf 5682272796012252938260) (lf 139653010899150) (lf 139653010899150)) (node (lf 3162407) (lf 7453367415764194721854) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 139646433280028) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 909820591069544490) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227497) (lf 7674737328758622568468) (lf 62129454227497) (lf 62129454227497)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 11275395112) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 1026943867054456876) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 7010510420318724866056) (lf 5302214727) (lf 5302214727)) (node (lf 132507124760752) (lf 7969786158045244817434) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433745) (lf 2953019416) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (node (lf 5973270551) (lf 7969669056758351577100) (lf 5973270551) (lf 5973270551)) (node (lf 3162371) (lf 7453277330577507614758) (lf 3162371) (lf 3162371))) (node (node (lf 2080579607) (lf 1026937269984591896) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705567) (lf 9371972930014716657754) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 7231817312605183361044) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 8560262135479863541828) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 112161460944936) (lf 1318945) (lf 1318945)) (node (lf 13826056326) (lf 5682227753418909384712) (lf 13826056326) (lf 13826056326)) (node (lf 1925227) (lf 7305604289999667413014) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 13221798021) (lf 139647305891884) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 125356540198966) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62127843434573) (lf 7674638242969750470664) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 8560226083593100328986) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1053934678895296536) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 8265096208204882935862) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510288981) (lf 7010483400919983849484) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 7969903258232626429990) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 1144050653250650136) (lf 48929945346057) (lf 48929945346057)) (node (lf 1450145) (lf 9150666049822886068324) (lf 1450145) (lf 1450145)) (node (lf 107598678076773038304280612) (lf 8781370836397368541204) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277119)) (node (node (lf 12013838499) (lf 918826689806041128) (lf 12013838499) (lf 12013838499)) (node (lf 5973254153) (lf 7305577260705321746440) (lf 5973254153) (lf 5973254153)) (node (lf 7315742797) (lf 8781388851895389683734) (lf 7315742797) (lf 7315742797)) (lf 3252619))) (node (node (node (lf 92368171745412) (lf 16643981323) (lf 92368171745412) (lf 92368171745412)) (node (lf 1053937981793255562) (lf 116561923440716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 8560181037701221892104) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 7674755349754201849888) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 475160) (lf 14027202705) (lf 14027202705)) (node (lf 3691307031) (lf 1144034160575987770) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 8560081960708442816524) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7674755355251759988778) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 15301640220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 891789699885613068) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 7674611227969055965204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597)) (node (node (lf 125355601207458) (lf 14630469676) (lf 125355601207458) (lf 125355601207458)) (node (lf 113813212455107) (lf 7969669054559328321544) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 7453367393773962166294) (lf 69826438291535) (lf 69826438291535)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 131950455947288) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1026932871938015276) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531337228) (lf 8781370829800298774536) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856716849) (lf 7453205266386399789082) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112159850864778) (lf 1026937272601968724) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623812) (lf 7674512144379207122956) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 208915397509228) (lf 8560081973902582349860) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10182728842672787832836) (lf 125351036928024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 171527438139416) (lf 9150666036628746534988) (lf 171527438139416) (lf 171527438139416)) (node (lf 139653010800798) (lf 6493929535256949604372) (lf 139653010800798) (lf 139653010800798)) (node (lf 3309863) (lf 7674737351848366751806) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 11274649640) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839556) (lf 909823889604427824) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121098345) (lf 7674755343157132083220) (lf 8121098345) (lf 8121098345)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 1053934681110429736) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 1080989262411497516) (lf 7046766601) (lf 7046766601)) (node (lf 14027448519) (lf 7674593206973476683784) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 7969849208440028119066) (lf 958547) (lf 958547))) (node (node (lf 1695883) (lf 125351036682264) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 17046683750) (lf 16040452263) (lf 16040452263)) (node (lf 1540295949652901910) (lf 6272586616372495335436) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 3252619) (lf 7453340380972290916390) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 1026943867054456856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251522628260181950494) (lf 9150666044325327929434) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024067) (lf 7969687075554907602964) (lf 6913024067) (lf 6913024067)) (node (lf 3178809) (lf 8560262136579375169606) (lf 3178809) (lf 3178809))) (node (node (lf 10625756950164884652048) (lf 125355600674856) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7047012421) (lf 6493884492663606050824) (lf 7047012421) (lf 7047012421)) (node (lf 109412288176133265261412394) (lf 7231844335302459260950) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309935))) (node (node (node (lf 319495) (lf 13691347020) (lf 319495) (lf 319495)) (node (lf 1044931881915941000) (lf 136351656640566) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510223437) (lf 7305766411889671651336) (lf 6510223437) (lf 6510223437)) (node (lf 991349) (lf 7453232291282698944544) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 360472) (lf 3288604689) (lf 3288604689)) (node (lf 132503030800529) (lf 8634103147273783115830) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526426865689) (lf 8560009903114404757516) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 8560226090190170095654) (lf 3162383) (lf 3162383))) (node (node (lf 1677893641) (lf 1026913080728420380) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 1117024657037197414) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 7305649324896429572116) (lf 128108474425509) (lf 128108474425509)) (lf 3457347)) (node (node (lf 15235080355) (lf 981877084589342760) (lf 15235080355) (lf 15235080355)) (node (lf 7047094281) (lf 8559955857719852957704) (lf 7047094281) (lf 7047094281)) (node (lf 7584194605) (lf 6494019608349008805910) (lf 7584194605) (lf 7584194605)) (lf 3449251))) (node (node (node (lf 221195) (lf 981884783653765174) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 128656551526476) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 8781559980984648679432) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114783927) (lf 7969930276531855818784) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 15033171992) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1117021358502264890) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388194831515674) (lf 7453367388276404027404) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244315) (lf 8560262121186212380714) (lf 3244315) (lf 3244315))) (node (node (lf 86871821664394) (lf 16643981340) (lf 86871821664394) (lf 86871821664394)) (node (lf 5704884293) (lf 972854493581082636) (lf 5704884293) (lf 5704884293)) (node (lf 62129454243941) (lf 7305703368091958116372) (lf 62129454243941) (lf 62129454243941)) (lf 3408215)) (node (node (lf 1368103) (lf 15704342572) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 6051225685288554807304) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361578709332299202606) (lf 7453376400973216923670) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 92368036757528) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 954863182198259756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634004080183119200394) (lf 7453178234893030866952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735727) (lf 7969903249436533407766) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1400971) (lf 1080963975187660854) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456473) (lf 7674593222366639472676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 16643981336) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 9150566957436944203852) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101288655) (lf 8560181039900245147660) (lf 15101288655) (lf 15101288655)) (node (lf 3178785) (lf 7453376415266868084784) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 1080976068271767580) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 909811795379175450) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161895) (lf 7453340371076686266388) (lf 7584161895) (lf 7584161895)) (lf 3391835))) (node (node (node (lf 1335443) (lf 1138716) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 116555078336556) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362968260748) (lf 7305649318299359805448) (lf 114362968260748) (lf 114362968260748)) (node (lf 13577312604388730732592) (lf 7231871359099246788634) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 385055) (lf 1080983766665396314) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 131956428636256) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 6051207673089068548108) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884832075838) (lf 8560181053094384680996) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10000416900) (lf 1026932871938015256) (lf 10000416900) (lf 10000416900)) (node (lf 32439015923739) (lf 1080980466318491732) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556703776) (lf 7969669061156398088212) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244331) (lf 8560226103384309628990) (lf 3244331) (lf 3244331))) (node (node (lf 1319071) (lf 1026913080728453160) (lf 1319071) (lf 1319071)) (node (lf 6912860231) (lf 936857581996605510) (lf 6912860231) (lf 6912860231)) (node (lf 132506789388457) (lf 8781623037976501747732) (lf 132506789388457) (lf 132506789388457)) (lf 3506533))) (node (node (node (lf 11074084997) (lf 116557561364524) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 1117021358502264876) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714443) (lf 7305676339897124077576) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 7453376403172240179226) (lf 1007699) (lf 1007699))) (node (node (lf 1695903) (lf 139646432673816) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385241) (lf 7453178237092054122508) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 7674728331454972461094) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768341) (lf 1080989262411497496) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 6272613642368306118676) (lf 15772442787) (lf 15772442787)) (lf 3391803)) (node (node (lf 123156108132496) (lf 139649252048936) (lf 123156108132496) (lf 123156108132496)) (node (lf 7047159879) (lf 5534689829625983565832) (lf 7047159879) (lf 7047159879)) (node (lf 130857656139978) (lf 8560009908611962896406) (lf 130857656139978) (lf 130857656139978)) (lf 3457393))) (node (node (node (lf 1630343) (lf 15301959780) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 15033172026) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298487312) (lf 7453367386077380771848) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147495) (lf 7305793446681575456800) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 125351036813336) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1080976068271767610) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 7453232280287582666764) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326223) (lf 7453340383171314171946) (lf 3326223) (lf 3326223))) (node (node (lf 5972893705) (lf 125351036813340) (lf 5972893705) (lf 5972893705)) (node (lf 14161584323) (lf 9372063014101892137072) (lf 14161584323) (lf 14161584323)) (node (lf 1044961022799544484) (lf 7305658332095684329492) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342667)) (node (node (lf 55528357437477) (lf 1144006672785391656) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 6272568599774962565128) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7453277321781414592534) (lf 62129856929895) (lf 62129856929895)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1080963973643681836) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 6051252706886319079432) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374702) (lf 8560262110191096102934) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 80999653353768227677749252) (lf 954875280517398604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 131955623329876) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 6124985642184786214924) (lf 14698586323) (lf 14698586323)) (node (lf 16712007896) (lf 7453250307880231714852) (lf 16712007896) (lf 16712007896))) (node (node (lf 14161207443) (lf 1008906378532012056) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 8634103159368411021388) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114603679) (lf 7969930265536739541004) (lf 17114603679) (lf 17114603679)) (node (lf 3293473) (lf 8560262124484747264048) (lf 3293473) (lf 3293473))) (node (node (lf 1279039888305635348) (lf 1080987063388209180) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311429) (lf 909815093914058784) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274537) (lf 7674728321559367811092) (lf 7047274537) (lf 7047274537)) (lf 3539291))) (node (node (node (lf 1089541) (lf 128652189450268) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 119853613269036) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 8560027915313891016712) (lf 5436465227) (lf 5436465227)) (node (lf 132506789224625) (lf 7969759136447480545306) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187979) (lf 131950455947366) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 128658162139236) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 7305586270103599759372) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783935) (lf 7453250308979743342630) (lf 17114783935) (lf 17114783935))) (node (node (lf 116558232961156) (lf 1117004865827602456) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 9371999948313946046548) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 6272586620770541846548) (lf 15101206689) (lf 15101206689)) (node (lf 3457325) (lf 8560181070686570725444) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 1144006672784916520) (lf 12819095703) (lf 12819095703)) (node (lf 113263053914246) (lf 972891876976427088) (lf 113263053914246) (lf 113263053914246)) (node (lf 131957033566376) (lf 6125012669280108625942) (lf 131957033566376) (lf 131957033566376)) (lf 3424615))) (node (node (node (lf 13221601413) (lf 9328967724) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 112162400469046) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 7231916385199915925512) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7969903251635556663322) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 954855485616750616) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 918834386387435574) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 991321) (lf 6051252709085342334988) (lf 991321) (lf 991321)) (node (lf 3260681) (lf 7969885243834116915238) (lf 3260681) (lf 3260681))) (node (node (lf 2214797335) (lf 139646433280024) (lf 2214797335) (lf 2214797335)) (node (lf 1564849) (lf 1144039658134224996) (lf 1564849) (lf 1564849)) (node (lf 55531981545509) (lf 7453205263087864905748) (lf 55531981545509) (lf 55531981545509)) (lf 3522875)) (node (node (lf 2886000675) (lf 7822338313941447966760) (lf 2886000675) (lf 2886000675)) (node (lf 7047094341) (lf 6272559592575707807752) (lf 7047094341) (lf 7047094341)) (node (lf 1071985919098699946) (lf 7453223278585886048278) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391859))) (node (node (node (lf 756683911430455428) (lf 15704612970) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267570048622602) (lf 16107044922) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132506252353741) (lf 7453376393276635529224) (lf 132506252353741) (lf 132506252353741)) (node (lf 1040503) (lf 7453376406470775062560) (lf 1040503) (lf 1040503))) (node (node (lf 14026940553) (lf 136347495268376) (lf 14026940553) (lf 14026940553)) (node (lf 3691405351) (lf 1144030862041055290) (lf 3691405351) (lf 3691405351)) (node (lf 16644833497) (lf 8560054939110678544396) (lf 16644833497) (lf 16644833497)) (node (lf 3162391) (lf 7674737340853250474026) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 14227767324) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 666609718516678668) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 7231889370199221420052) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 125905424130211) (lf 475180) (lf 125905424130211) (lf 125905424130211)) (node (lf 99739700883462732043010058) (lf 7305586267904576503816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 8560145016600784257046) (lf 69826572574799) (lf 69826572574799)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 119856096296984) (lf 1335429) (lf 1335429)) (node (lf 819750800968704134) (lf 954875276826345516) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535388872717) (lf 7674566185375712411656) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7010483408616565243930) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 1144026464867303500) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 7231790286609372577804) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 7305703376888051138596) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 1080963973643681816) (lf 1220629) (lf 1220629)) (node (lf 8120623145) (lf 1117004865827815500) (lf 8120623145) (lf 8120623145)) (node (lf 123159933730974) (lf 5903633724897170210836) (lf 123159933730974) (lf 123159933730974)) (node (lf 3211559) (lf 7674728344649111994430) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 1117021358502264860) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 909820591472197674) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032805) (lf 7969885233938512265236) (lf 8121032805) (lf 8121032805)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 11275427880) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 1080987063388209196) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 7231871349203642138632) (lf 7449731147) (lf 7449731147)) (node (lf 132506722107568) (lf 7305766421785276301338) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1695889) (lf 229400) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 15704342630) (lf 12819226795) (lf 12819226795)) (node (lf 1540295949653000262) (lf 8781325796003048243212) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 3187075) (lf 7969786164642314584102) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 1117009263874179096) (lf 3691192343) (lf 3691192343)) (node (lf 11732412989545260630046) (lf 1117012562409209946) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7969930297422576746566) (lf 3244337) (lf 3244337))) (node (node (lf 53328528777241) (lf 116559507521576) (lf 53328528777241) (lf 53328528777241)) (node (lf 113263053914246) (lf 5903588682303826657288) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076604459) (lf 7453178242589612261398) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 7231862348606289805445) (lf 12214919222) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881915957412) (lf 12214648886) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6510223439) (lf 7969786148149640167432) (lf 6510223439) (lf 6510223439)) (node (lf 1859763) (lf 8560262112390119358490) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 1080956277062172696) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 954863183406465078) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 7231844329804901122060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 8560199068592405823526) (lf 3244301) (lf 3244301))) (node (node (lf 5972893719) (lf 92361929850908) (lf 5972893719) (lf 5972893719)) (node (lf 12752126112) (lf 9372026978707803340900) (lf 12752126112) (lf 12752126112)) (node (lf 107598678058756990325784612) (lf 6272631656766815633428) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309887)) (node (node (lf 15235063971) (lf 8855355982071061905448) (lf 15235063971) (lf 15235063971)) (node (lf 7046995977) (lf 7453151213295266594824) (lf 7046995977) (lf 7046995977)) (node (lf 7315742765) (lf 7305658333195195957270) (lf 7315742765) (lf 7315742765)) (lf 3375481))) (node (node (node (lf 92368641532038) (lf 16644137080) (lf 92368641532038) (lf 92368641532038)) (node (lf 128654538793098) (lf 123158993305676) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 7674755336560062316552) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974903) (lf 7969903254934091546656) (lf 974903) (lf 974903))) (node (node (lf 7674638256168252833928) (lf 13690830872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680295) (lf 1026943867054456890) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558312547387064394) (lf 7305766414088694906892) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293463) (lf 7969903260431649685546) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 835612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778560579) (lf 909804098395127820) (lf 6778560579) (lf 6778560579)) (node (lf 108203214755541699262988326) (lf 7969759133148945661972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749)) (node (node (lf 1026913085091496068) (lf 15033172012) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410416455883) (lf 8559964864919107715080) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332567834702) (lf 7674728322658879438870) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 136348502523928) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 1053954470104891436) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 6125057697579801018376) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722499121) (lf 6272631660065350516762) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112159649513604) (lf 1053958870366240852) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623764) (lf 7969660049559096819724) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089087) (lf 7453340379872779288612) (lf 2089087) (lf 2089087))) (node (node (lf 83418980732527781374738436) (lf 6845579288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 171531867439144) (lf 9150566961834990714964) (lf 171531867439144) (lf 171531867439144)) (node (lf 139652608147614) (lf 7231799298206673846292) (lf 139652608147614) (lf 139652608147614)) (node (lf 3326247) (lf 8560181067388035842110) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 92362869407784) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 909823890007081008) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 7969903248337021779988) (lf 66528037642281) (lf 66528037642281)) (lf 3375461))) (node (node (node (lf 2483200005) (lf 1138732) (lf 2483200005) (lf 2483200005)) (node (lf 89464347790445215167578120) (lf 1117018059967332396) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1712335) (lf 7969741112153366380552) (lf 1712335) (lf 1712335)) (node (lf 1007735) (lf 7305793443383040573466) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 6845333528) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 6493947545257412608012) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 8560145025396877279270) (lf 3293443) (lf 3293443))) (node (node (lf 86871553228934) (lf 1080987063388209176) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819292335) (lf 9372063002007264231514) (lf 12819292335) (lf 12819292335)) (node (lf 15772459235) (lf 8559982885914686996500) (lf 15772459235) (lf 15772459235)) (node (lf 3227961) (lf 8781695123058330501190) (lf 3227961) (lf 3227961))) (node (node (lf 10625756950164884619280) (lf 11275124776) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294601) (lf 7231754255613330292744) (lf 4765294601) (lf 4765294601)) (node (lf 109412288167125515646877738) (lf 7305631311597431685142) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342703))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 7453340364479616499720) (lf 7583965261) (lf 7583965261)) (node (lf 958565) (lf 7453250305681208459296) (lf 958565) (lf 958565))) (node (node (lf 5436088337) (lf 100059182366744) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 8855464076158700388406) (lf 16174686353) (lf 16174686353)) (node (lf 8120967257) (lf 7231862344203410636812) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 8781695105466144456742) (lf 3211535) (lf 3211535))) (node (node (lf 5972893717) (lf 92365822165020) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 1144046255204073574) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 7453223277486374420500) (lf 125909316706469) (lf 125909316706469)) (lf 3408201)) (node (node (lf 12013887651) (lf 8855446054063609479208) (lf 12013887651) (lf 12013887651)) (node (lf 7047159817) (lf 8781316786604770230280) (lf 7047159817) (lf 7047159817)) (node (lf 7315693645) (lf 7010528442413815775254) (lf 7315693645) (lf 7315693645)) (lf 3473785))) (node (node (node (lf 352267) (lf 1008906381149601846) (lf 352267) (lf 352267)) (node (lf 59926672416811) (lf 131955086458956) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080987069898670224) (lf 7969930263337716285448) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139654621749430) (lf 8560226086891635212320) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1812127763) (lf 15301640216) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 1144050653250650170) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569931) (lf 7674728317161321299980) (lf 14698569931) (lf 14698569931)) (node (lf 3277083) (lf 7453340386469849055280) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 17046683676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6778626117) (lf 972858891627593748) (lf 6778626117) (lf 6778626117)) (node (lf 66527500755045) (lf 7453277320681902964756) (lf 66527500755045) (lf 66527500755045)) (lf 3424599)) (node (node (lf 56628540153895) (lf 16107044908) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 6125012661583527231496) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735787) (lf 7674737329858134196246) (lf 140203907735787) (lf 140203907735787)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 9060057112) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 1026920777309929516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456714) (lf 7674539163777948139528) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485263) (lf 8560199059796312801302) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1663115) (lf 1116992772475125814) (lf 1663115) (lf 1663115)) (node (lf 59926672416805) (lf 125358553464916) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704933443) (lf 5682263784414951669772) (lf 5704933443) (lf 5704933443)) (node (lf 136905708339416) (lf 7969741127546529169444) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161191059) (lf 17046683672) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 8412724216084984234060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114603739) (lf 7674755338759085572108) (lf 17114603739) (lf 17114603739)) (node (lf 3211553) (lf 7674737344151785357360) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 1117004865827602460) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 747685506925772832) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243881) (lf 7969849205141493235732) (lf 62129454243881) (lf 62129454243881)) (lf 3440987))) (node (node (node (lf 1597587) (lf 100064886702108) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 1053958868151468076) (lf 2751782921) (lf 2751782921)) (node (lf 112713499443340) (lf 7453223270889304653832) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192074449) (lf 7453232287984164061210) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647199) (lf 1144034161448697946) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 136354475212896) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 6272568601973985820684) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 7674755351953225105444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558232961156) (lf 112157031759896) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 1117009263874326612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401054597152) (lf 8781325800401094754324) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260715) (lf 8560262132181328658494) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 92365822197800) (lf 10671579287) (lf 10671579287)) (node (lf 843847) (lf 972886379418288198) (lf 843847) (lf 843847)) (node (lf 136904835899561) (lf 8781695095570539806740) (lf 136904835899561) (lf 136904835899561)) (lf 3539301))) (node (node (node (lf 13221568645) (lf 119856096297004) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 1117024657037197356) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695943) (lf 7453250292487068925960) (lf 1695943) (lf 1695943)) (node (lf 811091) (lf 7674737332057157451802) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 92361929850904) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 139654620758136) (lf 62125695672337) (lf 62125695672337)) (node (lf 794713) (lf 7674539165976971395084) (lf 794713) (lf 794713)) (node (lf 3178761) (lf 7969876236634862157862) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1117018059967332376) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 9372063005305799114848) (lf 140200551833775) (lf 140200551833775)) (node (lf 1053967672365564066) (lf 7010483405318030360596) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3440955)) (node (node (lf 1335331) (lf 7822239234749645635624) (lf 1335331) (lf 1335331)) (node (lf 5973270537) (lf 5682263782215928414216) (lf 5973270537) (lf 5973270537)) (node (lf 130857656139946) (lf 6272631657866327261206) (lf 130857656139946) (lf 130857656139946)) (lf 3482023))) (node (node (node (lf 1122313) (lf 835595) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 15301640250) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573325) (lf 7674728314962298044424) (lf 123709085573325) (lf 123709085573325)) (node (lf 991351) (lf 7453367399271520305184) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 6845464600) (lf 14026940557) (lf 14026940557)) (node (lf 100067571941522) (lf 1117004865827602490) (lf 100067571941522) (lf 100067571941522)) (node (lf 15034163412) (lf 7453250294686092181516) (lf 15034163412) (lf 15034163412)) (node (lf 3178773) (lf 7453367404769078444074) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 12214255644) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 909801899371872264) (lf 15235326147) (lf 15235326147)) (node (lf 125909249589412) (lf 7453232284685629177876) (lf 125909249589412) (lf 125909249589412)) (lf 3391821)) (node (node (lf 10773096719422698307588) (lf 8855491090059883266088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50033081294923) (lf 6493929528659879837704) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574827) (lf 7969786155846221561878) (lf 69826572574827) (lf 69826572574827)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 100064618266648) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1144014369366392876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921925) (lf 6125039683181291503624) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913600174) (lf 6051252716781923729434) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81000833945388945089052676) (lf 981896878281670732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 136353669906516) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 6272559594774731063308) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 7969759141945038684196) (lf 1040507) (lf 1040507))) (node (node (lf 12013756563) (lf 1026920777309929496) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 8855464088253328293964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17114554575) (lf 8560226075896518934540) (lf 17114554575) (lf 17114554575)) (node (lf 3195173) (lf 8781695110963702595632) (lf 3195173) (lf 3195173))) (node (node (lf 1279039888305586188) (lf 1144039658134208540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182341) (lf 1044923082332766240) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 7969876226739257507860) (lf 66528037642341) (lf 66528037642341)) (lf 3318163))) (node (node (node (lf 872488965) (lf 139647305891868) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1080983764853276716) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 6272640657369000624136) (lf 5436465223) (lf 5436465223)) (node (lf 132507124957392) (lf 7305703371390492999706) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187975) (lf 1080992562758418538) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 7453160222693544607756) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114718399) (lf 8560054953404329705510) (lf 17114718399) (lf 17114718399))) (node (node (lf 14228299908) (lf 1144026463994478616) (lf 14228299908) (lf 14228299908)) (node (lf 34638576148527) (lf 9372026969911710318676) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622460577) (lf 6493947549655459119124) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 7969930296323065118788) (lf 3522861) (lf 3522861))) (node (node (lf 1302679) (lf 100066832859176) (lf 1302679) (lf 1302679)) (node (lf 113263053914246) (lf 1044953869060997208) (lf 113263053914246) (lf 113263053914246)) (node (lf 136355080077480) (lf 6272586621870053474326) (lf 136355080077480) (lf 136355080077480)) (lf 3457383))) (node (node (node (lf 11074183301) (lf 128652189450284) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 116560447045686) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465229) (lf 7305703361494888349704) (lf 5436465229) (lf 5436465229)) (node (lf 2023635) (lf 8560199061995336056858) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1026913080728420376) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 8855355989767643299894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 729113) (lf 6125039685380314759180) (lf 729113) (lf 729113)) (node (lf 3293449) (lf 8560181054193896308774) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 1080992560946429976) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564833) (lf 8855491123045232099428) (lf 1564833) (lf 1564833)) (node (lf 57731139018789) (lf 7674566191972782178324) (lf 57731139018789) (lf 57731139018789)) (lf 3211583)) (node (node (lf 11208532131) (lf 8265060171711282511912) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 6493920521460625080328) (lf 5436383241) (lf 5436383241)) (node (lf 7584194667) (lf 7674584207470803320854) (lf 7584194667) (lf 7584194667)) (lf 3473779))) (node (node (node (lf 79174032212100) (lf 16643981319) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 16643981370) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 7674737322161552801800) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 7674737335355692335136) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 139646432804888) (lf 11879587985) (lf 11879587985)) (node (lf 4228309031) (lf 1080983764853276730) (lf 4228309031) (lf 4228309031)) (node (lf 136354476007636) (lf 7453277316283856453644) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211543) (lf 7969885246033140170794) (lf 3211543) (lf 3211543))) (node (node (lf 32437673615379) (lf 14630469660) (lf 32437673615379) (lf 32437673615379)) (node (lf 14161633475) (lf 666609718919331852) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7305676346494193844244) (lf 61029808136231) (lf 61029808136231)) (lf 3375445)) (node (node (lf 125905424130181) (lf 13690830892) (lf 125905424130181) (lf 125905424130181)) (node (lf 99740291179273090748661770) (lf 7453160220494521352200) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 8781505945485701529622) (lf 69826572574767) (lf 69826572574767)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 9060532248) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 981896874993221676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531386436) (lf 7969714090555602108424) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856946257) (lf 7231844337501482516506) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79174300680324) (lf 981901276328181844) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719403) (lf 14630568026) (lf 3288719403) (lf 3288719403)) (node (lf 981901281160872082) (lf 7305577262904345001996) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 7453277329477995986980) (lf 1007725) (lf 1007725))) (node (node (lf 46731190509587) (lf 1116992771199516696) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120623129) (lf 1144026463994691660) (lf 8120623129) (lf 8120623129)) (node (lf 139653010899102) (lf 6124994653782087483412) (lf 139653010899102) (lf 139653010899102)) (node (lf 3227943) (lf 8560172060188781084734) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 1144046255204073500) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 1071950177655177258) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738601) (lf 8560181044298291658772) (lf 66527500738601) (lf 66527500738601)) (lf 3473761))) (node (node (node (lf 1409392645) (lf 92368037265448) (lf 1409392645) (lf 1409392645)) (node (lf 7046832169) (lf 1117015860944044076) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 7305658325498614562824) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 7453340374375221149722) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 100059182235672) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 16107044966) (lf 16040452267) (lf 16040452267)) (node (lf 1540295949653000214) (lf 6051225687487578062860) (lf 1540295949653000214) (lf 1540295949653000214)) (node (lf 3195139) (lf 8560081975002093977638) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 1026940568519524376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719070832476190) (lf 1144034160576086106) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181475939) (lf 7453178241490100633620) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 8560226107782356140102) (lf 3260721) (lf 3260721))) (node (node (lf 10625473221738958618640) (lf 119858042454056) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5436399685) (lf 6051162634893771505672) (lf 5436399685) (lf 5436399685)) (node (lf 109412288176133265261609034) (lf 7969687076654419230742) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387))) (node (node (node (lf 73735) (lf 12214951990) (lf 73735) (lf 73735)) (node (lf 1044928033423917192) (lf 128655075131446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965263) (lf 8560081958509419560968) (lf 7583965263) (lf 7583965263)) (node (lf 1728691) (lf 6125057710773940551712) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1116985074618007576) (lf 3288473609) (lf 3288473609)) (node (lf 11879653521) (lf 9150539923744552026166) (lf 11879653521) (lf 11879653521)) (node (lf 8120901717) (lf 7305631306099873546252) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 8781559997477323096102) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 11274616860) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 9372063007504822370404) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 6493992585651732906004) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3350935)) (node (node (lf 11476983971) (lf 9150503887250951602216) (lf 11476983971) (lf 11476983971)) (node (lf 7047159889) (lf 7674512142180183867400) (lf 7047159889) (lf 7047159889)) (node (lf 7584194661) (lf 7453232285785140805654) (lf 7584194661) (lf 7584194661)) (lf 3408249))) (node (node (node (lf 1138699) (lf 17046790270) (lf 1138699) (lf 1138699)) (node (lf 128654337392778) (lf 125358016593996) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 7969903241739952013320) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114800375) (lf 8560199065293870940192) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 14227767320) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1053967664244621370) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558312547387064346) (lf 7453340366678639755276) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3162395) (lf 8560199070791429079082) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 15704342556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128323) (lf 909804098797781004) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118569510) (lf 8781415872393642328084) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490133)) (node (node (lf 125355399856260) (lf 15301640236) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509478091) (lf 8781325793804024987656) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 7969876227838769135638) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 139647305891864) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1080976068271767596) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 6272631650169745866760) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 6493992588950267789338) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 139275) (lf 1144030862913814612) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 8559955859918876213260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832141422) (lf 7453367401470543560740) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10182981044251920580612) (lf 128649974464536) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 171531867439128) (lf 9150593983432754987092) (lf 171531867439128) (lf 171531867439128)) (node (lf 1843297) (lf 7305586274501646270484) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 7674755366246876266558) (lf 3522857) (lf 3522857))) (node (node (lf 10805829787) (lf 918826688060948520) (lf 10805829787) (lf 10805829787)) (node (lf 5302181955) (lf 909831586185822270) (lf 5302181955) (lf 5302181955)) (node (lf 7584161833) (lf 7969930269934786052116) (lf 7584161833) (lf 7584161833)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 100064886702124) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 1144039658134208556) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040730831) (lf 8560036922513145774088) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7453367395972985421850) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 128649974218776) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288981) (lf 7010456379322219577356) (lf 6510288981) (lf 6510288981)) (node (lf 3318163) (lf 8781505954281794551846) (lf 3318163) (lf 3318163))) (node (node (lf 100065692762246) (lf 1117015860944044056) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819292319) (lf 8855464099248444571744) (lf 12819292319) (lf 12819292319)) (node (lf 15369789635) (lf 8781343814799604269076) (lf 15369789635) (lf 15369789635)) (node (lf 3277113) (lf 7969930299621600002122) (lf 3277113) (lf 3277113))) (node (node (lf 10625756950164750401552) (lf 128654135607336) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973352519) (lf 7305541231908302716936) (lf 5973352519) (lf 5973352519)) (node (lf 131407411962059) (lf 7453205264187376533526) (lf 131407411962059) (lf 131407411962059)) (lf 3375473))) (node (node (node (lf 1122439) (lf 14228217940) (lf 1122439) (lf 1122439)) (node (lf 25841543503907) (lf 13690830906) (lf 25841543503907) (lf 25841543503907)) (node (lf 62128917192781) (lf 7674701293364533772296) (lf 62128917192781) (lf 62128917192781)) (node (lf 958549) (lf 7453277327278972731424) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 112155286667288) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026295952) (lf 8855491097756464660534) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6510288921) (lf 7453223273088327909388) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 7453277332776530870314) (lf 3244303) (lf 3244303))) (node (node (lf 2214797321) (lf 1116985074618007580) (lf 2214797321) (lf 2214797321)) (node (lf 97322144410151951708749891) (lf 1144050653250650214) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108474179749) (lf 7674584206371291693076) (lf 128108474179749) (lf 128108474179749)) (lf 3457353)) (node (node (lf 15235113123) (lf 9150593959243499175976) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098593296452) (lf 5682272789415183171592) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7315693613) (lf 7305676347593705472022) (lf 7315693613) (lf 7315693613)) (lf 3506553))) (node (node (node (lf 614411) (lf 1008906381418037302) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 8560226073697495678984) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2039929) (lf 6494001601647080685604) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 835608) (lf 5570256915) (lf 5570256915)) (node (lf 105015642742935) (lf 954875278034370636) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569883) (lf 8560172032700990390284) (lf 14698569883) (lf 14698569883)) (node (lf 3293467) (lf 7305793455477668479024) (lf 3293467) (lf 3293467))) (node (node (lf 119857371897994) (lf 100062403674140) (lf 119857371897994) (lf 119857371897994)) (node (lf 6778691653) (lf 891795197443751958) (lf 6778691653) (lf 6778691653)) (node (lf 7047274597) (lf 7674638249566820237332) (lf 7047274597) (lf 7047274597)) (lf 3473751)) (node (node (lf 88858040197222780681601030) (lf 16643981356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 6272586614173472079880) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 7969885235038023893014) (lf 132507192090831) (lf 132507192090831)) (lf 100064886702087))))))
set_option maxRecDepth 524288 in
private def p30984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13cc3e550cd850a03447f550cb8b0a3eaa370c6e10155425602d9094a19303cc21d80c8a18f03cc862c43d019101be030806e8dbf015c05580570db61b7c3f087d30d8e1bc4035813704320ba41074f9580ae3e52861c063076543062538126a17f41fc0de50a986ba42a2810d021015542f614f8feca17703cc85c47638fc61d8a85cc08505560322203c087080d27a617f834a8817021c20549e793c2279c2f889e8a16f018c15680c8a16b41440de50b385de3fb2858c2f71ff942be137800b02e542b60178090a157413c3924f9584460b3c7ca8fec9fe73fcc055507380ae00cc0e5907304dd1b9637280aaa15316d41f850a784f20b2a852c6db0155428e7f78200a14305447fe47cd8fd21f343255075811a41d438d509f80ae087c019806aa13b0c8c19a509ba09e1cd284cc14b01aa088c14c8ffd80ae40ac3c7871b03fe002c0028ffca057015c36786f52055408681082048ea71ee43a950978c5a0b7a84ac0fd033201f419182f702e6421481186faa013003405590090d6d424e3c78728a1230ac4309508f80c206bc09e5039a07202aa846c1d103e11b7636e80aaa1170ac43175089a0a206da843d04f0da9421607e813684d30c8c1345083891213da7f1c0631fc5420603e82688e8b1fa43a2507fa0461c2283ec7b90e4d41ee1359079811a41de39490758f1e1b623b6c08101ca4102360c6c10ed941ce394800d0f1e1af2838c69b0fae1fa43f346c58d8a1dda7f1c2ad1fc541be23f8522a0db1fdc3c2c7e90f091f663ed87d8a0d71b8c05550698f021e6c3fe47718fd21dc27c9c7211f260b2a833c20b061141960708f70a0c70b841988328a0c3038c80e47f38fea1fcc7eb505f887e032282ec04300e5416e07090369fcb02c405b8fe4a0b302ac8048722a0af1f843904f9f808a3e7a82ac1cd0ade081a829c7d30e2d4146384904f8fa61b2a825c05b0446412a3a1c7f50e85413639190270599412e018806aa0931f8c3694f599fd20b323e5c64b0d363d643e546a3a08a1a8a823c65b1fae411634d8f590fe5410e07390418096025a81fc07d00b60734818826b0e2a40f63f18722a043408438b503b80b640c281cc6db0fc21b4281bc0810082025a360c0ab0d821b9281ac6df015540ce221851ca0630734100502f8b6a1044494502d82a2405a35dc0431ee51ad602c80d7046a054405586db0dbe1ad435d86c70de240ae0358003026d3dae0228f6aa053023416586d3204f1f8c3995025810e10e406447398e7202aa811c7d30de140863e986de8e731b847c581368d7f1afc39c501f8be227e280ec0811fc9406e02c8149063604dc39dc73b0ddb1f84376501980b200cc06a814b202f01ac7f3c0ab1fce1b1a80ac7b90df9404e7ca82ca9ff33fe43895011833204da807c7e10e25403602f806ca0171f8c37c50098fc61b72803c7050371400e03e829701b6400a7f9cff30dc5401602d822103fe06dc38987e10e09400e0db80ab1fce1c120bfc08302fd4006080813a9fff1bcc3dc87189ffb04dc0358ffb8dda3fe63f086c69fef1c1c374c7e30dd107e604281f89feb01040374f83810e3e0a7f9c1ff1fe31afc38d47b38fd21eca7f7c71b01561afc37141f9856a09d20f9c1f3002a07e27f6c1cd03fd3fae1658fe981561cc47f3c7e10db53f9602480969fc7073c107407380be01ca7f0c0630572073c1084fdf8ff61f1631086c38d861f12350c6630d423d3e7a786829fbb005c01481f09ec7011c7b14fa9844215ca0c1c0830305076e26e84610b363ea20ecc1d903b61962362c6c50fbd3f6e0da85229fb319942c48682831b05b40c64fd78cc63f2a7eac671074e12d27e9c6790d153f460ea802a9f9f19bc3514fcd8a421dc43f487929f971a3c3514f398bd20e9c79c4fc988e218ca3b9c7db0ee53f1e33b86b09f8b01a42678bf29f871dbc3c1c7f50f053f0625a8fbf8ede1de63fa87789f7b3ee432c4fbb85ba0b540644fb9804a009c2a34fb78cea132c7dac135096d3ece15a82709f630acc1394faf8712108a7d6c3fd08453eae347869f0c3e1fcc3fa87be9f531a0c7d3c52108ff1f643ed879488eb11d405a847e9f4b197c260848309353e8e009802707253e860e882709f3f017c12780729f3b04140924f9b820204927cccf9918fa0f046384f999f1e31fc1e28c6e9f2f0b347cac7131f271f843984f91816a03140e24f8f87ae0efc6394f8d81d201ba7c5c7b90de53e2605d80c100553e1e32e85571f0b1a6c3d087db0fd507560e981d50cb10eb6032844107593e0e221840a9f0319dc2894f7f80ca0ed27bec05f01e201ba7bdc62f0c6a3de61588f77889603227bac1a50a293dce0748f7180be01ba7b7c6770d153db6296824b887a11f2038c05f01d6092c0384f6b80be093c0384f698cee16aa7b3c2b10c213d7604383631eb93d9621d851780ca0d841d745138a2e03142894f6380be03b40384f61834a14b421e85189ebf017c076806e9ebb107421c84029eb710ec1d64f598fea1f927abc2b704e93d560eb82708b771a4c2e983eb0b753d4e3eb879f8fd21e7a146c6930bc20a34396c69b0e5a1f1c3f64f518d260fac27d4f4f8faa3d363fa87f282fb04440be4f4b891e12440154f4983ae0acc10b4f478d26122427a4f45898e116c7a146838cb61a0a584c45d08c22c227a1c3a707bd) (ReplayFast.packedGroup 6 0x1c3e3f1870e8d371fc434d47e78fde1a6a3f2c7e70d351f463f2869a8f9f1fb434d475b8fd61a6a325c7d10c951af63e7864a86bf1d6c1af400d8d7a003235cc6b900191ade35b800c8d671acc00646d381aa015c36950318646066c1508334a023015c0c980d702ae088c01881850da53fd602d90bc9fdb03f402c90109f67064c8824fb181c201048064fa18876430a7cec69321053db60428fb09eb702147d94f55809e3e727a4c0851f411c860328f5a8e2703c47b64403810e100a04ec0810139083e031820e880b021c2024409810e102210bc063042d084e03182128423018c108421580c60852138c08504e109ce042827284eb021413a46fd810a3d5213bc08504ed05060308140828701840a1407580be01d204cc0810131026e040809a827f018409f413d80c204f20bec08302f905ee041817a8303020c0c043b180ca0ec21d9c06507650eb61b483ac8def03b47b546f3808e3dca371c0631e9102ae15e905e8123024405586e31d751b2e11180db0326073403d829900b603ec0ab81850062412c36387e10d661bdc3898721001a1b2c88246e386aa3b940e68e3700f63bf414c91091b0a439c67b80d104f600dc0c4907a8db7047424387ca8d9705d48188fed04d614ec24583250ce609f43e5445381c601847fa40ab81221b8c87a9107053602ac2298e27180a33147158e1b044601e413d81cd04d61c6c83f44538336114c02d86cb188e339c72e80d7044600bc0c3815f0da7422403546cb80f60a6c19181cd04de1b2c111907c8d970a6c60990b31781114e03d829b1d5a30e472d8ce50646035c0c3802f04f61bca055c6fd1c56339c62391091ae2056c0c48ead188e088c06b805b033601ec018829b20961b1c36486cb0fc21f8c3e986db0da61cd4055808f059e1034215861508a643bc77946fd853601f437e8e27180a33140e680d7044609ec7c946fd80fa442414d819b06461bf40e6826f0e4a1f4c87d510b97aa06245e046fd80fa33946b3827b01f6062413686fd02e544260d0900180c24002883ce311d661c5e76f807b06460a940e68716a20b01ec07d818502e5440e2a1802aa1eb43d41aa471784de1c943e98716a087065c11180d7039a016c03e829b0102055c82586c70d961f843e986db0e421c2439a80ab04d606f4167827908b2388c8218e4aa203055c0c286f98df206da87dc29b0e2f1c5c02d82ef21ca3fb287cc0d7209543d604890e7834204ee030813b01c6439a876c0e3012d439e00980978102025a84ec061034204ea391c2a500f60734191826f0e461f8c3a7819b05de4272371c0910dc60d52859c0d104f6061c36c50af81ee04047fe87298e52061c0c28c988e5333640c48d4c8db301f4191826f0e521e3c36c8ffd0006023283fc29b20f141f639287d30e2e016c14d90b2a0f3036c1654f939f2609aa813c2ef21cd3ff603e819b064641f40b94f8d81d240da37cc07d0e161c1c3dc87e30e4e1be4857471ba04e1c8a371c061034204ec00986e28de741e413646e380c23e32048cffd01223aec77e8e371dca37ac14c8199039a1b8c73180db20b633dc0c382f3029a4012371c1cd01fa066403d829900b61b8c67b827b04d61c943e9871705e643b2371c29900b60bcc1108fed0e321ee43798137029241846c24091812238c47598edf1bca01ec0cd8323054a073417b90f481230a6c82d910121f238ac6f08ce700f6066c07e82f701a2024474682cd1cba061c0a6819b210a0ea683f81b6859b01147b9409181a2016c02f81c904360a1401c81ff0e361c4c3c787e10dc61af436c87310156003404882cd06ae0ea42298eeb1eb63bca87cc29b00fa073487d90f91b6943ee0e6807d00b60a6c17b910305ee073403e805b05360c8c87d826ea207331413d826b21f743ec392510185363ab47138dd719ca01f40cd832301fa09ec13687290f1e1bfc0b981870312396c87fc6bb1acd43f616785831dee093c0f850fb8fa61c5c87650f9864609bc39287d30e2e016c14d90e321db08847f650858336016c17b90849ffb3ff48768e36a1c300a401381f71f5e04b21d7c019004e0eba7fed0e11ffa3acc7568c391c4e375c87186f0a08301f4040826f0396410474146f1a1f2066c02b829b210a1bc43e98751213943e60a581471cb643de8308d669ffb43848718ffca1e314bc23e4ffd854a43c46028e311b6a035c111819d21323ff470d814720c234da878c2a500f6066c8788323039a43d613787230fc61d3c84e50f1a1e23b7a879c1a50a560712878c2a50336378462390a18446428283ec26f0dfb41f437e50ef81e211e2870d0e121da066c87190ef1d663ab461c8dd7053608d406b8151213a40ac3aac78f0ea943be0cd82a521ca43bc6288de519de05440668ffca1df0a940cd90e71bc2311c850c0d72141439e152805b033642748738feca1cb088487250ed9d763bf462e8deb0532035c111815121d70664874c2f31ff9439e38b87d30ea143961138c50a1c70bbc1788dd6a1c3389c71b8c051c6236d4152822305ee035c0a8819d1ff91d963ab876480db010c03650df8fc21bda86ecfed04ca404a83ac29901a23fb413d9074a1b703e40a28136a1b3020c0d590c6a03703e480d4071808a01c286bc44b216d43560e781f4a0b341641374f57810a3d5a869c0471ebd434615b8612a19f)) (q (ReplayFast.packedGroup 6 0x32c0688bc1208e337c1cf86bb193143260e6807d21922f0413d8f928e2f1c5c39250e78ada10bc7e750e1973a37341cf8d20a1bb1c6439f831aa19303a482390c8a1b72e7465750cd857a112406450c9839a428e03e8dd71f2609ec66f5065a146012483090651825428e851905b1825413614b904d04d5430e5ce8dbea147416c5ea839f1fca309a5cec2f31fea3ffc7f645f38be6428c5ce50bd8abe0e5a856c7810c95428e11b822d1daa3e7c74150218f0613d22f9c5f31cb6036c8518c392042036c0c9815f1bae3a0c02590ab1ace42b401a8ec3012e039c7648ed0a1671b1c36686cf0eb21c2c35f81bd08b20b3a856c05701b60a5c03e806b0d8e1b3436787590e161afc04b81bd059e039c22c8ed0a157064c0c280310da53b4e2af81f28843108404c4ec987b20f6c1e18ed31daa3b24854c4a70abe0d841cb50a5839600cc13590ab00d5428e2f98e5b01b6416c810cce5030e09ec14b807d204200147c94efd8072072c046907704d5375e03e82791df917ce14b80910be6339413d80d11bae2e7410c80e920fa359c0c48037011a1b4482b826b03963a0c84cc0452019375e67280d104f60a5c6eb8d67031200dc8104dd799ca1aec61c81a3005e034413d829705961cd4827806b02a241546eb50839ff601aa77ec1cb1f252e7611a8c3897370d9c1b286588de301ac7fd8fec8be7416c61c82350be63f9474145f3a1ee0e7e14b8279007a079e0e5826b03ce09b6388872481230244174826d00b60e7c3788efd1c623b7c5cd8b9d19de0a84191819b00f6073413787250e4e40f48298753040e0cec33590831cbe061c06786d90dba0a0c2f99089a08a1a7a841cefd039a41ec6be82a106460ba4137872520a607fc10c90e520fb03a4021900ca0f7062418746f18de20d5283ac7e720971e642904ef58532086c3a7c0d100720a1481046f184da0884048826d0de238ac1cf8ce7060e0344772819b00f60a6402d82e92096311c017874f0e2a3fc480790490d9e41ac398806b08560b3c839816508ae023c77a8ef3081a418e2958fe781e211da3a7cee519ce0c1c62381a105320ba4102906301a2066c03d829900b6056c3a78fe721f141ce0d0818920c735c482ac1010279412e0749013a0263a34823c0451ee1404e068829903920a1480981fe8de309b414c839f01220ba40e686f1198a09ec823826a8de3073414c86f1208f1c94829822103fd1c5e8298ff48de309bc135832304f633da1cfc26d20b60e7c77e87171c611a060a58fec873f416c13680910d0238ac623839f1cba40443788d70a087039c04b46f185d21f6c3788de0873f3b940cd807b05d241846b880fb073e0724814ce8d1fcb012c876474f88560e941d98eea873f41846b8803101ae088c14c805b03fe1c547f8906b08561adc1ab839f1efe3baa340c26d20b6024417486810e9e31745cf8ba11c6e398c3ed86cb1bd61bc46c2474f839a0a641748fe504463014191903104de40f43a74fe5839a0a641748ff50e2a40f41378323180a386c82187db1a6e36d4378c1011fca04f2340c2e90de231741118ff51fe21b3c83086811b091bc617490e5039a0a647fa87151fe240f4367826f064630148308d370d03056c87c4651a09609ba187c0fb0fdd0c1e1838651061d0cd6340832084db02441748e271d763ab4759832305420cd4672827b04da1c9c3a99030866b389c75d819b1d5a0a841918eb301220ba4040905b1872035c3788dd700c2415472d8335208e1d3c6b3903d0092040413781c7039600ac7419041013a039c81450559c4e066c19180e305424104825c7270ea60cd236fc0630dbd411e0c99100a07f016c86e500581b640127c9c2971f251b6615086d8a053005c870502180f240a280cc07920e93ff603c90cc9f9f016c8514f9980b64082351c68f0d453e560218f709f1f01f483947f585323e523f8c19520311fbe1508ffc84d301f413447ed80fe42a23f5c05d20a91fa634790468fcb15e47cc47e3832a436a3f0c06521911f6e0ca90988fa701e485647c7853e40fa3dec69520c51a8634786a08f771a3c7e747b987b23e3a035c05700d516f634885bc8b731a442dc45b78d2216da27cc69309f113d634984f48aab19742aa417380f605ca0ffc05b03fd09ae03e826a82eb01ec0ba417980f605e2046c07901190fbe03f83ee82ef01ec0bb420380b6080a103c05b040d080602d8200840b016c102413780b204da1f6c07f07d9023e03c808e812701e404944a18cbe128224fc65f093d127632f849c84df01f413743f180fe0fc234fc68f0d3d0c9e34a832689f71a4c27d44f78d2613da195c69506550ca634a83288937197c24d46a78d1e1a9a352c68f0d4909b603e826c8aaf19742ab45518cba15422a9c65d0aa501b6030806c8f5b1f6c3d6477d8fb61df23d0c7db0f411e6e3f487e48ecf1fa43b346b98fa61ae239ec7d30e791c463e987108dd71f4c37547598fc24292359c7e10d651d363ac874c8e5f1d64397471f8eb21c7a381c7590e051e663cd87988f171e6c3c547818f361e023bbc79b0eed1dae3cd876a8ec31e6c3b0435f8f8e0d7a3dbc7c70f6d1ebe3e387ae8ed31f1c3b4475f8f8e1d7a3d1c7c70f451ec63fa87b08f531fd43d447578eae1ef23c7c78f0f751d063c787408e7f1ee439f470b8f721c2a35bc7e30d6d) (ReplayFast.packedGroup 6 0x3146075903682773ab4713806f1d76416c672813b08a701c4741413b839641ec87f40918eda3a0a037c09100de38c409d845318a2057c0a8815b1cbe37947258d7c88a73acc74b8eb308a6032c76f829f20b63932229cedf20b633bc2298e5f02b205346be8b8b1bc9114e759829f08a63dca09dc06f1c623b7c7598091027631448728b9d1bca0d3c72f81ad215641546be4eeb80a60e4a055c1ad00c202aa09dc06f1d6604ec74bc219043a3a5c727c04500e504ee037813b1cbe3b7c0488e4f0196033c81b8cee9dcf008c7bf4e4f9d6638c45ce8de5035a397c0c981cd00f60a7c82d8cef030e114c77e8e971ee202d40768f0900e6093c78585f321ce3c122f9c3af027904ee0378eb301d204ec10c821d21323a5a09dc0e900de3b7c759829f0be604ec726ccef01a63c248698f0100763dc40228e9703cf09fc0f345f380de3b7c7598e3101d20a7c09d8cef1ee2114e02180451afa3a5c176c1891df904ee0378edf1d6638c45ce84531bc9046e01e811a80df02442f9813b00de0bb4623815f02a2056c72e8de11ae2392e0d190549c7f2e6c1cb42ed85da39740ac814d1ae22e2c6f04dfb835a04f2176cf8d19ce03a411082ed1bc2404c07482e9172b427436ac0131ee10bb60a486bb1ae101be2f9813b1c5602440378e5d05da1b5462346db805e061c36946d58532088406d90eb1bc240445ba8d7085db3974715819301b6088414c832d0db644146f081ad073e1b540c381b71dea1c243868e8d20a61cf435f82ed200a081419081c721f90bb67158e5d01b60a6411086db220a37840c98187036e1c1c805870d0d7e0b2c14482e905da38ac72e818703262e4c5ca814301ee05cc63dd101064d1b6e0c980db0dda1c140db8187073f416c673406f8be604ec1108e2b053202440d186db0196037c06880d71de6339c623808100820e7c037805f1fda17ac37a8ff103fe072474686f71dee15ac2b68ef9219a3baa36dc091034617cc09d8e2b0db631ec6fd8ce69c0f112c8834e05888e145a6fdc221188e0a648758de11c0a0884623802f00d61b1c807829921d637846fd81ff038e07247468c4703e207dc12c85a50abe1c4c77383cf1de53816009813c9bf7311c017806b0d921ba41748143221203dc6b88189023531ee09d85f31c56088436d8c7a9a170d7c35e4c7b988e047c8764b77857a3dda387c44707650de629e85ca823f01ec02d802d0092012c026806b1ae23a3477386c901f60724374870f0d6e047c1bc81ea8db704ec7158f8d19ce3dcc36ac02d008601146b88e8d01f60624142808d02361b2e37586d48bd70bcc7f68fff04090e7e02080e905e601be0378de0827717cc0e6813b04f6034403e82211f2504ee2f9839f198a08842f586cb0276057c82d8c048d97038c8308d3702b640dc60245eb8be60e7c66280910bd61b2c0ca8db520b6301436d8b758202423a36dc221039a036c03e8f9304fa0a641968d3721f21b1c80790571fea09bc17683290e862e145c187d08d97036c1108dd71c46012c03e905b180a1b2c69b901d01ce392c1ed90b307b2393c0358e4d006a0f0c71f90a91c891b2e06d829900b643e436386cd0d9e1d6438586bf012e06f416780e708b2392a2f5c39f198a386c2f982211f1a30148328fe51c450e7e2f98091073e31ec2f5814d02b232bc5c58c988bd708840e680db21462ddc5ba90db0bd62f043658c99009e3e6a2f5c22121b6073406d90a3032606cc02285eb1f361ca22f5c221039a036c851829900b6400c0db842b0e121c3482986bf20760b3c30a85eb1a160af436d860e98f70e7c2f9809120b631ec0af82230326036c83290a50092444480e80b101ce444c1ed83d9216601ac01a83c320aa37346f98dfb1c0e42a470251139f36380a828d051037144461118b9ca167036c03e829900b642ca852c22320ca064c06d807d0532016c8088d5d0096025c0738d9b2166429263dcc7b029a05645f78b8b17a931ee06d82211bae309c0258193173a2fbc63d81851f362f52887d0dd1fe9443639f871898f7088406d829900b6400c0db842b0e121c3482986bf20760b3c2f5861518f6441e35790f4a20b0bcc7f64efd84fe3bf22f9ce270be63ab2880c7430fa1429605a90a50786145c6c850fb80520e5209dc13b1c353e5e14c856b0c323e5c10050f5857a184236dc5cb0a7a15140fb439f8be6088409dc5f3039a0a5c048839f01ae04ec36d8cd904f600bc1358725209e2e3403550c186ae10ac1d58f7f1a011b6e1a7809082770e7c048813b0db62e360ad8d4d02a236fc5c5c1ad20a91b6e09d839f01ae17cc04890651cb21b6c5ce8dbf035a2e345c54e7585d2050a5c6c0e71ce60404025814305d23fd47f886cf00d600d41ec8e67218239d25c5d0651cb2012c04b46db82760e7c8328e5900962e345c580d70be6073402d829700fa02446a680fb21f200c436386c9201e415c35986e903fe40ec135826f0a760ba4339827d064a1b6c0b480970eb202cc05880e70696438673984310d5e39e209dc39f0be6024409d906102b64382877c1d503ed438606b8dd71fca3572864c4490a2d04ee7f2813aa14b035c87c806b006a362a09dd0650346073414b906121c2357487c86c7201e07fc174813aa0cb035c14b827921490e7e2f981cd00fa41941cf8cd904f603447c9439fa192))) (q (q (ReplayFast.packedGroup 6 0x398a07fc0ff00de024409d816f1c56089c08f8ce706a239740c986da823f089c71580e5023e025a0b7c13b01fe38ac5c9809100de0b0477282a50336089c17790eb06be37840b78ce7005e01ac36386c921be403c82481ff00160ddc0468175051a023a1bbc18720e639720b7c2a5044e0bbc0b7835f8392427c7fc81fe827701bc1a6813a8507193434441b788923dfa09dc06f01fe311c048813b043a06da09dc0ff188e01bc07f80911dca04ec0dbc0711d1905be3b68e8c82770bbc15281c9023743740ff40ff812201bc07f811b027605bc6628227005e2e145c1832d053e073403586c7201e415c7fa826f04d60b841948283220105be113813b0756039404082af053e403c7fa903b05e636d41bb844b088e39442b78e448277089c0db819303220abc14f81cd00fa016c09d835119b200bc03586c7201e415c7fa903b04de0ba40b7834b0d661abc1ab8e790ade0ec4736413b836e0d44072808103260abc09d806106ee2ddc2238e73078639b20dbc22706be0abc1a8847b016203cc1da81b7005e00c45ba8c98836f073414f83a504de01f402d806b0d8e1b3480787590e163fd481d82e90696438436d81b702d64304359447b855e0a7c23d86c7201e3fd417483b5035a016c03e875908560ddc243c01f02850ed614f90db0db60ed223dc06b08f600d40178cfb090e34241268ed2890f0f241ed8d011eca341a23dd09f00d600bc66f435f86a2089c157808101ca0a7c02d807d06be1b1c3ac842b06ee1bb41da845121562d9a228c0e520390ed68758dbe86ef01840d680c886bf089c072835e823703fc08d806f01220ddc71b8227198a00bc03586c7201e1c421d5c6c7213e1db471143779c6e089c07282ef1fea3fc4367835f80d600b404b411b81fe0244037811b01ca03bc1af8e63044e2e748558deb16ea36121afc6f9053e0734191826f044e0e9208dc0ff0122089c08d41b999be41ec6ae411b81fe024414f81cd00fa016c0378dcd0372066c37c8b9f1742046c67b802f00d61b1c364900f20ae41243748ff5207609bc13582e90ce60c940b4816f04fe442404786b31d3a361420683570a76047424c848706ee1af4789835f00a60e642b6855f1e41046e0cd86f9053e07348308d8501f600c403586c70d92415c374826f02d2046c7f28e9c837301bc04880ff1b9a0a7c0e6807d00b60eac1d2826f0d2a0c8c1928b9f19ee00bc03586c70d921b34807875920921ba43858ff5207610ac1748673076a36148848e63030e023c0dc840d0a3e114478f847b0c5618b4791856b1e410ed686f848a874b0a7c03e805b0e4a40f482790530dba01ac81d842b006a00bc1d28cfb0a2e34021d5c06f012203fc6e68d0b0756398c855901d1b090eae030829f039a01f402d90611b0a03ec018806b0d8e403c3ac86b3207610ac1ab83ab076a3c62685c29f039a01f402d832304de1c9481e876d209e414c36e909f00d640ec2158035074a3a7c28b8ea0891703ec0c486b302ea023c08e853b0756122c1bb8d0a9b9b0a7c0e68ec91bd60c8c1378725209e427c0358dcd005e3b0a764c29f21d53b0e3b68cae81ff01bc1a680fe9d77416c6624eb386a2386a725c6ed200d3796008900c96d314f42b04b67a20a348236cc5fd0b9105de10e8e588277064c0cc8dbe81ff024403780ff1c6e301414f81cd20b633140388e2304fe087413582ef0e2d03fe048829f039a01bc09d8e4b0df23a5c6f28b6716d2317419187ef0db209bc07f82830e4e40543e8902102ed379614f8efd1d660a7c77e80711bca396274bc089053e07340c387291826398c021832304de1c9481190851b7e42bc0924e4b853e073472f8e9718ba0c8c83d8e4b04dd3a5e14f8efd1d2e3ace0388e9c9d5b0ac431482de9d2f0a7c0e683230fde41ec84a826f01ee1c948298e4d213a01c41748d5d1fea086483e4e5f81120a7c0e681890e46317488581eb864609bc0f587268e471c8c6c2804320fa08645ce8f9b1bd53936690907d0432438c7fa4e4b8e4e2f540f5c75303d51c461778ff4827704ec04846f98336064c73146d3a0b6025c6098049030a2f5209dc06f053e073409d865199ee113e191819b05de194209dc76d20b6309c62e821d204d02460378e271d5a04ec61c809119ca1be47268e5b03261c4415780cd005e015c03d86d3036e0864383870b047608c4824900b1daa3a0c046808f089e1b8415182611dae3ecc3148d6705be392c0798ed0889f1034215844f1da203cc31684789c9b01bc1a886f88e23061c1a88e5a8df304ec61c809119ca03347568e271d760a8419187111c621be472d4e4b809e0f3c7648ec29c630d4c03747118122389c672806f030e0d4c72d41eba0620ba488490e2812304ec61c809100de1db41188e82812301bc09d8c391c4e07ac72d87111c6200cc0484e3183261b4a1bac3230542437c82b8375001609ba388c0e5030a40746b343758646066c0b941eb80de04ec7568e2708a630e43b68e8301ca0a8419190f720821c943888033039603ec7c781eb06ea025c0268ec29bcb0a8419186f888a70d4475d413b9c4e3ab409d8e5b20b633940378453019e061c0c9803904fe023436b870b036d2dde15781b1218d09b60d88b7683d3072c135826d03d135f687190308df3064c37c413b80de0d4409d41e7806e079a677c5ff0191) (ReplayFast.packedGroup 6 0x373462b82271d6d373611b8221046a30fa6dfc5d718b91fce3f987d49b6b10442078c949b0b18846bec6c30fb9054e64e8153190935c683684f69acf03c40718c9a9abb0a6414e8d689a6f09ec69b4d4d87b20f3c6fb4d37811a41dc8404d0b833203f40b94d098f321f9a683c085056a0322680c0f901fa321a67dc05300551c6e14b82cb0e36420267bc297039609e41354ce7818e02d4672c211002a403266fc61b059d33660d38109028531de156824505bd167607280988b2f165c2ce89c30b262ac22cec59d0b1e26ea2cbcac31382165c5574c5d8a6a154a628c7a90f39311e3cc87fc8a7719e429d412f820605ea094c12f002604a2613c6530ac1304e24684a8980b0adc7a4439b8f421ed21c8c391002e0e6a5f7c36307252e862d1868c973f12342554b9d8ee21e7c2a8864709352e4e24684ae971b12341c484ae97171d9c3c94b8584aa14f415d861297070b643184b758e5a0a425b3c2d90c691ca61fe85028e4f0e242b3472388da14c238bc49d0df31ddc3f346e98a7a171236dc7930a411b4e058817a8da3150401546c98baa16f235ec5410a7e00aa35bc1a902f51ace30280c88ca30dcc211456b8f6e1f3a2a7c10f02f514ee2d1868889170ad47a4447b8b4a114e29e8562889f41c43414421887a11cc06443b58a6e16f21d5c48509f50e8604080e301910e7e00981f086db1ebc35e4357809a026219dc32306750c3e203840b06c610a2176c1a501e24312146c6ed0da107ae0c5808c83d30ac4315843f0c1d079e0d381b9821205ea0bec4ff02f905de126909682df0bc409b411f81d6011c08f413b8cb20754015853f03ed034e2af83948123040c0cf817a80df09e40e5904c80db01bc036809101a6311c1a9815f1cb9034e07583531cba05647ca8d70813f01ec02d82a503363fca048c06d00de02440dc809f01aa03340698e1b06ae054409d8dbf1716398a069c0d3198a41840ad8d3681a707a4830813b0519027e0dc80cb013e034c6028e1b019e40dc66240d3813e06e4048806d00de034c0b7839f182505be0dc80cb1f29034e14f836d00e2032c03a8f71043201040bb81eb019e05ba04fc09f01a61aec60240d38742027e048829f00de027c6028d3700e2079a04fc1b901960244037809f06a20a7c17680711efa010403a8219061d027e0378351037201bc048809f01a60a7c17680710756337c10e830e8757024482d82ec8743024403783510d760bb20dcc06d037238c41d0815f1c350e8671881b900da0e840368091037238c40af813b1cc50e962a291028743057c5c6435782b6057c6a6413b844e04ea0f4c351053e07a40ad8d848373024403681b906ae3014609836d073f0bb40a68b8b17dd0dde17b903086db304c0ac8bd486af01bc075809100da3e541ab413b853e04ea1abc3571c36056469b435780e203ac14f90370e5207ac77e8d5d02b239620f5cc9902b233620dcc06f01220a7c0e681b90d7607ac60242ed853e07341d541eb86a207ac62e41b980de01b40dc8bd502ba31dc07790f2837301bc048829f00e206e469b81e79c4608740f38eba837301bc048807106ae0d4414f830f074a06e467b82ed1d3906e60e6821d03710d5e0779036813f03bc14f8c751b3601c4753821d03ce341c3798041013d02460368091187238c40af8e5a82370db41b58658812301bc0758f95012103fe03e82a106464162048c06d1ace02440ac8e5a812301bc0388e831ace389c0e58c5119ca41ec229406d80de024407f80a100da0d5c62380d5019a3974673902906a2087c0e48ee505de046a1acc2f7210a3ffc0ff435780da03fc7188e5d019e0e7a04fc423013101b607f806f00da035404f83531c35027e07f806d019a0354050809100de027c66c81e9051b0d4467b41e9844e04ea04fc0ff0196407407f806d012201bc0f48227055e020406c80d5039a027c05080cb00b60d446a68e7301f600c486181ad01561f8473c8e6d0ade40ec38a86b706b2399c026842083d303fc03680d901aa02440e6809f0142016c0378e311cc63534739832301f600c4137872520a61ae43b683571cb2087c81d83a10e4239b2036c0ff012201bc0368c0503d238dc82d8cc5019e3aca0f4c0711c460bbc10e910e80db01bc1a6806c82df33640f38e58823f0944806406d81fe024408f816f03d20ddc0368bc1019e304a0f4c11f0122073407f80a1075601240658f7080db073405080cb064609bc392872720a61d4c388821900da35f20b7c28d023e01bc04881cd01fe02840b781e90757113c62e41e9814241f4038821904a20eac67b8e9d1e42034c01c827f03d23c7c2a790d31e250eae83e8219022a0734191909504de1c948298e4d1fea0ba4884416f822a1c8c0b7428d823e045404881cd01fe0284037828d1d2e1944037809101fe047c05080cb022a1b4c146ce5f0e462f040b7c28d02dd0dde67b80cf1cc505de6a680cf1931047e04881cd00de03fc050811f02ee416c038830f074a03ec3f7821d1d390c3e09d8d8519ee079c74e413b839a04ea0bbcc5d061e2f5208fc11f06ee1ca43b683a5030a05da1d2c21d1ab90dde08f8219039a397c1468bc119ee01cc10e804503710a3610c876d1f620874613411f851a073409d811e851b05bc72f905b204e33da0b7c1cd18ba04ee19182ef0e2e09ba08fcd85030a)) (q (ReplayFast.packedGroup 6 0x34740ad8bea84c7045c24380bb016e098c278816d1106007c00884e3024e14ac3ff4263822e121c131885b04ca120440c868b09c613cc40a4819810e02147824815890e020400f8011024e206444b888f102a022c08c81351909206624380b9016e141c1a5852b19a51206043808311463adc281889d0902387c40c4263866221e413180870106141c281889f0902387c40f48799d6e138c7b78e9684c70cb408b8e970cee098c295868a90b7045c1708487017202dc04283270e8e1dcc424834b0cee141c34584e3112e205442bc1191d75212675582f31bb901b60368874807f01b401f88748f9719cc29c87ca907f0b841988c7a904f07942ab47ff8106020478c8ea705e636a468947e988ba187a1adc35b1962103c655435b8822104c6fa403f817602dc01f851484c7007c008812519a5045e05c8021042d00fe0068695010e020c75b81170d121a2c25e850309020d6c01f8849108a210c131865f1d660e6622f9074807f1a24345835b017602b40438081004600440428477072600fc4148899111a022c22d8ce919fa09941be8f12807f0d6c25e865f1e161a543f38777007e126a1adc0870102008c0088edf017602b404380810b4639ca131c0bb0172008c0088021108a210c42885a30b52212c1cc820f106221347bf838103fa0e9c7604117817602dc03bc6770a3500fe1bd885a801b01b441f87e910fe215c43d8eb710f21a54440865f0fce1ddc3ff8087010201dc04184bf0906221c0d9849b093a00fc08a8827036a045c0c5818519a2331418f826306b61d0400648879a12148a42bc4f11df91fa60368887107e121c05d80b70fd213c442b84e311071a2c33b851c90af21e4413816d015a007c00880831022049c7b88119178e054468947e9904e02ec05b8087003e0044042808310f63adc28385030c9e194c3458e2b024e172c6a2406d90ae121c41e806d1d6e209443082e10cb61a5405c80810042020c0b688830d362e043a688a5065209ec13f82ef05e236b46d587e91b61220e24c8087010217842ef88911dee109c1c48ef88fd308fc107406d907a121c412806d04ca1754170865b0102007c008808518f62e041788ca70312049c68c406d9cb6218c41e8487104a196c34a808701020214041806d113a0de4279889b111a177c045869b0e9a22940b688970a0e39b444f406d907a121c412865b0d2a0204041806d1156224c2f0808b0d361d344528e830a0e22c444187e8915719a432d8ed1115e351c3cd87d709ae1a0c2c78ee5115501b641e8487104a13cc03648a585c2328c178832880db0b84334865b0d2a02e40438081010a008404185c90b96178c32985330a063c7c10b806d0bc2022c78c85fd0fa205b474b88a711433d3435344f3810e02141bc80810046004476f406d85c2196c34a8081010601b44498e831a8e022c651869b05e239e2036c6690cb602e40438081010a008404183790b9614cc10b806d1e3e1784045875b0f963c643d084f3112e2294450858f0702154278fc891111a1f2c242888e9e33328c1798cb88c97192c3bb849a9cb7396c4124f13913a0de444d4f0b8bc22242784c16d1f39396e72d885f1d6e147c77e4f058c9a172a780ceb71dfb02ec05b85149df3226c4558eb70baa0994450816d17013bde043808506f22192779c395095d396e41e84871cb6135432d869510ae219433485df0f361f5c341857d10d1396e32d86951cb61a6c3a68857010a147c32d80b7015a020477282e104ca31ec19582f1194e061c0e28db89dcb021c042837910d9396e043808506f2396a76fc397084d3ace04380850bba174c4258379109d334e6688cd306463aca76bc78f20d53b4e6a0818719153ace04080831d66334a6d4c18b1b513b4604380811d9311b42124e138a6e154a6a2ccd104ca02e405b88a30a0e0d2c4418cd299a302147098cd1030e06246a24cd19c2602040428c8f030a334270ec081010a020c0b6808b1c3a32f413c8cba9d073a0c4164891810e02142ea85df112113d61f584f49d6f021c0418eb69d872094406811910bd3aee24184c50939387e33a8135098a046425b8fbf093938760408085010632dc70e827b1c3d3ade24685029d673a9c17b8d131b52062c6514ea78102020c7088d2b031632e2750c7cf0d86187a5c0c695010a020c1958b8122011d263db87488f8b1f143e74e9f8f9e1e8c2a84e13810202140418cbb1c26062c6964e9d8f6e16e2441c883066222c274bc8a7066221ea2b5c56b0b713a3682286a69123224c1bc88909d0705b44514e5b907a17544364e15810e021436c4d479a8e22bc2ed884e9a8f173c2ea885098f71a5463d4cd38102020c65fccbf1cb6351c0c48cd2997f32fc70a4e798e9a0ca2440c087010a17542ef8881110539ce23e84249cdb0cc43f4488186f22202362c6c50939399e36187ce9cc71be424d4e5f8d261e6a72ec5fd0c6534c632d86830fae1e7c3cd86430aa5121e05b8486997f34c40c58cbe9cb706140c38c929cb30acc0eb82109ca33fec09b49d9855a073c11f8210939b27641be89cc9c9b18fc32384b49c8b1a3c2ea85f10f361fdc7114c7b8baa099463d41dd83ba077c32c4e378f0a1e4c2914e31839e090c1084e2b8a56146a711c66b0d4d386e0778df7834a03226f5c44907653786316843b08f137361558f4898af) (q (ReplayFast.packedGroup 6 0x12061be848099bf037c66f433b85420cea1acc2a506b13e5e1128f969d7f0a6485047f581ae1fd272dc44d1cb538661e48e189d773aec75f48218ba220826f0c0f31bc138ae0d28e2a82ef03cc0bb41eb806e07aa0b7c19d02dd09a615082688fdb10cc3f647eb85461faa0fac05303e9400e0d59002830706ac0c14f19806e3c6284ac1a102791f1e0d687c698ef03ac63b4dbf8af636fa774c2bb042d1f8e02c87e28fa703343e94eb38bc23aca0bec1ab02f91bf615986fc98933bb477483bd1891421e02581f6880f101c202848d21030d8c257507f88960adc064507d89c61a2a83dc6670d0541de1a085f6a0e71f04310506d8b0207942ef8c5ca0cb0ab410a5059839e084a82bc5d70aa1414632b830c9fc708fc7f1504b81ce026a820c27920fd40ee0e4821d03fd40de22581b10d5e1462163c1cd058d40a66558bf302922f62810c6710cce19b45af415d82ba2f125a5c5910b0a166c5a54e5b87863c823f2ce5b0fc93aae72d8c7f0f72320272dceab1cb50ea60a680fd030e033c1d4501383920a940ff41f5849a157c0e881f4a02306ac0974f4f8cc63d3c34f4f6d83ae3db274ac2a505de3e626a2cd4504463a52803c0e900e9392e0cc814b1c961a02802c15f01aa01aa1d4c195075205ba801c4430a0214627fcc54307f617127f9c95712c207944b9460d839e085a305c60b018e18327dbc64d0ca6091c0ec8fb3855a08427c9c04d012d3e3e5ec81511a493e3626284cb09a22c7a7c4c0471ee1224e07588929efb17742a848838ade220a7bbc48509353a0e0e48e829a1334242934f238a5213c428a41838a02060a790cf21079e0f5479b4f219e520f6c7964f1f833a334a74ac21f1d293c660c580cf011d1bee08e86eb0df53c4e2b08f058ca612ba77ec3b717e138661e08e189df30bdc3ed46c18296414403544658d82119277bc5e90ae13b966ee83de9dbf421c84f4ebf9d7e3cac1ee8f2c9d7f0f4c1ea8f3a9d770ef41e483c71e653aae1e383c307923d02753c1cd1f9d3a5e14f903a86bf087c1af4e8384362242343c6770d0d39e60a78195037931d663a8413178539b672685709cb7396c1ec83db1e75396e79a83dd1e6d387e2af8bca9c330eec6334def8a6e17442a94ddd8ec21f7a6c4c7630e2934de29a855099a70a948584cc3803a003c85e46cb83161b2a5fccbf91c32062466b4bf9831606146614bf78cc61a7a5e4c3fd0b892ed62b785fa97672ecc5e48bb1030e2f1a5d9cbb3176a06245fc4bb3831606145d946cb811e1b2c08e4be98f3e1dea5f1c37f114b120c4528fd497a319dc3444837906e202a413c5df104d22a603288a9115b0f0c1e78d889153019402f889797a60edc5e8488580c2017c6694837906e226443ec0c1017a146a41bcd37112e01940308ddd106e0f0c1e7815b02a2347c2538df0906f02f4057806300c2017c41b8be3029a0714607483780ee225c43e8461106e22142d488aa906f04d406080bd00ca018402f8bed0a360bbc1898be90d5e2fdc2b788370b5222b243ec06500c2017c43e813517da0e9c4544ddd89ce34da6d5c5d7110d01de03b86889b53120c24d4d459d0208bc7584c558436087c62a4077818202f403b4d37818202f403b868a9a3b05545f04897818202f444b851a99a732ac66981591a2b05345e24cd380c232ac02f8cd197c205245e44cc58032003c0934cab82be056c0a88d14980b0d2c1aa4bef91363f525cecfcb1703412c3fe49e98cf21a2245bc89b1f6d22be0a581571a45208e411880a914b3efc24d4897915e19dc34480c1015e019403180610b5211f445288b11d9637f41798897101d229606080af08fa02f40e288a491630e9c40b48af913222ae42a880b062620ca452c06100be22945f8814d182922960af81511b81228e1d38ece913f1d7c3bf489d8ce242b47ea489b8ef21e4244cc06300c2225e1a083069127094403a489185323f3a447c15121d122360e48883854e0802440c04700e521fe7c48f7e8f8f0ae44f4472b816a02cc3578612883f107c36bc363080517de33d86b085930c8c13d85f702e6000c00582c88bef1bfc80a90930dae09a4002808c85930a5c69b42c7853e081a161c051072909ae02e856f00fe16d40e6826b1f9e08043e3871d058e1d5c2fb426b858609ac395903d0eae1b7416485f685870b141618ed70bed21ee1c7804f0acd21e622285bf06e210123c5c74b0f1613da3c4c7b70f112176187842490b723f44b98119150d208e411811910b92136030813d003e0322424c06304220084064482d91ba022c45b482b8fae1e7c2a848298cca1a0a40cc5dd103120861bf881f8a6e154240cc37d0b2a154240ac1a31a0d2026331868290070dfc5ce47ff8a7a0de460285c48ed30ff421344818afe14d42ee8551082e1dac3d242638ac615840298bee822f178404587cf0ed2106a036c04d013900fe2a485ac801b2164006803f00da045c13187ff0d162064240884e8fff208427188451012121e2418e1e890316cc24380bb017202dc33b884d0c260d2c42985f1066237bc1798ebe84c7045c24380b9016e02141318481105a09943ff868b0cee0d2c417833110911ffe056801f00220214271812710063dc409a8d1902b62f92240c0ad010e008c00f8011010a0de440c882b0d16138c414812710063dc41cb813506fe) (ReplayFast.packedGroup 6 0x4816257864f0cae12447a581cf1bf70c346fd830895a7137456951cb8162472a8fcc2b9042146368c685029e0f0af43094a49a3f22922781c53d0dd2172c0e891f698a7314c78183bd1e0d480e1dd8c70963b12242418b1ca3e318d48f88630a40309dc8fb86e8a3ff0c348fec10d0cb11be632f86f8a3f729bc1328abea3f32d8c1328afca3ef172c3008270a11b14f42e5908d0ac547be17191eea3eb18cc8f9c0b3016a184a8e1d1c31fa947c621f8476a3df0b9401551ed887a11da8f5c2bb042147a622d8526a3cf12247ea51e18b1226f256cc65706112b5e56c8ad6a06f11747a14c57a06e478211bcc57047608dc1148c30a3cb19e48f14105820a041c32c51e385ca0c228f0c1af060d477e0e680fea3bb176422751db8982476a1f9c425061e0fcc7c151db899e24d25f5cdf517d60f0c6f8508783a2421a232c42d08c947662c88ac2a3af14dc2db51d584b2411c12a51d38cce113a6c2c5e71b0a20227dac4891f6947460348c2aa39f179486e51cd86fa29ca8d0d1a10fa146e68dc82929ae319b42448d710d3d472e05a851c8c4315ec2f286209ea311bc23380c88f131e247a8514ba296294a8e4c115095541be0d9906ea38f16dc3c484f8a38b0e0c25746498c9213da3dbc7b71389446618b89029c27174470944b7891212da522c5df0ba22912310c5df0cba1e6c3e891190f821ec431082792375444688891ba9ea7037c30d829d1eb1384e3418f531c25470e3bc87d4896f19d409a84b69143122425bc4b709ed1efe45087bea38319b42448d711f9546fe09a84cf074e37fa8dec7610f4946ee29b85b8a3731cbc3d351b783ca232274ec7cf0a6e3a723c3c1fd0ae512de3c384b6892f00a424b51b58afe317251ccb8b082d1dae3b58a38a367046c7bf4557a1fa155a8d8c561235f014c0f851ad816a146a8d5c0c508ed46a60638514a34f043409f51a5a33a148245bc8b70a41468e16286208ca30f9432851a18f0613da7e6c4d31f9a3e928cfc4e70d1946763cc87c8a3371ea43df5135a26a140a8ccc68f0d222d8a8cbc443080945de1bd8fa4960311342904a27960217842e98a2696032c042ea8a14a24b44948bb89faa32b00540148392a32716940f78568a323176c227518f8a8207b42b34ad989a62b62569c4d715a54636221851a9ce7020404380ad017639ca7c6c4831cc512fe8c684bf09923e3449a518d8982133458f518b88e21092883c13d060d3e768838f9ca31314e42f285b8a30f1a4c3488a98a30b19a489e51838cd2113a8c0c59b0b0a2ae28bfc32d06a945f60d9917b85820d528bcc59b157945de2f08a7aa2eb02d428a5081a102109a8b9c38922e30d8c202516f8bce2fda50eca1d0ba617542e78a1e96332c642ea85cf148d45b62648b8117ed3ce622e8f38a2d713742cd90b2a2d30dc42b04b1996c2176c5224a43874e3bda50eca1d163217845215167836a221a50ec5d90bb628728b2c4b50f0f1df43c351638cca113a256c4bd09594246848862ea2c30394319515f88b614828aec4bd089f196c227515b87ae0f441e28f288587123416151598b4a15a28abc54103da158a161c4a9173e0d8c161515585de1ed43d68572a2a712340299151809e12ba866d0cd04e53e9e7d38808a29f177c3cd514d8af22f421d5c3810755452e18b88fca19b15048664a0f8be219ac34f48ef941e04d447751498232241a890d1210f49451e2d18bd0a28b1f743d78570a28707f41d38eb0a28317442ea89f6a27f2ac42bf8ab8a27b199452a513b8a7217c486e5139a12244a2368c5690ac60e34368508ba11618d289bc5a50c69424684886349d571e643c087770cda120c75551358c9e1a22731c65f1cc544ce16c8632a26319e4893512f85b60b4c064501fa03e2802896c5a917a144ae025809ca253168c31751278b521a223b5c5d10ed544962ea85d313dd2c3622280c8947328e42ef85dd143928e651c85e116191dae2ea85d31435106604587e70ed61062891c3930acd44863bb84a0a23f0dc42a34d539a7e354c0c38ca0a1c710e4871511d88b6120288dc43908091be637c84a088830e046d4436986d2110420251198d2214dc2e891179f0a154a88ac4cd0d05444e483831714b942062058439085134260da8d088a47021c0158125210111fe291847f0d0544463da87a1103d443e32d865d1561442e063840aa20f1e1436d5103804e005c09547b78632241a1dac7b70ba20ed287fc7b10f7d127e24f90fd8eee1e9227dc78909f543e61b883630ac143de2c18828a1d7166c34150e986e615827e2c0f108f936fe33585e90d3d2cae6df8621043615ca591cb2b0bd22c8a7e1c1351f892c962f385f116493aae24d84b5076e14823f2c7e51d550eae2428fc30755439e18a8a509f873f0c24d50e588d2438e2228632a1c326c418a8a4aa1bf179459450dd874e15c286dc5a30ac543360e88566a1870dfc7d250c18bce1a8285ec65b0cbe2a3a711c5e91c4542ce347879b0fae2022858c5cf16a542be18a88f0a15b06cc1aa50ab96c2175c5a850a98cc619a452e50a58d2a1a4453550a3957e42864df831514ad427634786911581426684c8aad0b9e2aba84cc5d70ba22af2360c0d50d8109ae14b826a85930a6c16440d380a6034a07fc19b01fd406602d90189c9703547254ef78cd63bda447c227111d))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac6b446cb853a3fa466f4545839609e438d430f9922322c6eb8c8e851b23bc0458ad1026a24ba135c0f91a2504860138394800f06cc7c480ed0a62011c039821901c2129c2518e0501d602c4059851f09320d544a7800702421abc365834b05ca044a090c633024206540a681bd0e1a1afc135828d1922326c66f8ca0851b061445a426b998e32f466f8cca824332c46518c85195232d40c281590c362302003c499008e3e2407680e101d606cc2988e050946129c0398219129e0d5405a80b10166017c28f828d05d20d2c28386ad0d5e18cc003826b04e2151436b830f1a42062c01b812102b206fa090c7090dd60482187c059032a344c68b80790366061c6a98d2f1a7234b421890be84d706cc28f8499038e07640ee830f032a344c2a286d71a2e061c6a98d2b1a5e34e46968d351c4e10c41354545884a15141f94d17829a22d2689c195028a062c01b8f0303790c3e03c8d12800f01e40d9835501ee002c68b81d903aa001a146c0790932011c7c480ed01c203ac0d985311c0a128c25380730432253c1aa84e300be0c3c07b800b0d9618cc68b828d0dfa0744003c0071a2749d46894007800e01e469e4d17815a148c015850323961ab41a082e717350a3600380f700f2011c039821901d603b4056805f00520a34356923703b2345c69ec19501f203f46978d391a7e34a421882851ea50a360058219016a02c405991cb0696140c1048545080e45cc20685ab1a2e0a3407e8d2b1a5e34fc6968d3d04f63e5a68bc00b000601e4689818b01f636bc6d890191b591b2e07580ed016202cc056804700be1abc8e5834b0a060d8c67591ef041243441868e070c9a1b2a187c499008e3e2407680e101d606cc2988e050946129c039894f06aa02d405880b3015a017c79c8363061e1abc1a591ef022633ac10490d11e0e381c2df86cb8c6a3e7c0f0430f9f1203b407080eb036614c425184a70932011c70280730432253c79c807906aa02d402f851f0c660c3c7ad86fd038e0774356927b0d96344e6918d1f1a36344c6938d17085e35740c9856f1f9d0c3e10c851f09321514187850724f601e43658d231a3e346c6898d191a4e01742178193217f09ec7a946cb82b21b2a2a2c5c70caa151408985229e7306cc1aa80b30a3e109428191cb0d5e0d0431981df24f634840c58966929f06cc1aa80b10166147c0bf817b0a0e1404012802701ee0d2c2128271072a0ba41bc91f30c66253c93d8f38a05f065485f4f399e720564690cd231a42346c68c8d270822186c13d8a1e9e731b2c6918d211a3240bc69346cb8d96062c46088c51e7222f24a7d27b196232146578ca9194e32d430d81590b6a253a93dc195029a42fe85f8136a4f301f414b82791fd53ae6281851c9c4f0bcc7134e6185e63ae26c1c0ed00e933d67308d8324ea33d293bc1d70566083a93ac159031622d236ac141027e02c436a52739f6e27642b34565a4c2140c2b2927186c6465a937c101027d49b615d8214a4d70aec306526980a607da933c58f0bae499632e8d310c7e18f488b52638cca17c434f52618ca6140c1b89196a21b110c201431d85de48e4886831ca4bf15848fb841d15ad0db61b68570a4bb438c2ff85c4a4b717fc2e35259867e0d5292bc7af0ff53b967728682a4ab0b642d28630970b0b642d286350c62158c21f8b84a4a7014c6754e9d8cba3a72684c6951a1149460ec8212a18b03b402f81b12189493e07485308fc7021415980c883bf09d413881df0b890a3678c828d0fc549360ab814b1a35492e29e85c6a49317f431852478bfa171a922c1fd0aed490e3b8875c90fb21f4921889910a9490e4058317106e21c275cc2f11d7149061de8f30a47f31442ba46c58d8a1a0a595c5350bae1fdc3fc87fb0f3e1eb43618b2aa47b3c142b3523b83620d2a868c5c3089600a417181df081613f432c86a921a1475e0ee827299bf0a7466f433b83360cea75fc2f31d7d46ee2e891d6a19f17448dd481f8ba2207a0f5c0cf03d52bce3478af2a12b040484a47cb8d221f2a81fc693219d36ae32e8daa8e73016439c426784ce40fa365c0370d9548e61779012a46f01147e8514f8cba453a093cfa3024d48d633384d10d05417e7dd86328d6703c482f46038c061aca8eec58323b948ce1588e1aa4630d141a180c88fe71fcc404522f91ee0c644da52038102021c2134ebb9d7631a49018c80a45b0eb43908422a45702dc28d5229857618c2913c3890ac1464e1c69192a44b14fc1c38560a44733ac28142c981a20b22910c5690ac614fc1c94be782ae05145f3423f860e08fc2b18cf18caa19341854ad78a7a098c6784ad395a62b5a891c54122454846300921b0c65483602781f09fef01a41f04f039fee0472770c69514e12bce349869515e53a3e1c3848f095d33c6781920c99d7021c9084ce199c23b84678827f1d3133866708279050a33aa670cce104f63a3a90fc43d0a351b265388abb1582280429c82650d9127962d0858913c948761558274a4370aac15885c6a4330aac138521784ca0c9a8d5c0b1235548568f991f0a11b14f42b1908d00a615828d8c1d104ed074e32a81d32361484e1898a5a9f1f3e3c0ad814917e50e7e012839ea4230d8c015520f881214fc1b18566a41b1ba429e91f7224700540149122a41747ec4ff520986de100a903c10d0285) (ReplayFast.packedGroup 6 0xde52981e513d5002e019894e800f033c0038037094e023c0058163829a057c0b18bf28017002c45a4131804a3d6a091c0250249024e29e8092811f023c01b4093a436431a047c10100a20492046c1dd04e100de0468159019e002c04680370932147c0df87090dd6048a046c00b011a057c45a408d819e001c005808f0a3e02340988bc4811b2f5c7028bd307822f6c217805d019e01e40f3908f11220094009802701ee064c0dd87070e0a402c824875902e605f4049808d081a00e470f839482fb0a5413088008263033c003800b1c0a2f4c1d388bd026207aa0b0c4430dad023e0be8f65019e001c00580790a3e122c0c981bb0e121c1c3829049065e2f4c017808f011a103402b81930a5210f45e384ab173e365468f920902c203f46c888b907d20f9c35c8759038e097c14a82711add0cbe0678007065e14a45e38bde865f0cbc06780070916064c067800b0a3e06ec3839049005e023c206808d078e1c343c78007036614a421e81b1178e12ac5cf8d2520520d3428e92090d8222e46c0869d0d5e367416283a3074e0fac2fa8da4865f0174067800b0a3e001c245819303761c1c805870500f22f1c2948b9f1eba2f7c1e38d871b3a34942198d0b1c960cbc3ac4bdf97b212cc5e24bc78a5206bc2558b17892204f2245cf65178d002e0c3818b0016122c58b417d8a5205f25eac3670729122e00580cf000e2f54253834d00a2147c7cd848a915f157c93445ef83ba3d6a245d011087a01440c380cf0bde04940128f5b091600bc4578e331c5a08d413d829700d62b4684d82ca915f009c2f783c715a23dfc4574ad1805e033c73c8709209e01ac10c839f1eca2b42245c5ef1802122c46d45ef8bde30240a58db697ab002c067800717aa129c028851f1eca04948088187019e03dc08088af032a05340de8bdf0e1238d45f3d02302dd2f7e0ca8187019e06f43849023096605bc71d4bd58016062c0c38b17819e001c7b28b17178f2f1c69a83c70a5234ea58bcb1702fb05f42554b178a52002a568cc031c4238bc017894f845e01aa457cbdf1b6e0f1c6d947d38e1606f230bc32d2159122e13d828517fe122c5fd45ef82c2053c5ef44f98162031423c428d887245c2005c0cf000e06cc29884e3094e002c0c58e05030e022444881ab02fe14042128617125a022c476426b8786347a005c0cf000e062c0d98531094e38140c3800b1122062c044851f0356079c0bf817b0a0e140407b842504d62f4c5eb8bd508220e9c58b426b8316033c27c8d2304d60ba414644f98786347c6c8814b082224ba090c01302410a2e17083288017002c2f1828a8017033c0d985311c0a12f427c81871e9e2fdc2c485a10fee002c3a287bd11e50a2e0d98531097a17bc27c866305161f5c34185790c5e240a145c18b036614c425385ef09f21a3c32d81870f0a1e6c14588da89f3033c003818b036614c425381870c2d0a2e044808b0bbe175414584f907121f4c3178a7c89f329dc556842507fa0f9427c8a948fa70e242af855914f634a42e281ab0a0205fa30bc15f03d6079c5e345ef836614c425384bd019e001c2cd865b0316033c03c87f31e9e42cc0cb85ef0bda185c2ed85d917ae1f4c02b9038900309c45e6426b915e40bc691400b801602240d98531094e001c28f8975030e062c135834d1002079c65f8bc7032e00bc802815f216920060f58801205e03dc44888c1835605ea448cd351a720f0c5e34801978a347c1e18d2284d734bc0d581e702f609ac68d80f7205d1f1e0d781408e6705640f5426ba49a2f9c5e7400b84d606cc29884a7000e002c4b3818b11e207ae0d98cab1a29002e0d982c106aa06c4003808901ea14c425384a30a3e0cf41a08733129e07ac0c98187100209b40648891088610940ef85c90016014c460802912ba07b41ca400b8932002c1808b9b0f8e1962448c49905f60b8c460800a9003221440041eb836614c4160835503620d044a78089094e128c00380f5067a1ccc0bd889105f60b8c7ad81ea929f02ec477ceb70a3922460d98531094e23bc1608355067a06c4003808901ea224406448ef910a205a448c1b305820d540d880890a62129c251800701ea0cf4399817b0182110c22581df0b92224432c830103d52306029802b070e49a2448c64d06ce0c343e3c1d900560e3c2a34733803e006417280c9022614140bf426b8366001c04482c101ea14c4253806103ce06bc8478141003e09ac38d917d04da0cf4064844303be07aa38dc2ff06a909ae0d981af0282423c07b801f000e022407a851f0326061c0dd8707201605d4278871b20ee09ac3e383548e370184136835484d706bc83b851d08860d54085802700260094181842523fe0e54135855904ae2572003c1b3008e3e2405880ed01d614c42518073000e079c36a813d05ca0094013835506820c0c17f91cb23fe140c13582550ab20e541fe911e83d71c6c14b81ea8e3749d469641eb84f60b2c39a873320a6412474b81eb1a55157603e807b197509ae2ae926880171c6c02d8299001609ac4488d9884d7062c1358ef51ba522466d08d63085e3ff2005c29900b601e4460856f086e22443658ffd0016373c6898d5e91830a6402d88c1031609ac77a8dca9183356c6c984311ff91c6e38d88c11aca09ac6ea48c1853a01e402e84371ffa1b2c742471b9bb2)) (q (ReplayFast.packedGroup 6 0xc603b862f0bfe422c31a870f00621a3401e80fb1c36026407e83c90782305407c81ab180e04742538bd7028a06141d388bc823b18bc3878031013203f41e083c901f206ac60381b118be01dc2ff908b0c6a1a3401e80fb1c36305446c8c3b0ada0a94114814d0bd503e6845862f0bfe1a3401e80fb00ee032434380f881330474387803101320f241e08bf081330474387803101320f0c5fa411d8c5e1a3401e80fb0bfe422c03b8687035e03e406440fd80ee18bc31a870f00621a3401e80fb01320f0c07e8c6105ba09b207ec2f100ee18bc2ff908b0c6a1c3c018868d007a03ec70d8099078630640ca80dd085e1a2433c814d1f7606ac605807b01fa1ce415082a518961b8c61f409998fe18bc346803d01f617fc03b86870d12193c04c80b101f3472c07c851a813318bc2ff908b0c6a386c73e815f01aa3dec13681af03563c947058e5301320bc407e902f0a3e0d5c3948512807b1c3c018803d1c32010479883bd18fd01061e183b718d500f631a862f0e1e00c42ff807701d63dc431a80eb211618bc00880411c363dec13681af035600f404c83b71bf23c5c67f8e6b0752390a04cce531e4a382c73e83a91a1d00f61dd83c11e2a37d47348e41075233f2018c03100ee18bc2ff908b0c6a00f43f28c731e4203ec70d8e711e6e1ee42f186870132032416d811d11b23b3c0af822711990476271851a81f700440118d2502d60e5a04cc031007a31cc79080b1035e06c40d281ab1c0239247388f1d07523e4c682403d8c6a03ac16c8074806318bc2ff908b0c6a01dc4538e1b006203ac064826d035e06ac01e4043879a3cd201ec0eb1ee2010c023905b013200f473783cd1cc9026672383cd1c7900f667a803d079a37f41d48d02807b33e41d48df0806301dc31785ff211618d44538e1b0d0e18543f2803118de30441e680dd18c600f4289851f09c6472c28e88d904da06440d781ab186e316c3c78bed18060a9403d809907522efa04cc41f009a0264636840d08c900f634386350c5e422c2ff80771c36304427880f901f630dc4ec88d9184a1264253851b17a606440d781ab007a2fb460180fd028a061437d817481f318bc31a807709c614247bd80e5023a0ff443c80f8823b10941c887ff08a503ee34386350c5e422c2ff80771c36304407d81ab0a3503ee2d98c03226a0ff443c85c3188a073407c84a70a362f4c0d880fb030a1fbc62d40f984c60e42018c0770c5e17fc8458635114e386c1ed8e6f1e421a1c2d9883706ce126425384a30a36144c6c981af036206ac0ab80311bfa3c6c2818e4701f2170c0c28eed023a0dd4373436780ee18bc2ff908b0c6a229c70d8e6f11b23b2c1158d63072210346b28ea31ad20e5c01483669ad30354028804d1b26340c0ab8edf1e310d9e1cb836706c647da6b2c053072e00a49344d638c6a422c31788d91d9601dc2ff8e1b1cde0354343845300a6358c6b282db0192057c0d78dfd04da06446698f1a9acb07c42294d6388a607b48ca908d07fa144a41bc0770c5e17fc8458635114e386c1ed8e6f1e42138c41b8ecb11b3276422989e9042e00540148396906f0f6c1158836919b234446688d90cd6120c34f90691fa920de06a908b0d0e057c34486790f8e48ec6fe8f1f1e3501de343805f00c2018c03280bf00ee20dc3f284e313d23314295923b110a22c44078e611c022fb41ed8dfc9abb138c3464d5386a6221241bc0770e1314a434646878d0e38542fe87090c5e14a441b48a790d216244534d438986217a443c65b110d350624184c3093934f62428119093922263498695111134e606f85449a6b0d4c31a4d299e163acc4f74ccf817648aa666c27f04f6355a20dc08b0835307e30885c897f315e41e48f2097773b4c6944bb7999a383c0c48d4082d702ec05b8eb709c614520b4c16902d64022453c00d0af227a443a48958312333a0b9cbf902e5222e60f885390a62edc13c8bba90a709ec13f8c20905f222c453889510a638744174c41815a3792617cc2f0b6a3102621c4a7072d307e5dc8c1f050a310a697c3891e0a1c9a696c027092634ae46085029a4b021404383789a4339647db85c69a37111487a4d1783f6094a68ac5951556160c5574d1382b608c44644d0b8a023dd266ac9b9153e07944fa4ccb83ca27c2660c5351d3d32fe0128216997b181431846cb85a6082c12c45d3917218ba2ddc0df0d9513ee2e983eb0b76191c27d45d38ba60fac8e34cbb84ca0caa65cc66f0d1e0cc47464cb5917241da3c3c6730f0d1c262fe87090c5d32c62d191290e131c243184ca3a4da41943184c09a1f21012600c30723c6423a5fdc1e51bdd0dbe1b784fd08152f7e184830d035a47fc09e4bc7891a12ac5e2d0110a052b6600a90fa95a3012404e494f871212a245cc44b246522462c291ce8f1f015c3c7480193f229a41328ab48f1f016402e8bec8e1b002c1178ad08e132ddc7e3470780a212a2375cda909063f02360c33105c20c9a27ac48909e91ae632f88f68beb15ec245c5e90cd63eaa1f4c18b030a32e21f3c64f15b10e8e225860e865f0adc139426188760eca12fc37d1ef907ae2d4868c837f06bc3e3851d067a17da0ddc1bb0312061466a41bb9982062c70b417382e6325a067c0cf191905f669981871a9105ce6a581871a69033e69581871a85023e64a83b9192d) (ReplayFast.packedGroup 6 0x3ab270ecbb10476324c1788bb101aa387464580330de2387a710c681190d385e70b8c8b0e1a09e43718c8e9c3f06ac6434e1d836627641aa4e1b8c320b3a70bc1b31fc60d52707d00d176137e60eb8c8f039e322c0148021003606dc64b84b3193a112c13686af036205147158d0301e937d64538df5191e0a543f08c971bf2382e1e48bb09bf3075c6d04df5852e0a8c6488ca101e610fc85b4da1848a3eca673cc9b19bf1c8464b4bb58462322a1acc3c3192d0c6e28b8d8683ff092463b418383fe060c64980df191205340ca805f01da0c6c64682030e321c747c58757026e34040d58c030a5210f4125851b1942341430a869d1769080e0e480ed00be220c81d8ff50406328414a8299191e10fc6488d07068a368218dc2b90636092464f88a721890c6e15c80ed19c907fe0c18c93043208741168c8d19220ae40758ce48307037c644814d032a01741ac8c9b085e03740ff8c8d030608641168c9101d60ab4672418380ba037c6448195029a10bc06e81ff191a0bc40c18cdf0dea1d0418d4cdf81be32240ca805d026e002468086e1010606ac14d82a91922328407590d68307037c644814d032a3e2c09b80f71a02060c64c873118ef0f0464f41ff85e2072410e82a503fe1c648298f8b206a002409b435985e2037c644814d032a31dc64681c9043a0a940ff83590e32321c3a983390d3a06ac294921e98ef037c1968c77192a337c7b14c7781be0cb467383550c5a31da673c3bb193d337e122835498db432464b40df8de6037a429cc9b102b3d9464b45ed8cfe13b206fcc9501be327c1e888531939037e2f680df192d17b607485ed191a09246738017201917b607485ed194206dc2f9c0171ee117b60748f6b1916401c10c8815192648e438c873f04a2324417785f3190a17b46368c9c8be703a47b58c8b200e086440a8c932472414c39a82511922337c64d843b034217ca636c155099a0c8206fcc6d1942037c2178c9b0c4e1c4a06fcc6d01be32826f2d03b1915376662282ed1935205622388148bdb067414d88531762035c4478151046a323481587550d7e0ce4167869d0c2a1bf4647807d0d6a10ac2f68ca1057618425cac1b7194124c67a48c8a902b205464b8c6d19420af45e980de902b017c0748815191e3dac645900704a2324414f81c9043207ec0d18b9503fe1c5481e8cf71bb232842da89309bb30af40db8449004603225cac2e901d232341798b951909374e19181789b97185430d847d193537260ca81970fe3321417f8c928543042c8fe421f83960a7c10f8200828b03cc64d8cfb019603ac5d880ef19123724646807d016a02cc6e58c97028a084410b82190fe20a846498dcf85f60c048d94dcb81d62ec407983c3193537260ca829f111d36de0a58ca89b630f2464f4daf83621abc2e18eb89b5b223c6464ce799ce3dfa6d0c56d0c2218a464f4d9b80be03ac06444ff85d20bfc27f8c849b330f0c1e38c9b0a5232726c8c0530abe43526c3c3cf192935b61308c969ad305ec6434d658b8609ca6b1c62701e9347603e82a12069343e1e38c969a0b0a6414f8c912176323a681c43f0d5e14a428d4cff99f6326a67ecd6719f710bc2168cf99262325a5cdcb9b19f5214e07490f28e630174216807f01ba0edc64a811f192233440dc90350eb2414c39841b9832206540c98c850372321a398c70f192e3e7c645873110a633d644083b71929214e66882190492214c6468ca124720b3c64986151c0d334614a82970532323c64681d704920842655c44b194132a60a18c84828b02d40a24c6d98da32ac6424c6d9952224c21e8c9118da326a655c0e9034204f40098f5f201a326c42982511921037e2258ca9190a068406f4ca989663274379852b1eea2e4c27340df81d204f40f38141109a004c64382e905620af415b82bb1ebe40346488c93191e323464d821901be073404f4ca586a2324a636c3c1193e214c8034c4587860edc5d886f31929214e42987ef87862ec2356c3bb192913fe0a68fec85fb01f475341d580a606440cb81950326324c6428c87087a14a403080830212146c28a8cd90d5a13fc17e81d50fdd01160228f5e982f089410d8223193e322c5d88c0b0dee326a605c3c1193e0f0c603cf9f17610a3620e828c980710f402f80ed057a1abc13688a7193e189c3084bd3886610bc64c8c9b010e4312511c19b0a02321a4bec3ad192d24c61d68c9891b33afc64248cd8dfa323a429c29d0c36086406f8249049e3234645856f111a414c39a82ce906f06b40a047ef973600aa3dcc0c90c0610f4319473385b618d4076825a8e131c2463483c31e5d1c261db83bd18f91bee26b84e109ba24c2373c8e50d0f178449245eb8bbe177451144658bba237a20fcd591ada09e46bc436786ce08521d4c3a9182e05446e143a982ca34721bac37504fe09e46544375994a09ec6e443678c1a096a131c2631ad6323c1428d5484c733344298c9101ae0c3a119c8db12c204644f841759b6a36320b5c16b1b36104c64d416b882a103c64c41578b5e18ba0a2c0291efd04b6028812c823b011c80640fd81fa3a2411d8c1c81fb08c41198c3e81f745244be409983a607ca018c68900621a1c384809881f3486c30086308133193c21e8f810a3646ac0d5872880ef19743cd403d99561ccc66840318c6a00f401880eb1f11))) (q (q (ReplayFast.packedGroup 6 0x35412282471762327c0c78df519350dbe0528c9702620a54012829d1922084412282471b622ec2140c1510de1029609880a501420a5407b802505020ba41b78c9305fe32141e28ca105460a746478c911b9a322c1088da104322ec40a88033210604da1e2c027036d0dbe01382a917290a060988295197d080e098820319420a8c7b68c8e8407112c09882950032007c01280d5019209cc64782971922183c16d821083731abc6d784950a3904c664682a519260a7c0988c8e834f0a9c65080d5087e34120cfc0290761065e06a8142832332240658c9100ce03d40a5819505d20aec06a8191026e3e2c366800b0502322c7188c9e832303dc0bd8d00831f091c06ec3db193d027e02d81cd01ae089c177809f1fea321c8298d1d033a079c64240db81b63234156824705bd036e06d8bb1085e035c02e80d50ade328422582b10c1e381c2d98c9301ba42e40648c8f0106073407f8c8681bb0a940308c85033a223a06dc0d501be09446448c410e62326422190b71b36323415880da81b3037c64487311932110c04380d501b2324407590b70c52323406dc56f1941036606c80db045a322a06dcf6b016638c41108c8c81b3037c64481b901b23e7c64540d999a2185406f8c890e62326421780d700ba017c06c818f191e036c650856f191a092472c40db8166110c2e191f306de1aa48eb40d98886021c21780d700ba035406480d9191a15bc65082b724f2323a06cc0d50fc60aec6478ca100fa09e47a9408f8e1e325c06f8c89087a03b40478c9d037214a423e80d90dee18b46458c91045a037c644862d1922036c3138ca1053a10dc37b8c8b0c2a03b402e805f01aa037464687e3191e063e03e82791eb103763168c910c4e328414e86f7191603b406e40d9887a03b40478c9d0a5211f402f80d5193e229c06480d905aa324206ccc9f01b210f4076808f193a14a423e82c10c61036602f843d01da0354453808f193a14a423e86030a35023e3878c97011e0f1464f408f8e1e325c0478c91023e0362047c6f7191603b421e870f192e037c64480db19a2023c7b182190492323406e8ca11806189c649847d032e48e428f873e81bb037c64481c901b6017c06a88830e32414c3858735102a0b3c6478dcb1a0e147c64981970379023e387808e81b30ee464a40d781b2037439240d581aa325c06283b281ab035c06a8c9b085e063c646805b0322069464480dd036206ac6498c871a020a9417b807b206a1ce4829814b1762063c64680b1208e01d46458219202503560c78c8d033e327c11481a70d9e324406a8bb1031e32340628071191648e464981ad190a0bcc10186be834f03545d880df19121c647c581a7190a053437a41a7831e32340d68c93034e321c06a8bb10162030c7b89027002a1f4e1388c8e8e7f1f4c38c46cf831e03545d8819f0e7e1b3c16082548e7f02c482346f583621cfc64946cf833e327c06a8bb101623d8c8068c95002e0eec66f419f81aa2ec40c78c8d0d9e324414c819e8d9f02c40618251212d067e06a8bb101be32240cf814d01ad067e06b81ab190e06c4649818f191a0bdc8428fff031e323406a8bb10dee379206ac95901aa035e0d78c8481ab38cc0c78c8d05ee0a940c880d7033e322406a888e81af063c64686f51fe2089c0c78c8d05ee1b3c64f81910186334c80980d7191605dc6484bb58c5611f24acc1b11925068e6b28c98831f068c0c78c8901be06847178bb085030f541e48280831f068c0c781b312b22ec4122814d190a06b41aa495982be068e0c781a31922091c1228e35193d233606280b108f9068e0d1885381b6035c392cc8901be2ec20d1c1a30e6a413c3928bb101be0b040d883548e7f06bc0d58c851a0205ba0d1c1a3031e2ed439f8c8b0dc6323c14b90a68e7f073c1218ee9193e1cfc6504815852e09e483c473f853a386a392c18f0d9e327c12382431922322c06b800a8d9f03141ea8c9507920cd628b8c968347063c3678bb10346090c64f81a987aa32541ed83c910a5068e3678bb1031e2ed46458033034632441238c9f066a06a4363433580d603641ea83c919360a0640a8c9483531b3c0c78c8b034632441238c9f176200cc1748bb503221bb40cf8c8901aa4014366870b0e7e06f419a83210a3e0a020cfc1a1033e32147f68c8683471b3c5d8803305d22ed406b806b0d8e1bb40d1870d1925068e0d181ad035232247108c848e1b035c14d870d04f22332367c18f01be091492c46bf8766325a140c67f09da32720c7c1af031d075e0e78210831f063c71d41c7829a32220c7c0b1002a40346428bb1031e1afc642418f82a238ec64481a31926067c6808c87176a2db45b781c7039e075c6458c8f064625640c787030d360a041348be70e491afe5d88bb501aa052c6728ca11c76073c0eb8c8b191e00cc03586cf0d7e37e46498e1d2082387a672cbb1029603540c88cf91c4e3394000800300661ce4645829d054632446e68c8e99cb052c5da8e2701aa0644672806b00123942672ce3300ae2ed40c880d51c4e1bc480b8c87055206a46494bb5976a086405880c319c92ed60618bb11c7a327c7188bb49c7b08ec5d84e3b8186084271ac1af036206946428e1d1911387e64f8e1f192138ce0af8c89034238be0a88c8499f310dc21a8cf89c5b091c1aa4e2785d2030c10a4e1f8162) (ReplayFast.packedGroup 6 0x1abc3958d031c5606e464d80f5191e18d406c82c682f303fc42980451942044c646805b190a066403d8131192e01640508019003e009406a81790dba41ac11587630eaa323c2258273019216cc2e18c9906ba0fc427891cb0d3a0ce20bcc131192e016c6428019003e0354215842f0192326c0768d6717623be464440ff90a601146508113191a016c64281990262325c07b802701aa031c15e82b71926323c17b832301fe08ac0bc843309e2326420586090a3901160898c8d00b632140cc807b0262325c050856f086e09041228c9110a601141018bb105ee064c64942458482031c0988c970226323402d8c85033203dc06a82ab055e323c649832305ee12cc3f58203193a1c5406b900b19363c8c0bc42418306016c6428113191a0bcc101c131192e10dc02d8c850332028403d805920d63fc40898c8d0ade03dc39c8f99040e305c0e48c91191601a418241838032007c06a82028227006400f80d50226035c4298c9b19220ab486341138482016c642811305660ae46478c9305e208aa089c05b190a059c0988c97004a035410b821105ca060c0898c9b0966125464e843d0a521452120c131192e016c6428019003e009406a842b086e10bc6508c9b05761acc8638217019203b40c88bb08457016c642807b0332028402c8240837f10ec64d4193855e0ad46488c8f10a6088c17e4171844e3232085c05b190a006400f80d516ee03cc64990b705ee3232084c2f3191903fe37f875506ed016e013817119420fbc07f817119420ac464882bb191a088415e8c93056e323c38880ff02e2328415d8c8d00b6042464382bd19260adc6478323039a0ac464888530216031c03d80a101ee009c38a9053207a402c81a826f02f210cc2d9819282e306fc38a80ff02e232441568c8d055e324c1558c8f0456325c17787ea845703fc06383ae837f042464380ff02e232441578c930556323c19182ad191a073408580c7014203dc013903d201609bc0bc85b30b6a064e278840b193105c607f80c7004e0cec07b8109190e03fc0b88c8d0572324c1598c8f0646042c429807b0142064c5d88057086e1b8480a817909e21d4c11a82c1066e16ec34e8c9b1ec20d520c9c0ff02e2323415c80df22f505c607f80b3002605c40c7c2190446383a022c8530ade3a0c6458c0b008a326a0b8c027048a016c429810b01fe0424643807b0142009c8358ff102e2324c0858109190e01ec07f80c7004e3dfc64b856f1d2905c606382b5191e0734441833a821703fc06380b30212321c08680270032007c0c9819b1912324c13680df17623dfc64b83c3077a366464d8c9523da107428181be81ff009c115833b02163284181801f0032035411580c9019603fc649818f191a042464380a10ade10dc0b88c8903261aaa0b8cc451acd042e181801f0032035411580c9019603fc649818f191a016c0848c8700f6043408580a1004e0dbc36685b30d9e326417c84ff0cb217041a58c8f05d207347fa871520a640f43b1903504de05c437a42f981aa03fc17c8c928d9f16fc17c86588d9b0dbc11580ff1e0e324a355c07b1f320ba441b436f81fe1abc64943038456009c181833b9efe325a181c01f01aa08ac0c78c8d182e32446cd82f485f31aac181834a85eb089c5d8422b845609a62238c96845710f464d8013016a0f0c7b88bb081ff0dbc22580fe844b0354112822b1922366c5d840ff803e006406a80c90d9a40541b783c50212321c0cd818f191a043408580f7004e009427f80ff19321bbc1398f83191e13c46e940ff804e0dbc0db8c97078a0424643807b0142066c0c78c8d00b6042c086801f0032035406484ff0dca1d9483590930d9a1d4c80a80f7004a2db41ae86cf04e6184c647869d0d520734191833b04d2196407f817905f20bd429985d5207d1b3e02d80d50b660fc4278871b0cb21704367471b8d52147237ac5b307e20d741f746ef80b616cc2e186cfa3be323a27fc0d5036e325c2178c9b09fe10cc64c44ff89fe11c423991970bfa146a366c36f078a0424643819b031e323402d807b01421b8467d8027021604341b78109190e066c03d80a1031e323402d83c50dc2007c00c80d50856032439b8c9b218e03b46488bb104460b3c30a81b7192e10cc64c84ff8c1e18442df86a90cb10fbe0db8c96878b006400f80d50196035c064843f19350dbe00c801f01aa080c650818f191a016c0848c8700f602840cd8cf920d63fc401383b1192e15bc1778e952076305c1138c8b19220c160388bb0848b10c421b8ce6848341ac3aa9030831f006400f80d5031e080e06580d7019210f464d418f8262325c02e8109190e32fc17f8c930336042c08683050cb20ba403d80a1031e32841018c9b085e41ac3aa80252062323c2e0832e840704246438cbf05d20bfc6498131192e063c6508019003e0354359843f019203cc38d418f80ba066c03d80a1004a10dc835875520621f4a0c1c1ff0fdd04c601383b08143009414a81310142085a052cc9b01da382a050c2e505d20dbc65080a5192e080c2d981310152028414a80270026006400f8025042208640c78c91052e0a6c6478c930b82170c17f83010cb232646428f4b02220d7464382451762037c12482411912322c22984ff09661bbc64e876303060e5c1f78db5193509160a886f10066322c7188db0831f)) (q (ReplayFast.packedGroup 6 0x403c64486c72009023e1558c8f055e324c02c8bb1008a03540bd8227011d067e06f80c1193e03540cbc247055a21220c7c05917620f1c23e852f1939060e0b38c9a8223016417a40c1992e031c06080bb00b22ec406a83c3218e326a06dc11101b6325a088c0df193e044464d8de11eca0eb4213411180b22ec41e78110828b016418d8bb081b7037c0a28c8d031e0b440c18c9b05b2036c64f4193827a32120c8cdb71911063e0a28c8d01be327c0c8862905aa32842b78c9701aa111c0c74191828a323406f8c9f1d5a0b7c65080c70ade325c28b8c95075a064464d84271bc1064602c83cf1761063e0328ee70191060e06a80a9194215bc64b843b1dce1f820a2c0df193e091c1568145212e326a0a2c0df193e091c06a82ad109205140b3cc9702a701643f74145855a01645d880a3037d04c60ec821081bf01640d48bb080b31c3c02c408fa04e321a02ccc97011e326c02c8c9f21a61ab2047c70f192e31dc02cc0df1912050c6428059032a023c64d80d7026208641288249049e32446468c8b029a3344179903b0e32414c7f88f8b0e161cd409b8145059e002422c906a826304c40478cf51935053e0758074811f050c64280df19120534047414590a606f20a1c04501aa04f2098c70f192d028e05180dc8223381464a410f81de32240af89d91916011408786e3191e051409f8c84821f2764645803301de32240798c9b00ae032c6e4810f0462327c0358247209e396467d8c8f1a3a05143f8410f81e60f6c64d410b808a03542598c8505fe050a07bc53d0acd034e0788627087e43c2054c0d31922327c313843f089a02a40598d6701da32245d880f7191a043c647810b0532057c42982e906be24c2085cc9119122ec4646810b190a01140cb410f81a632442268c9f0152359c64480ed176210fc31380f7191a042c642804501aa39d40698c91053208d442985e3089a2db45b78ff50fea414c39a82cb04fa3a82085c2f30fb503de64882351912057c05988531c62183c64585b3061e1b8c0c8870d0fe102a66488627087e035407b8c9d0216043c06486110c1e3dbc054410f993a017c0328d0f1761042e4298295057a0adc15d8c93191e323417782211fea414c39a82cb04f2322c37b8bb107a60f1c6368c9481ef189c21f80f681ff23645d840d3993e10fc079862701a603de294847c81a710fc64f86271ece034c02f806100c62ec46428153191a0bcc44c880e81a710fc3138f671ede07a406a80d3015334942d540a58792325a051c247033e0842050c6b7190d016e5d880a3014e02a405080a501aa016c069c2b1218d029602280210022008c0438c99086621fc64b40a180c636b202dcc891762324402d842b01aa03240508c8d014a06445d8814b014602a470b40a599122ec421580d500b61abc28d80d50842381a050c0a3014e02a4447405b85760af46468ef91925011606a801f0032009c02d8c850262325c0228c87021e0444050842b086e10cc2178ca11932326c280840b080616fc32c86a91ec2400c64485291ea2327415d82b1057a053c6468c911926023c77c8bb0814302946468131192e016c64280d50966327405080d710a6060c64d8c91018e14a408582b1055614546508c8f0ade0b1c6c48166814304c464b805b190a12cc64e8019003e02840ca819d1912324c6ec80c7068638aa050c05b190a029464682f30326324c0988c9700b632142598c9d014203dc069818f194203fc0bc81c70e71064e0988c9700b632140528c8d05ee034c0c78ca101fe112c1d3805b190a028407b873900b240d482980a5191a007c7cc8207044a072464f8c8b00d2301a0c7c0d3014a32340228c870262325c02d8c8500b2028400c856f031e40d47cc9053182e081c64881c921b2322c64d83c30609063e0988c97014a063c64640d3814a32340988c9701a601f464782b71942063e2b7886681a7034c64880b3014a323402d8c8500b20284009903520a6064c65082b7191e063c7fa41938262325c050856f182e0812069c0a5191a04c464b805b190a016405082b105563284647856f00fa3fbc16340a5814a0acc64782bb194201f405082ad1922214c02d8c8500b20ae4649819d0dca1d940b387590e0a41ac3aa80c701aa034c644819d0a2a147428f869d037a04d419c4167808a321c0988c9709e214043f68c9881a702941598c8f00fa02841568c9110a6016c64280590572324c0ce86e50eca0aec65080c7008a321c0988c970966327429581671eea326427887ec814b02940698bb10262325c01281ff0421034e06980a482f3112c3578e2a82cf110c68540d382620d62052c183008a321c0988c9700b6321402c80a101ee009c00c801f004a035464d82ed087a3224064819501da2ec40a584b3193a14a428a84f10a02326403f835d0dba1b7c3b1803500660fb40528c95191610340698c9e8227329464440ff804a01f403f81a3191d03662e1832e808b03640228ca10226323402d8c850332028400f80d505620f1407f8d9b111e2ec207fc0451955036602d8c85022632341798c9101fe044c6468131192e016c6428019003e03540bc8c9301b210ac2178bd30192359c5d887db1911036664881791926214c0228ca10226323402d8c85033201ec0b38131192e01640508019003e03548358ff109663274225826d1c0e) (q (ReplayFast.packedGroup 6 0x974193410b8c8218f438b41098ec20f8207fc65b0f8903be08c871681bf009c00b812481bb04644b840db951a04644bc40d7950604644b740d5810e018c15d8b0c8183021c2218df6800b00146798ce304f233b2054c0a91a46056c5f840a9829205445eb40a79f22146a052c64f0cae0c2a051c1c506a902861d38576813f079c27686790615023e38483cf18e101fe29e85aa80fb1ba45ea85c480df058c1d4406b8bc2106202dc5e101162dd202cc5cf2311015e2298564808b0994360403587fa172a019c0970166039c7d6827280171954326830880133e3c0aa816502b900160028ee304fe3a6a002c28504f63a42001c60b0c2211142e5400180b22ec4004800100de001464880f5053a000c6508c97079202a2002c005011e3232002c001008a0a9464980a1028632141798001053e323c03780af034e326c14c8c91000a01645d880091912052c06586f1006a00cc64a8c8b03ea0372002c059176205c402c800517610026000806f01de324414d8c93053a328414c8c8d0006325c08581791939000e000829b19260a5c6478299191a01bc05a8dcf0dc50006037800119fa000402c800b00de03d40018c99001225f2001c143190a016421a80028017000403780f319fd00260a18c8500de016421784371936359c001c05b1941000602c8bb1000232340018005843208d41188c911916073c7d940038286321402c8bb102a2000c0a18c850332321c00480450d6d000e0048001191a00140a18c8500de032c02c8bb100ae405c00180330e72322c174807e800b011403d80a0800301645d88143190a0544004800100fa1b1a000c11100de032c02c8bb100d6002c000800480fb1bb40a18c85008a4414050400b80de050c64281951912359c02c8bb1079e32546228e05192d0016088806f019602d402c8bb100ae40d480b9053000a08041d386be801301bc05a80591762002464880f30146326a004c0a700b22ec4004822f0446035464581cf1919002603780cb00b22ec402b8143190a324c0ce8009206a408c3ac86c7014e02d40058c9500fa323417b809f014901f60538059176201f40198c8b00ff073c03780b3042d01f60a18c851926067402c8bb100ae01bc06580092059002e02c8bb1006a0302004c0a71926050c642806f015e01645d8804500fa01fc0008009191e32640058c8b03a2494c64a80d501821b1c376815102dd035603780b300b22ec410c8223041e3232060c06f019601645d8804501aa0f3c0358d670321002e64980591762050c642815100b22ec40048143190a067403780cb05e2002a053c0a71925002e09b8ffb0015029e053807b190e011406a817a814b050c642806f00b22ec402280d51ace0292053c143190a067402c8bb105d2029c35a8c90814f01bc06580591762015c0a18c85033a40d481182e9008a035407780a599121a046b440a3879e325404fc3c30669023e0378059021e2ec2037c08f193601645d88d8700de325c1b0806f192e3dfc0378268811f35b4037c04501aa01bc053809e80df011406a808f05d232a4047806f0211023e052808f008a03540998192811f01bc64681531936028c02c8bb1011e088c14c82050e3a1d5c0528853079202a465083bd192a0f1c64e835f19160754644843d0e2638ac30a869d0bf5029602280d5013f04f404f40a38ade15b40548ca0813f023c0378c8d00b203fa037c059176201bc64d835900de326c04f80c7028901be04f82b3191e0aec650808f10a601645d880a3193e08e430c80a5191601bc2d985b519320a341ea8c94814b028c64f81cf00b22ec404f80b900c601141ea8c9500a600ac1b080a48147028c7d08c968147027c1598c8f00fa0ae464982bb19420a54047885300b22ec402b84370182028c64c828d06c610747ae85b324960e54511805320d6322c8498cf68147027c1598c8f057632840478853058216d4051821904860c3a051c09f0566323c15d8ca10b6a030404788530582028c6c8830e818301645d883bd1929028e02c82351761027e031808f00b22ec406a809f1936409464c80c1192e08d405140c1813e326c03180d50876032401187208147027c64d8063011e03541f2843d0fc6032464788a7015232842da80a3087a01645d88d9908f9028e45380a9193e323c429861500de172464582431075027e3878166811f01645d88c910182023c64d809f191a0ab4051409f80b22ec4113808f19363244060806500b22ec406a80d71916037c647817701b6326404380c905620abc6508c930862027a06dc0d71916037c6478c9101b605dc089808f19360304032805917620354216809f19260abc41c80c882ef324422380c081bf023c64d8c9101be327c02c8bb103ea361a06bc08f19363244060806501b601645d880d501ad044e0478c9b1922030403280db01be327c02c8bb101aa086412682471916323406bc0d70d8e403c10f888d191e328422490b881af01645d880d7008a035484f81510325023e64880d501be327c060843b032e323406f8c9f0c5a030421d80a91942035403290b9191e0a8c06d8113011e0b7a089c1cd00b22ec406a8219049a0b441008c8b0fc2403c01980830d8e321c80290270225030606d80df193e01645d88c970182060c054862d1942067c64682a7011e05dc16f8c8b043200cc0e48201031e) (ReplayFast.packedGroup 6 0xb2c551909d10d621b4318862f13d20b5455f858b07de0fc41cf84110ac204ec32986bd02ce113c02784ad151510461cc8aad0c5e27ec1f689e9157e196c1e2844d05962a8c84e897706e6045c53d83891f9a2a2a1f8c9bf07322ab42b48f6301f90fbe10889d90a82158a1f6ca5707322ab492a89bf156a07f41f68abf0b4644a4651858d04c2228a1f6c399155a495485043c587322ab4435886d078a32c483b925521450f1655a83370bc637ac1d383c5157e16247ec821f0fa90f161cc8aad156a168c33b912713d226fc65182f114ad0e6619b90a513f60f1455f866707322ad21e2cab50ce22ad41e28a57214a44c44df865d13f6177c7c2906c878b29ac55a85350cba27ec2ef833b158219dc89389bf03fa1604836879d0f520e9c2ba43af8cca0e621d4d06f0d050e662be85df089d09be2f4826e86ef113c341864310550dd62ec8398866f0b2c2638aa2861f15e44fd8ac1213a1fdc3fc914f0fb22ab440485a3157d029e0d280a682bb17640ae42cb861e0b2c19b8abf0d161a2425e84e30b4e2a2c5568be315690d7e1d386ea861f0d7c52b8337157e24044bb8fd30a5214ac271830f151604a408c803d20b62204000842913f6022c53d435f92ee0cdc55f8901090e2a2c271835e85970ddc19b8abf05962af433086790cee295c5608ab51b7e17a43fc87ad06ea0e9c92289be86ef0b2c55e858515690dd619b8abf05962af433b8ac10c162ad438785e90b0a0e9c14a8f3d0b4e2ab21b7c5e9165636fa1afcab5061e1c3c8df43598cbe1c5a1a5c4e309550be61bf82f921850c3e0d78337157e0c3c54584e31fa6481c80084aa861f06bc0a0848312ee0c3c19b8abf1fa6240425e90a501dd0cee19886a2866f0cdc56082cb157a2ad48bc85e9099a3d3a19bc507153212248c3865b061e25dc535833582da4682077c65f01dd0cbe06f839486470464362431b8bb61d6a187c2cb060b2af42ed89fa86073efc25c42ff8cba15fc29a85dd1f0a097a026c04d21d90bf61a9863285f343f42a842db891e037c8e242cb85b611b453d82f915160dec17f82cb157e199c37583a715690be617f82db08da29ec294844d05962afc32d897705f227ec825808b16f60bf46098373022d0bf654c897714d605fc0b68cc885f30b6c236912505b611b428482cb157e2a64244918714f625dc33382ff089a196c22787e70f0212d41dd811713f50b6e17f82cb157e0b6c317857920f61f5c3c2830305f2142417e430385962afc16d862f0af241ec3eb87850a0a0bf654c848912ee0c0c27b42f985b618cc435886d1f750b6e1658abf0bc60be425e82db15823d3c2bc82d385a618d216dc2f9097a0b2c55f886b10da141c286860315322ad424482fd0af2162c31a82db137d0be6298886d10d609a42bc844b0bc60b2c55f82ff1e9e0be456042ff8596133455f42f985f215e4435886d0a0e14343018a99156a122417f81c30a610c0e0b68a6a85ff0b2c55f84bd05fb470c83d42f985962afc435886d0c5e18d413485e30a6212f417c8ac10a1a3eea17ccf4f05a7168416c89be85970b2c2718a8b090614a425e8ab50ce20e9c7ea877b0efe1dc43d7917714f60b4c89490c315590b4e55a852910d621b42f182f5155a168c16986350a0e143430180e507e50bd629a857f0ae10b2e1658ba115590bc62c681fd1d9d0b4e2d1912908964242165cab510d621b41d3870f059629ec236853104d216a44df8901099e01a48038c7085972ad41d3857f0a6a0df412f87a50ec21a342d489bf1202133c7fb408f811e3cd209dc9fb0bb62af42ef8aad224a19fc435886d0ad215840e98fdd073e194c32692370276012c02784af1516135c214922d08da139475d42c78b9e3612159c65705c605ec91142af872e013421242ab85562d6c2f88b608557179c2f48b58854b2d7c5b285e516c50a8e21f8bb4853f14e42f88572853b143c28880c88527022c3968292853317843cd42958a6a36fc92b8ef684ff172c2e282b70c2109be3df861e84d3174c31a41ff894e07fa126c051188500ee01d8375194d049e02884a7024d09161a0830a82630c2c18682b9026109061f587890b6d08ae2f4822a84731a5417087cc82ef1f0c3d6878681fb03f40bb422b9fbe1a92112c4c720e9074624683fd178a12ba019c53d006a03dc3b481d1009600ca10fc6710ef21ea473642078ce239342ba42059fae080e3fb87450f0a1924194420198ce104463241e986b637ca0e6c1cd03d227420ffc05122060e5a01dc08906ea371c1428dda805f00bc01c803b184507d60128029232a1b441cb41e986f627320eac28504f63a2a0e6c37f139907264ba8a89023223fa0e3c0e3013506fe0268e3e837b1a543cd41b98bce433a0d4c5fd20ed069e5e68bcf04f22f2a0d1c439080501661328058833f1d6c3218550833313341d391451fb1065e2dc8749064d06562b08b690a7e42020c9ccdb082639aa08dc11b0761064658285e11461063e71b84f681fb08a407e41839696060c2ca85891691060e5a591d916a505e622d8a3923d105de07e8227043a30b20b8c02904e209dc15b8ff882df0ff436c416789aa113a0b2d1b90aa504ce26581330975057622f861e82a7174474e414b952a26dc4f9906d152d05162fe86b082870b4c65e41378c0233ba089c3811ef904461c584ae821f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ba2a5c00f0da1148e0078522892f003c85c43a1801e0e82210c00f08410bb600782ec84db003c1364441801e431a217c00f1f75032600780c88057003c01542b5801e3d2a0b7c5fd07fa05bc5e481df0c9a0ad40a243b5a096458404d43ab89d614c21d2c0171f0508e611c854b1eed0e0e32891ba80cb17f40a28065056a077c36685ee80cb1b64032924685434924150862e864b14dc1f5848507020eac220842f0eea0c941da42af801e17f431792491c2a17145bb864d02890a860078b770bed095e012849684030e3c43d84ae82570274036804b01ed02f61fe8e070b9102be00783a480cb150c8864063855e3eb2030c3830951017e116874e803b43ac2cd8d7d0db9006e150813c803308045de400f90fa02bc00e864f001e006400d81250696018402f80091026208c03288b10982365200dc0af0cf2006c031805f0d0a095c455401d90fa02bc00c800f0d121a2c271812b017a003c43e80af0032138c095806300c2007429788230e360e5c2d3834f060e22aa384c4610151006e00d80af0e121c72388c1250955006e39080af00ca018402f8019001e04ac411801b0cf222ac38887170e3200244588d948e3302bc031805f0d0a0d4c12c4717815e019438e88850d0a205c458881b0b0a365a00dc0af0d12003c00d87190e2d1cae1de8ec48e4b14e44484721897a1c76057868d1fa6003c00d88ab0e33169c0fb40af815e003c00c81251aa6202a362c63d0c8a1b1205fc48306b102be38e80bf015e003c00c8125017b221440540af817a02bc29781c4817f018402f8019001e02fc0928009103902fe38c80bf015e018c030805f0032003c09287211066208c0048253012e201c4098f4909ae1a02390c019001e049439045258366149238ec7190e3a1c94438872180be018c03088330e420964129872b095e0f1442a472b803622ba392c019001e0492390c31710151c76662871900ca018c030805f09d6023c00487e5100a330c129471b80ca017c4548d931b1a0ef45eb471990e20c644054717801e006c0f8471586fe14d486190fd20ad1c46057806305b216a48ea470d8baa1f2a385c535074e415c6288ef68e13138c43e47059cc237a2110c22118411bfe5f083bd1b790bce1798ebc8deb0dfc241842e8ddf173c2f2861e845f08bc61e4041808231fc9208f368ddb3abc1138c4a8dcb17142e582b701191b8634a8f868083396c0208c728dbf0e2478946dd8bb21fa236dc541039e158a1cdc39b237506160c28bba83172a1c1bd8a76830b2edc0c58185196d0eee045800080870eec02146cf9e663cec1db8f408d9b13f4221920887570fac1d54193832639da249c65906b71254249802a83d30d6c0f48caf082a380a363c1a50a611b0629e827e8d7f169c4f446b788e618ca35ac68f0d2a2bf2359c08520fd1ab657f837f16151aae5808fac85e70bcc6f646a58d1e0bfa340c0011aea09ec6c040db81b6240a30dcd6b1aee186c6b9464b999a0002324cb5f16ca15ec5ab447d91721ac2155c0f308f90a9615582a48c8311b431a842501ca18fe2128f93084518863108b110bc228f2310c5df0bba288230cca45147a17545a8440781be101a120c48902da09022fdc62924950f7e2608fa524860f7a2fac57f0a6a097a2e9c94f0ca61c9a2e1c4c7091222722dfc5b108a516ee2d386888b731a4c34a8a628b6f06ac0bf458b88c234222bbc3350c82113a19bc5950bba0cda15cc0fb15210a2e0b684850f160a2a102c16d0409066e05282b9078906260c4819a825b3e8c09640d781ae23e22b7c90512f60464547456da2021ef22b2c54f1f7a05ea2aec65f1369145e82d88811b0610a227fc56701ee498227ac46d0c6913c656e85d115bd135609084ae896b048469544b3a0b610a2256c6e3042e0aec925445981da094a224c48922ca13d2223c59b1dc90a7e335829e852b15ec14a444589823aaa21ec66d0d3d01061e0804087f30fe4696443b8bae17d2164c0c32351066e0cd82c8854703cc15144378d3a408221ac67f204101e603c855c885f197c325442d85ca47fa215c65b216510663368fb488231a4431043f1899a476a1b5c5d122210d861b0836b095d0d5e071835687db013c7e843c7824a04a40288c12878b193c828408f811e1c241e383bf0772319a047c08f078a0f4c1e58c6e878b3ca41ec8c62811f023c795411b8c9a195408d43998572085219bc65b0eb6113c3d0863f10310c1633291dc85a746f47a242cb8d86057209dd0a505962a8c09d8abd1202132c18282cb15460b4c48084cb0f3618ec4bb8fdb17de2ad2187c79b060b118436d42d3860a04ee1e28ac105a6295c337813b0bc60b2c5518977066e1a7c3fe87991fb62402169c3c515820e64556853b157e198c09d85e305962a8c34f916d089a137409d85e3078a2b047a7830f05a504ee1658aa3078a2b041cc8aad156a19ac09d85790b462afc26e86830fae1dc4208844d08b618cc53d83ed07e249ca208c13b0af20f145608399155a168c55f82cb154613747d343ed827615e41e28ac107322ab455a866b0b462afc1658aa309ba1a0c3eb87710cb642cc89283ed07e30dcc1c48fa515150fb609d857905962a8c1e28ac107322ab42d18abf0cb6137485991250c5a0fb4214834d0eda002c2b3413b878a2b041cc8aad07da2ad43359255137e) (ReplayFast.packedGroup 6 0x18f4322869113062bac191891e8d7b2d542be8b5c892304fc937849109550cd624483348a4f49bc00043e9836a149a1b3c36704b1033e06783e9112a38422f6c2d904b60964914860c86cb20b448442a18542281c2e88a0a854317542ef8ada848b16240558a55062e23fa101d11914b107d65fc8e1918c60f3463741d3935e0c5c464410d93e627b410189608157229c2bc8805015619ec08681f50a7a0a845b49225071e194432c81d322ae0ad20fac0ab068202ac0fa82450cf6201a122c1f501561af436f410d815619ec40288a70af217b439a853d08a62da48ab836505ca1964086824486cb14f41b2473581560d0439a80ab0cf617b435e88078af21ac43ab82b101661ff610591d48e6b02ac2f686df8cf6229c2bc83410dbe1d5c16c871d8ffa18d236fc0b30186071438e46bd8a1a229c2bc83ed0a161cd406445f7a4960de430384028bdb074c0558807100a0fb433d8579068217b436f8fdd0d7917b645385790bee014c1c286510bd917de2bc8837035e17da403c805015615e42b185410caa19ec1a088528c0b195409845f7914e15e423486350eda10a21f6c3470c0a17da055c0ab0b360fb2390c49106111686822843c87db162455b436586121c841b286e4861307bc0f6802a84d30cf41834205818602c416f41ad8c9a19543298131020204f406181ad0dbd074e2d0859b0b12278209cc319136502ae402813904d204e44028309015615e431781d3089615e431a82dd21164894453909101924234284840283a715e41c4820503a50c26402813904d204e42368805089a15e405589e50d1e0c241b98569073e15e491288a70ac2194c32683ec8157201409c826901551b2e36580c884d3495440382bd067e108a055c8050af209a441580aa8613196c2d08589134e257408b89d28157201409c8269114e15e435e86550c9a150441d8817106618d4318847301560c22419c80504d215e435e854110760d340054269827219fc2758268905700a441541f583ea0c648f0482b802e07c491047ff9cb247ac2e345ed8bda214a2ffc5ff0dad1cb63b8879b0942289a36fc5410422002a36dc69515d917b636d8308840b15e42f686de8273201409c82050af20b6492a8b850c6a47c421f8fe701da1f2c8f982590a7a2da43ff8ad705f60c0421286d68d7b158477585628bdb0404092804f0d790816402813903ea17b410288390af220cc329872d020212aa396c8050a82193432a8653114e1af4396882a906715842b1838f073e04945cf813d018a20cc36b908c907315e42a5806f1f223f9c69a4833818a46ac8484205827220e48ca91af027220e48ca8579100a07d42f6883313ca158c22986550c9a214c19681e7040920e62bc8805027207d42f688330ac22da432a864d0a82214c0f3832d13ca081693082049067152c0948008905720142bc9225114e0fb435e481b973e144a40bc655105508162d085891396257410289da8d7b229c2bc85690ac60e3c35e4139900a15e409c85ed1072464c2bc915705b2495431a843f08e23dc436586130a7a497a2a5ce4f110215a20fac5a10b12234209cc5ed103604e41cf908e8273229c4028579102e0e141c686511102381441c85630a9607d4326813910a60cf44194853861220ee10891eb05aa18c240bc5690ac2150440b800b067e0e7c09e48398712309c4a7481b8bda206c40248378ad2158432a864d0a82205c188481b914e15e40e98385071a38144408651103619342b181f10db60c1c19e833f106711a43f241d38ad215840e9882b8c9a206a411c3850ac120762b483850a95206e186830b10331b6c8fc4817a3d62764318446988e211a406447358e6a205623986349027134448d480f9176249404588e48543229c2bc85fd0541202e1e38b9e88470b6445385790c6a2e0c21f8422900f229c2bc82d90c6218d41aa843f01e2070406482bb23a920162ca858915551ee634a87b88ffb0bb41aa47f588861fb23f8c1df0b911fbe23b8fe701e60d523f6c48d17891fae05880b50a311fa605891ac8fc723f418c89ba884b123432c43258cce0c92211c473019106fe21181bf08491f868a0813a8e0f1c1c2554269914e15e423682690e450fb61f684ae8f7712343dd47db889641da38ec34120ee0d543e5871c8fa71a548a742938bc20a4a077c48301dd1f2e16b83548f7f134426189328f77454c87747b98d222bda242c6510cb10c8e26d832284070cc43dd816d040508e624282388f1710042e24789899a10aa2b6c16d0ad91e1e13281b88f030cc43f94407880e465a3bfc14506860d142fe8765069a1c6a3b2c2dd1f911d8e2768b9e896f05b425b475985ae0b44064475787461ac22e6c79d0f62433a23ec01b060d10560d0814086a30d4423e440f815e173200cc1e902a2006463a840f082a2f023aac341001a1c5a3a7c4e31edd1d267c482528e7f06d46d5473983860322359c0e50135003e00786b28927003c249435b801e0d6a1f6c00f07d911f6007847c8567003c159429d801e0a72134c00f04d11cd6007912e8183003c06041f5801e07d209bc00f026d1cc600790248e5b003c5cd4721801e494a38ec00f1ef11c6e00787b88d7b003c35e4719801e32d2049c00f01251c5e00792308dbb003c82f4603801e180a36cc00f19d51b4600792048d0b003c7a84651801e)) (q (ReplayFast.packedGroup 6 0x48fc83640e7971a039a4eaca1b135617844ea48e38992134447146bd8d7a28842ec8a468d2f1a5c5168a2f060a285a50dc5db0bb2267a4bbc5910c8d23364668976912f139c7e9486d98a6225c4364a0da1561744858436d89060b841b6458b89be162a403c45d100d282e8cb8bc48aa70e9c2a94a07874e2c9a4fdc5e31d1922ae45586d893cb248c06388b093c3082410589228ae31b8c2b849dd8ca6150c77949db8b9617143048f4893a719ec4e7d08f061506ee2fb836306f105f60dd817d0001068e2658fda80cb0abc03281a30c9a491a4e6c6950d222bea4e5cf5703f21ac2498c017002a182430382710806172a35ec5e10bb62c6a00ec6930d2a1af400e8ae2909f192c6aa484b82c21712423c6a9221a17123c5c0110f152116286860281cb025c072895c90874274420c435089d0c968c38ce1108a210c425884f10820c944234891826e171a2f5c5eb12611e2e0118397240502be4488085015e1e2c01543478cf60d1c83341138d1e1a543228ae902262bb24dfc661089d1dce32d842b0eb6113c3b98665166e25345948d3d132514ce29986c4935314d42b94983889609fa4bec5df141925de59f85db1465068e2fe92490c5e486401481a28d4719bc32e86a285870b0c5e3495da3e61ada498cb130bc228fa262c68f0d262cf224fc4e112610e060458b7083c314f40f0889882270e0424f811281df13140774959875a43242e24955889614720a3c03b028e222a43ec87d148e175c51e44b5a4e212d2367cdeb04c218ba0dbc3ad036e00a43674947a2561ccc04d4815a08e01c440a48cd8bbe175c51a42f98a6a0be237fc63d06ed109e2148427119a03b439846498dfe36ea2b8d21904a5095610b82548aa714d42b88c510aa50fee3248b25164505c62a1817107f524fe05980b50c211b3e2a186d88c932cbc86f8b2c87971a3c84443bf9bba1a0a1dcc649089d010e021915b07723cc41df8f2c80871b3c0218f2f07823caa1dcc3cb07723cda200c40106b634aa362c5cb056e1712324c68f1a621b122c7c58f0c911a1e2ef86868d8b1b14590419383d205340c9493d9116054401d49338cba445a0dbcf7f036e0eb406387f09263251c26e893a8db347dc2e2407d8db247dc03e491f804e247a495c6930d2a2bc235ec6930d2a2bba34fc4370d3d163e35e85830b1e2d32491c2710005247e2008d2a923719b4351490185a2228a137c66b04dd0fee1fd85ca91b31a5457c4895912a176c2ec85d71435225644a8a3b0bc22c3a44ac5dd0bbe287a381c703031921f62ed85df16a50f462308ace85570f4415543d987b208c41138e8487bb2ecc11380ce87b330a410e8c3a87af225443e43d1818e02d416f43cf9cfa0f0c73843cd87b20f341ee83d107ae319a0c4cf0d1caa3bec7938da3031234421dbc8d9076e0ef41e78f1a91b33c5462c83c31e21223e1368632830f05cc5d983bd0376000444781871a6522e61d681b70dd122c636b827e915b22b46c683bd1b25225e1e783c31dfd05d644b8bd682d705ac0ba8d8a911f35241de8d4a87b30f341ec83d3079631fa1eccc6b07b23cc227cc4f908b611844ea44f993ba11744e743d59c1235345f943cd911e0f541e683cf19010f5663e83d51e810a4e0f2829285ef2fd417b8c3e876f316c1db8c5e881f13e4207489d913a24f422e8922915f0eb46f586e89157496c20148a9a4ee49b4925486797d6219c77e8bec90e321c444148a38b6a0d5244ec45b08c224aa429c4cd10a5226607b86d906f1103e23c843f0e6202ec2074895912a30ec1e98ec4912b0f641e58c348007000c2e342b7856e09c2448c5c70b92021c057488f9e663cbc1ed8c68845f223c4634223845e315461582231d3108be75a822f1d0d223e4d289a912aa20ec4d0488d8386180a43ecc3d1d8e0f3c76c472b8e5621f242ac6ed187d16d605980c3038907d62da8855045207d2376c23b044e3b3c1e18eda8b6b08ec11386ed1dba16d476a4885846a08c41138e7e9107309461483b7184521f643e8c3a90ff0f0c742439b873637ba43ecc35076e30da438c2270e571cac1e783c31d811cae3958eca90db31341db8c4e83eb30bc61c415598fa05545f8404183ea0102435c15117d6219e1e783bd1bf909ae0ad815104d5215663c8c4b0b6a320a429c4c7099e24fa127c24f20b915ae132856a86db17941b6483b823220861bf9121104120e622d8b1a86db0e9c1b64625a34a189241bc2b10c1d0d6634a83588aaf0dfc2ab90c2903f3e447e246478cbe1f3c3d1837f0aa2191c731417788ba0f7a0aec17702b90f7e1bd83a707bd173e34885cf0215039e69783891d1e42040258097016a039c2058fae87071e7c3d98383103d20ce1fc86508333199c0cc410b8216113a416c6670992113a035c37300d511be830809708de14c2415c3311c45067e3eb87d90f3e067a11cc7710471066629c819890470cc4860481784ca09dc67646ef88c21bba403c461160d1fd60338d1686df19ac1b741698a7e208a03dc07b02d115ae348856a833f19740cf42258d260892159c2e5056505962ef8164833316240cc410b8c6e042a2c9c65b22d50dbe2c9836e87df0ab41f741538d22054a39ac2471a410c7610e831c8127349404947258ce21c92278c4f10bae173c56d44058fda1fd420246dfa43a0952191c2450d2a) (ReplayFast.packedGroup 6 0x15609485690cfe16c42b3853f0a8209141da895d00ea01540158d29085620ba02ec005003a000c2b386550c9a194c930803983ce04c2002ce0500da04b40338fa3232a000c122867f00fa483c13b8181000a08642758ce1046635840008d751b2a36046ce8d3b007203440e5829700ba15141ae843300f6017a002d19504ee01b409685b1000a13ac1198da280fb019c0018a1d048a141c4214067825a4654001801d048a19fc036806707da0d0483b850d0a0e16dc13984eb0312169410884eb110220c434b860280cf2e14036919506e6000c122867f0cb6427413b84eb19c208cc3db88090e5a1f5a001c4cd0006007403e80f7070e34941c7865100ce0914106847b077e0a445798840877f0d0433d90770bee0c2c51681af001d0836033801d08a619fc2d881a90a26000e33f801d1a4a03dc29e806700fa0e3c1c38651077e11ec212867b091a083490d86070005083633d89e104a608340588f88841b46340f3817b060e009419e820c877f349400e853d08a619fc2d883bf069a18a42e2873507fe0c1c0d7842e877f19fc07b807d070e349400e838f0ca2123429e84250cf6019c3b181250206463415bc0a724b101f6033867f097e01f2057c80910522aea03ec0f700fa14f48ca847b1a4a0adc057921b05ae0a7429e921b12450ade23d80f7232a14f446889e4815f03dc7d19195077e011c44c82b7015d0efe095867f00fa019c07b847b09ca04b423a8fa304a6423c37e800919c222741198d9e84471bf41f3407d8cfe019c25f807c841b124c33d892283770834001407d81ee019c7d191950a7a114c00e82450cfe16c43ff81a900fa17ec02384ef04461edc347866311aa113a033c53d01ee114c00e8067097a16fc23d84970a0e14144f084010a1214c4049845908f105ce26b922e80cf14f407b8d25003a06ec1c3838f0ca21b7423d8497084a19ec4f08401109611ec29e801d01ee0e3c69283870ca2109433d89e10cc225640958373048a094c92c835500ce0cb419e8923004a05ec3f9812502e6264c4cb898908ba0e9c223417382e62a041df83e308ba0e9c5ae449788f603dc29e849713c222c44f2898d018a00941a69106892f0d0424b498d93c222c412980b51f11212e90d82d70a0a1ce628480c88dbb03dc229801d0b7f19fc2d8812b0a7a349436e89d1242216fc314884a8b7f49742df81c10e711b764c686290c5a171428484430db9263692e85bf038214b40e181370c6516fe92c8355067a0324239888101e906ee29e80f71a4a00742df847b037516fe00e867f0b7e04ac29e80f71a4a114c89187ff1f461b642fd807d21c6011c1c9833d069e3d6c19f924b1ac603221c9c355060e070409e41bb837646544f0839313c926164fa8aa9008a29924b1c6930d2a2b22354c2c904e90a4635489fd0bc229f2147c28f052124fe87389b8919717f4925401d899a0072446c6951059007600e888d13360c544f5488d803a091444688cb062a24c65258695227a113a465c9af0cd2113c34a89b0911b23542f08847862a29323afc65b0dcb06f452f46a98bb2176c4f74697838222322f7c6330a621b1c2b8c1c3026d09568c2844e803b00742d28b8505b2050c8ab8254895b1374549401d899a00741228a1d0cce1016852844e85cf037c20241e18a9e463200ec01d08f603dc29e8d2503c2465425682e70727248c1c982d1008e094a173c0f703c2465400e847b0a7a27920f0c67f003a19f423d80f70a7a078424686e507fe0b9c20081dd2496346c7b3835483bb07742f7921906a90b9e0ec84ac83c30e1c29e88b10896443437441bb8a0e234200ec4cd01ee00740dd91951f46078492580af008e15c20f0c47b0cfe03dc00e81bb232a12b4283847509ca3e8c333853d12b20dcc12286090d061f5c3b882e704e207840238161089e36a450a41bb803a03dc33f838f0a0e06ec92586078ec6049401282711eb624020ddc38f0a7a06ea200c3530de6094a0ddc763024a1aa4082401d803a23420b0cb6b174e0f0c5d6401d81ee06ec371847b048a181c0dd825d0cce0dcc0b086e90bc6007420086670d06113c3eb8a110e8a1e1434b88cb02da2a6a200c01d0d061f5c3ee87850ebe113c5088697131a100422d89848c0f03dc1c381bb0a7a349424b8343069a0d3c12990c50a62128c423808c892f06ec0b086e90c0e24c41aa82d70a1a125a498c1c1038628ba200cf4313210e4e7d1919508020e4a46ac9b30bc2266a469c3fd179209fc49f843f0c7d234607b853d232a3e8c5098609126209c444c46978bb6176434b8f0912c5232e19582e114b101f68ca807c876b026c8f983b4918f234c46388d111aa016446549d18c4e3d74374499f8bba177c4cf428f845a0a3a2fdd2190bf526964d285e113a1284e92586e904e2031c36b4a11943628442ec8a12906302041118830947f47ac12b81d8906333844184a3d84ca13ea301c6290c050c4633d8310869319ec06183490ead28e60458bb8945f34945114311a11e0c42369c09d0136004c3694a2d816245d2224c3a708910bde17b8c608437351461b821b189d180e31380f50c05289e27285b11e1917362e68dee9447182430380c894430b8465d459d8096167250fc3151409285650a8b030bc228a250ac5db0bb2285250dc5e10bb62b9227dc16d09f5285e33981fd0b02))) (q (q (ReplayFast.packedGroup 6 0x3974286850b0eca0b5406443af8cba16e43cd406387fa018a1cdc61708fd0cde23685091da21d94319863f07ea10ba165c3fd0b5e1902149c1c10ae109061f58241149a19a407f81e314f215f462e87a30fba4452120c5950bba03fc0f184cd24c9067e56c926882cb1a3c46c40ff833e000c07f87e282a71a5447940ff833e03fc0018241052641dc2f1824502ca13741f590770bc6054c0d482cb23a5054e09d90a502a6113c332880082cb0fac66a833713722a844fa8a7512e21e74332853501161ea47d481648527067c12285ff099a0a4a1bac66708563b84227433799aa3174550431b8d2a2bd20cfc0ff0006067c33f849f060a0cdc83b85e3015603fc001819f06ea225454f8a7705960c6a1bac305068203fc001819f05b206a41aa876b0f7206cc4438a9e866f067c001914a833f13342ca819e85271774149419f833e18f4332833714f10b2e32d86950c7a29b416586828637196c22783750cca2ada0cfc3eb0d061f5c0cf837d0ebd0c1618280ab000609048a5430581fe090418280030bd6000c5a0888d15f10c161828003048229da182c4cd01fe000c120842b101217843ef8a330f32457a120c4cd0b2a0902149c33706fa1bfa120c53f15023b8419b40ff8a82000c120839b01560a4c28390770bc622542dc83051206236c07f88c8860b0c6426889c113660c144de42938f6e1a3c3f180ab0cb60c6c48188db119223d445a82c505250c6e32d831909a227044cd907b0fb20c6a1cdc2410a82000c1cd83410a1a141c83b85fb075e10ca302c05f019110ce2f1843310ca288a1d7c3410bf6141c286867b068241dc2dc805f0eae288c4068869107a13441d745fb83861f2a2fbc335126d0e6e2a082410006225405586050736241c54085f724690e6e00185410156090444a8788864b14d452142418a8202ac001839b0a0e41dc0d485e3064a09043f143258a820e6c1f6850d03520d0412d90770a0e000c33f82d90bf60d540e3852b0d2e0fc4192439b8a82000c1cd87b70fc60fac303c0ab0f110e6e2a080ab00060b641cd86030c0b23f455984d10855180e53b85e113ed0e6e1f584cd086a10ac540839b15760df41d3879d0f4a14d43d487610aea1fd41f0447da0da236a02fc3410cf641dc304820b00be11f22fdc2d9068214343ed83ed06aa070c295884d014a0cba2a0c5fb0a82000c68a45ff908e26ca16bc2d705a21ce2089c643022517ee2668541000622548a586670bf6240c875819f06fa23d22fdc31714b2293487585f786fa067a2e7c02504ed170e0148027002e148a2a0c541000620122a0c5410b86074c2e6c2d9001a1a5c35783548b8742a42a085e30006196c889914b07d60f2a2a0c54103a516fe10e81cc83a7074c18c90ae8a830b642a0851b0ad70d542a2c52d0c65150626691130006452c29fc3eb08550cbe2558707065e12a228dc6b70c6611ac3aa44b7899612da27cc535142d123e246891e80c3123c03044d78c4e497a25ac6950ad90cee336833a892f1a4c2e1447b9c2a1dfa232c5910e29116606386c0888f19b45ce43eb8bba177c4f7439b950217d455d42af8466177c42d4065855e49242fe82d505ba18bc398851100c90b2e3eb87dd05961b92120c76b027614dc223839b1fe607944d989b7048226c21cdc5cd0736099452f83eb14c5111e4f7896113e609044f6443393ee29dc4b9813b14ce28f454a40ff858a03fa098c48d096a04c2203c06d15a2026c5c991ca877f28cc47281a312c90ef60d18960874713748af435da0da287a1a3c99f13490c8e373868708c90c46392813a861b13b460942b18a7a172c2ff924a81af12847bb80d6853f1a5407f421b9a8a086c61242978ca61812139c757106e228a133ca1d0f35096e7b68273004a441a0f0c5390ad50626210853081a303445e3407d83824962001c4cd0005007624681e1084900162b183ef0015000e0028003003a01f483b818905620e8c2a086290ac508362b3856924e6002a0e5c1a1060d06261a0907705620e8c16c862923d6002c2b1413185ce2e4a002c0050006007433f807d068219ec3ed83551396101c0d2813100aa14520c0c30705c60842098c34106aa06943ed90770cf614b40e1852b02621d5c15d800b08f904c61f68845226e401c4248830825b159c0d6923c81a349c4609407d8006091432d909d086a1a0c3eb91250f3501ee28d921f089618ca02ece050fc901562768bc6800b0014001801d048a015402e8a1d00f5015633f800509ca091402a84750b62289c7548f41045a13e202ac67f003a0014272912300aa0fb41a0867b0422300203dc32310820d0483b89010745019e12d9221008e15a202ec5a50e6647c202ac1290006448c13b8615003a0ba412283b50f6e338440482330fba00046b08d751b021ebc06881cb045a41344ce89a704ce0a7a002c01d000600142b4856700aa169402e805f0006461c50e82450ee5017e326865506820d1c3ab405d803a015400285690b4a19fc00185670caa19342a082770a7e194c12292611416079c369830b061a0d3c124803d09d63384475823311d2173c47040558cfe007400180050ace1954326854104ee14fc329813100aa004c080809d00e60ec42758ce1046636545ec83bd1b1d015602e80050ad219fc2d8801d0006159c32a854100aa0fb41a082110621) (ReplayFast.packedGroup 6 0x14a4031426d89c63f4a070c2d908da18cc1498355086209b424683fd0e522f148c581e701c200f2218c35524b20cf434282cba3960b2a05ec48d0e52234c150852b03ce193467881dd0179067e0fb819f004a04945c942258b56060c276885308ea08947a042f58cf2194c32b8bde854f079c0d783bc82670e9c33885351a6e1e743d287790f521d8409982f50aea3d0c15384310bf2118c76b45b98d1e15da2d0c7ab1351154e2bf855288ff19742eb847e85a70df416985f48b2b178c0cb457d86fe15fc120450386fe140a2bbc5d712ed15c634786da8a9b467430f45418d1e41d2281c4c5158d11ee23d86ee89ef1a3c2f48ea0898b134c335835e88ff1a3c2f485a088f7466c392441d8a920df4356440583060902200c469078e47cc0ab43c788d20324872863e85ff2e4c1de81211181092e1fe87e9049618fa112cb0910722d120d5c65d044a131432e87d10f060bfc1e3400f979200d439487e90356003a1e3cae7130e3c2458241538482054c32e87cf0f46090412f8c5c844b08945a1425f8a9a097c53f43bd891a46321bacac723822a7218cc89522621882112cb35162a116c11242df958e04ec55c91fb05bd090632e8cc11571054e1be8b1481bb21dc04180b7010e007c055813d01ba140c052832d1a861fca06ec889104a216419a886080ef01dc00880210a9207dc06e80ff1da2054c2eb85df10a1054e03b84cd0a92004401081f701fe1e2c75b88890156474a06ec0dd00ee1524008802103ee1e2c07f40dd9e0201de03b85df086601dc2ef80dd015615240858a0108fe0fac16387e080ef133403b40c1891a304c5cf8bc70e0e0f1c01281f701fe107429881c30182082c200407781ba02ac03b831902a6255c21587b70a0e12b44d8866702da122445084f702920534381878c82a70374055810b06e901de055807706ea10cc8db80dd20ee0d043ed850d24ce08e4217869706a901de055815310121f5c347807682a70374483810ba0ee0d043ed850d0bf6211430240dd8a9203742ef88e30216280423f81a90fc1042e06e85df13ea236c05588090fbe1e641de40dd88f61bec23d84050156054c18c8241150a299406e8695021509063ed83410cba090428885411362255c34a91668a8302ac278c7590753199c1d4835482a702ac47d8153105911ee266847b015619742dc824112e22a4c2bb8a64848316e412044b588562aa2259c8fb063226e2256c9b7063223e223dc67f080a19ec1a085110ec6415418582e509da0f1a219c8db0632266a202c4cd015610ac055837687eb0ff47d687690d8a0054821410d86821f6c7ba810d0a290ebe4d5831513450e6e02781f686d70e6c3f942df8be20daa079c0f3019211ac16f43779552223453843158cce076a165d0330c7d0b261d38ea484ab26f418c88fe848302ac416423992060c644e04139827223d20dcc02505c608246fd416f93061712086c20506a903561a283430e3500362ca84cd021a19a41208239001a11fc34187d70f3e0ebc2858404801b04343348549001a42943f0844e801b090406a81b9001a043418a847b02de17f432685b90eca17141fb82c90e2e03240d2835504aa0b642ef899a81ab043433480d51dc212b42274239821a08e409d85d1214a460a0dcc1b903a508e6086866907ea08e434187df0f321f5c120865d08fe0ebc1bb81bd06e61aac5324239821a0b2c334824102de16e422786690cba177c34189f113da27cc11c87d687eb090416584f30866043428385b90cd20fd2256c5df14010b2e06a8a710d2a2a4450085df0c8d0a861fe8bc6821b13340864255937e11ea086c10d0596258c12a410d821a24c42a482a10bae09040b78a5880ab0ff402a41b988da1734899410d94ba035608680d5037212cc215868f0cba12b426e89710ada2992086c4b301aa177c08644b38f120b2e2ef89ea837313340e982cb096604ec0dc85d110121f5c06a865d096a15020dcc823037112ce1658317062a20243eb824101aa1a3c00685710cba0b1c23f84b28597074c1658549096a13c421542cb83a6090400686630d1e0b1c165844e8ae3453c4cd45518bc6055a25ac24110121f5c23691330bc61542259c8f3116a12d447c43f588fe113a163c2d908da18cc2f785e3052612f48bf86a0837320243ee86c30fae1ecc2eb86631c26179c16381b90c3e08b469c40d581aa11fc3c442cb8bae25f206ac0d5059619741fa831521c2266c41f813a87eb1524150878881ab1524165865d01aa0fd409d87e10cc61a74347869b089e1d3426e898487eb0b2c06a85490542198c347844f09ba294206ac2d904821a7433f854908da0cdc28485e312ba18fc1fa80d51e0e0d5425983f110121f5c2a8c383027512ce33e87bb04a6100425942cb8aa20b2c18a90e113360cc41aec5df0d450b2e12085510a9219fc165893f0cc61a3c4f585df02ce0d743d187dd099a20221aec2410a162b541ae89c68aa3090434e82d90aa215c42be85df0cc61a3c33f865d0f9e113c3d1850b097d15f64f688e30f0115c6120869d05b21544331868f0cfe19744f585df0f9e113c3d1850b15a5154600683370a120a4c3008c048a83397c54d453f88c20fa2299c4eb0e4511fe2eb847e8a1712341fe81d11a560dcc01285330aa1055e8998156893f13b4388447f8bbe27f2219c46d0bfa)) (q (ReplayFast.packedGroup 6 0x7dc017813b019a20841fd40cd97ba033469f8d2705022f72042c0ad00223dc405c801f010a13cc207810480ab00b405c9131017601543079077199d01560168087003e021402a80a78682423c67885ca80ab00b489880bb0172021c0428c1e805b00b402a913100ee054c2b78115014e067403b802d00aa054c08a91310ade029c16c807d021615242fd813101c2101c0c6820b1eda032423586350486092448289ff02b6222a0c6c30707ce135409e40e1878e11b431f82db2215029e16c807d2262042c2a480a7067a0d3c2fc84732396123c5c9818d01c224120c6c407072a011c07a4153805a0154898807713fe177c0a9818d033b0b6403e810b067a44c44ff82d90a922ae4200857f14fe0df416f418d827644c448282d900fa17ec0c68a8f09b220842bc87fd0845063689882d906aa06cc09d8a6f12f6042c563890500fa15240988a9d15720e9c267818d0be215fc10f870082a744c40858ac705b201f40538ab9065a0cf4335857f0bf211cc35b85ef0bc612f435387f70f3e200c8da8d37151e097c28591ca82630d2409840a785b201f42fd8355026e151202fc16d1539015602a802d021601dc32e854910fa017c8cc87d10f62089202fc05500ee00b4085805f0ade04542a4887d0d6a029c1b991d90481029e257864f0ca6195c4f08bde80bf015403b802d0216017c35a8077151e13040534113920a03bc4bd405f805a015408580770a9221f432e86b502a602f454e897b066a29ba02ac02d1fa6138c4f48579021601dc32e854900aa0ae406d823303920abc347914f0bd219ac3ad87ab1d1a1e8402f40559fa6138c25e810b0a92044c84c909d017e0152089cfd309c612f44f48579021615240ce824b0632044c05f424b8cf206e44f4810b05a2092a0cec679037227a408582d102163f4c2718571025219e40dc89e90af219742a4807d04960c640ce875b0f5a09cc1318f5b0dfa153a139ca2914560c9451242638a920e440f191cd083d092e085807d1fa6138c0b883f700c61472112c13b15862b1c537878713fd017e62e831d1351015609d8a8d151210444f8402d805a01dc02a805f2262152430c89cd157215f4547419d9f0e24cc29a841c820b22b40ba40a78a9221f41bf86f880bf017c016889709d212fc03b81290ade029c6a88105028e2a9c2818ab8828f41dc1a085110f96288a082c935163e06d44c54055805a225c03b84e90ade04a425f8b7d112e12fc2a48054814f04140d480a6820b3e442da81b3005a225c25f84e9025201dc2b78b7d00be029c33d851106a206e41d0827115861a046d58a3680bf00b403b889709d212fc2a481290ade2df428981a900ab21f405f8a8e805b152402a8679005a017c1a0833f020a017c1a085128267006c7dc813c820b12342b283bc814b0c8439d8fec805719e4898905b0492109c023842d0055017e01680550cf244c402f805500f327a428982a7060e029c716402d8b66015433c81b91fa612f44f485792262086403b854905d2029434e907706821f6c387860904e206ac24785110f76027c14e875908ea0c6406587cb01d2038c0169055024e33c41db886d10ce041414d819d06721d443a9873d0e6e0c8422b82ce805b11d424685490e1e1a745c9837302420e54847817b1a5600b403c83e50266098c01d888b028e1bc444e8e39033a406a099c78f08ea08941358a3502662902112c89d11be120447341ab8fb60d0483b8f7508ce1452052c05522620294097c24b0a25029602a8029067e152433c801d8a2600741de812f02f6004c4ee402993d244c4052820b048e0d547c885c500510296898854f060e0a9c2a1405580aa01dc2a480a505b206ac112867b06821f6c1f68355034a0bb40e283a10852462c42e838b056613f424f8fb90849089616c8225067a0cfc2004225814e0d52104c2d9242a2e0a0d5c2d90a920b0c0d583410fb63dd41aa41ab8a920b0c0d540a580aa01dc052867b0682017a052c549141a273432e879b0fee02920d0d07706821f6c13940a5854a1a7c563405580ee0684104805505b2069492c405584120cfc02a892b0a92144c33d817110fa06bc052830b0ca20e2c0888707009212f4214844d0cba41d4553420980aa082416c81a9044a0cf43f585f8844b06a41aa8f910a31082602a892b04120cb41a0865d0a9221f43cd87f70bce2d1c4cc895316ca132c39f420980aa174402a892b0412152443e892b0b1d08262a4887d06e610120d0c0770a9217342f5833f044a0b6492c81a1014a0c1c67882090dfa1b642e188aa8a87031406180298c221fc420180290a86248a2fcc0c9026e438c3f845eb80ee17342e881ab8a920c640d545e7886e3f2a2e8c7db0a29163e2c789e107ce0c1c82a84ae8b1f19743cd87f70a92194c6789055095e0dcc120858f158636fc55c41538a92060c0a945cd8a920b0a2e2c2a70b8a0c1a161c4ed0585171667889e08a9f479488343498bf61414064875904160d541c980250026025c0fb852d0e9210a202fc7570692017a294c2e705fd01be24682a709da1c1c3f480a71ee201ba233ce2d18ad027e24687290a22153c04f445782f604f403c878f04d607fc43683b710ce21ac14d819d1106222c7f58dd708ae3122135c0a908c209ac22e888b14310fde05a83f708ce18fa168c2d1069a091c005892280c7) (q (ReplayFast.packedGroup 6 0x253c82e84750b62017201ac1470c2a08640868512801f02ac3f9800f006a0cb411141a189da214c0ba8c13000611d42af8f4100de22720a3c147035606820dcd24b027506ae30a801d03562a844fa84cd1fb20e9c2ed87dd0f5e1c9409d88af0cce02ac22784ed174d06ce266844e835702ac00f88cd0cce133418d844e8343051c0cec01d154d061e1a087db0ba206ac7ba81af047e49620a3c18709ba196c0a38615075e076c2ed863d061d061e0a3801d138506162c2847a82fb0e24186414782fa007418a90770bc611848c08ab913fe176c30f81470f8618dc31c87ad21b9051e83b85e30c3e3a843e489cd12561e64292814682fb118400e817d0bb627fc4fc8a0109ba04ba0bec1850b2605f455d4185a302118455c848b158d05f633281da82f314f4469417580c2174c390894e829714f45e441378bb6399c8d1411b823638142b0413182d214f4229800f092a0c22097c521188e36fa096c5e92195048634786931665038e0e787fe81a7123429e8425091e080432840cd8466176c06d40cb869a08142a7401d803a032c898853b03e5032e06689e9003a032c0f9855f0ab63f4c2738679019e3f845ef82f51eaa12ba067c355040a27642a740cd82fa032e4f4801d0d7e090c44b867903720bd40fb926922a1029e1ff87f08113061410e80ce80f7022403d40a5826208741188c0e813f08743954091a32a248a014c15f17ad00764f4801d226200a483b83410c5205f41aa407b830e256a014c01d00f600a2016c19d01c500a633c853b22623f4c00f817d09ce024419f834d0266087c4dd80e1005200b2048c6790a7644c41aa82d5044a0882044c3dd12e501ee00e913102fa01ec017c9e90cf218a439a80cd005d007600e8089068241dc33c81a10c12088484780250422478a044c01d0e1e19e40d090770c1216cc35f82190fb60d047e989e90cf219fc00f82e90372225c0d58271028e144414e848d013e06cc38c80d30742032c07480a7095e024484a830b0112219c1728457100e02944078cc6814f1afc33f83191fa612f400f837303fe0484053908f07ca0224135893b02f22492044ca3b127a251200ec01d01120752046c385071a1942044cfd309ce04b47e989e90ab219e403cc38f09460e1c242402b8cbe2a1a00bc01710b9007635f801d112e00ac03c833f0a52144a03cc01d0d7e00ac44b89e90a260a9c173830705fe091c15b402b912e19e40dc86bf1fa627a400f807905b60cf419f834f069a151c099802b04a60bec32c8029894a00f447e401d825e1afc33c889700520cfc00e40778c160a94787403f826e18ba01cc00f0e521954326803880472f241fe86530c9a07742e4401f803e008c03b89c30b32007c03b897b029627fc2ef8023138600fc046813b23f614dc5fd879d0f4e1ec439785bd051e0f94044808b1d9229fa046c03f00ee007c01189c313fe07942a48ab903e602320a5c01f00ee29bc34a897b13fe2a9c482914f01af1e4c0d1408d836e16bc164403f80ee007c56180231386175c2a485970cba27fc162803f158e0dbc55c403fa0ee178c53781bd20e5007e01f81d7011a19e434584e310be02dc00f813d0172021c0108023029608441e28d2a807f19e40468689007e075c06b868b09c6008c2a48227045e008c2a481f30af208d41c8824107d604a42bc84bd06fe01a4401875d07c20f8c1ce844d02ea0e9c0e441759ab205d411688931af109062a480df0646155a11ac0230a920cdc03185090c5247cc28b83c705760382117c579097a332c47b8a8913e241b42ef8069074e19c42a987a50bc61d8419b91cd07c1075e011808d01ae19e434584e30d1215e425e8549136a255c1bf81d70bbe0d1c031822e83af26d4464811909421dd43d18d371379018e1fc806281af035c0eb814b804619e434586890af212f4241823506fe152424d87750f46052a11ac37f09361dd43b787a30ef2209c8f389f883af19e4046868b09c6035c25e81d71505089e33c850d07da0d040d481330441075e4f88a8920da2fa48f340d7811a008c06b81d6831b1de48f340d78cf21a24345857909c612f41bf80d70eea1dbc3d18779137a14d42aa91e70319075e33c868b09c6008c4da418d936e07944f941819bf63f840eb830b018604f2046cfd3007e02340c6818109cd088633c8220830327a431482d520ee19e40118549044e0a5c2898425069a0602113c679044b06bc099422183020c2a0c6c18d007e0d541a0807a843f01d46c191f483ab16b44f441cd8722073474981d519b9072e09480830002192c1428d6a81c7355c11a8bca802f43b40e380e3002e102c31f419d845a08c45e7408d807e27a433c819d05aa18a439a82f5011a00ba0cec03f0352063403dd25900f50636011817d8b6a0d3c0a9402d83b200b20a9c679020a08440e5854e820b009417189ce81c3038408241319cae089c6064105910a088460e40e1845a08741188c3081bf46dc46d40cd85ea0772042c3911fe605f42df80ce810708cc689888a8103037c1b0403f93d2008c01f4055804a0b8c4e9402f869a171c39a800a805b08448fc88a2804701dc0168875226200b405d80b9016e02b4011801f002208642a482e91fa63dfc7b884bd00aa138c092884d072e3b0c042860f20ee02e405d860f0a920204000801100460e5c45380210106) (ReplayFast.packedGroup 6 0xf0c6af40858c36279c6bb40539afe0f0c6bd404d9fa619e4297834f009a04140f880531fca10a2026cfd30a5e07044f48679069e01342a78153020a10a472c91eb018e0e3404685592496124c42e404d809a43b42b38013211e0a5a03dc129134208cc4d589a7133a0e9c2418d931af618741ac40638a2e00b2017c00f0072007c0178ab1044e0752017c039030e007c0318ab1001e09b44f4867903e6007c42d8129031e00bc1da8001101e01ec0588075035e00f203dc07b112604cc01e407b843e04cc0c8402f801e063c03d802f00f901ee00781b704da007c094818f072227a404282d5085e18a444987350d66029c0bf807a810b003c136801f10b604a40c789f70cf207cc1aa833d0bf21adc072817b027a0a5c0c880731f62005432587ff1eb602146aa4191807a00b446740e583e6009400991eb1eb601cc04e80e103960732031c039030e007c558800f13d211b4031818f0322472c1f9863f074a03920c8c3370a0a18a47838354831f14ac7e9406384da3f4c03183f7031600bc03e851c831711b414982fc830f007c2d689e9156105f68348dbe81a711ac3654039801e00e416c807d01a6169489b846b08e61ff406440d3807244c4069413189d615bc1f881290261051e0929055004a007201ac03511d9034e00f8ab08073003c08580390d7e034c27583f1025215bc09885b30a7a22bc6ca8a07028e1af41fb88d304fe2c741f2849d0ede1e0c0be85db1e8e06420becf471461051e09483f109d615bc09888af1b2a281c5be83f1017d04c6152860b1b49034e01c800f01a61afc35e806f1631034e00780390d7e042c069840713fe2b0c5638ab912f629fc8c083a708ba022c27b8b7904c22dca086ccd702be2efa069c6bf02160e2403780d3231e0a94305827724162e5a069c6bf02160e2416d918f076201bc152860b04ee034c5af8a49074e3bc2069c437079501be1c4918f021614f407b8923003a07bc06190550da100e6007806f0072042c00f88fd15662a1c267868f10b602fa037c87d0632092c84c4039801e007c1368ab0806b24b4094856f01360eec4614023821a2b0a00ec9e104d2248a007c131001e12cc00e8023006a06540694035801e007c54f4023801e00d4552400f8046003c09884dd015601bc0d4803902760954348916280df00d401182390261008e011800f02621f6c1a084dd0156061c28884f08047003c1a0813109ba02ac01a802305b20ea2011c01f155d003e09880ab09ba10d434187df028e003c011806f14021784540406f8f3211141d18a72804710ac1bb400f8a26008c098806f0156137421a86830faa3d343eb865b001e42743cd817d0276175480f843c801f04c429e800f0f6d05f60ee8a00828f0074011806f0262144c0be8003073e454c2768125173d00e60ee84328047007c037813109ba02ac00e84350b5e051c2728baf0a26008c1c8818b1e65008e27280ab0342113c1a987e100720ff4011864f0cae0a8c0df4147826202ac26e84350d061f7c3cc87d51e9a1f5c3c2806f003e07cc0c7865b003a03fc0b28147091a00e43f0879a828f06742908bf7089a1542037c18f003a01bc069c5a522ae0b6492a9137087e034c0e7861323e61ff2069cb8503de0b6489b904301a61694912925522ae03640a382090a7a22aa037c18f0262007421a806f09ca137416c81a1803e059405586830fbe1e64227812910b60efc6c0828704fa0a246b08d75210e0002037c1310156137421a86830faa3d340d0801d058604c400e801f09da0a8403789431292498c4a041a1826210d40c784dd0156007c16c86830fae1e141b5819d931e2be47848b32831f00d40988239006a04c40c780ab003a144c26e86670d061f7c0d08a8d088a2b120c7c0ab09ba199c34187df0f321f543bc8f4d0fba1ebc00f8b55169244ec7eb91e7074e0e8c1038b4f065a2cc458781fb0016003a098c1310339034e0be80d282630074098803515862ae40c7850f0766131c1d383ed13fe0d0428881a909da096c8fd8eee8263063c098801d003e2ac456389ff04322ae42c681ab027614f40ed90bd151e075c2628a7f06e60fd20edc48d03b506ae33681aa83b72ae41d389ff12f62b1c457803914fe04ac0eb808b16e506ae50792572275063e0988035003a063c5618a9d13fe086483b81a9120a178c53785b712f61aa409d91fb00d205b427d8bff0a2e29fa0c7c01d153a12242638ac712f621bc43982e914de05b46b88f9d06ea063c154846308aa0ccc0da906b0e820c7a098c035003a007c0d58ab113862b0c0ca85a512f627fc563868f03b642f454781d7088a29fc3f3813103bb175409d41db898e27fc0be830d14fe0dcc2f0845b22be2e2c20d41d7898e178422d8540839f14f426b40d99eae170406c920081a7169416c9255041244dc8f8843f01a61fbc076830104b106ae01a801d13862b0c0d5801f032a2ac20d5c01f156225ec54e8ac724aa29bc2f1816d1ae106562d283ed05b20d0438e41919676064459c82d9170a169492a853d226e07b491384d6828f0e240ca405d89da05d201ac1470b3e00d402e89f5058a27d42ed84cd096a41dc2f1829f14c9017618a8035803a2a9c00e803500ba051a086c5db13fd0176230859f097e27fc2ed82c50c4900d600e8147006a086430a801f156212342768b9f1826))))) (q (q (q (ReplayFast.packedGroup 6 0x23ba00fc01f10ca0012014c1590051007604f887080370dec7c640178cf6156403c400f975e113a002c00f000a042c00d4005805e001400b801d01fe0e7c3db8433015600b4019402f800a005c01740338cc61a3c22785e1027100be3db80ab04aa133440487d5031a12b200ec01f000a005c3f1801d0f6e02ac007802f066e14242f18505085e00cc0b98f4e80670134019402f803e001400b87e3003a003c33f846d005e14cc0e082ca805f01348e5806d086100b625e880b02e5007600b8005086608e42ed86070f6d005e0078005003a0b6403e8017060a00b42d29137102a11cc069402d860a44ac0f180ab003e2acc0b286630c06012c00f86030cc602ac017844e802f003c00e82d900fa0014055867f003e11b489b8ab3058e1004063833d0692005c1aa401d801e0014016801d006a014c055867f0cb60fc43878505015e1f5c01c909d04cd00e633f83f109d60c140f6853d124602cc823847902c200e200ec00f000a00b401a8053060a02ac21a801d213a034450e915c803b07bc0f6835b0a7a14140b789e11246007416b8523016604048ea855f0da1014e182912b03c602ac00f8ab3112a198c025c04b150e04a442d80010772136c407404ba2a6067a01ac005005a2bcc01a8039815619fc1f884350522113a01ac005005a0c14579803503da07bc05582b5086a00e450e81b2807314f42a189e5028e12ba01ac0ab003e2acc0908895085600be32d801f102613442fb88ba805b003c002867f005a00bc01a85090a0a1d640bc860b00720d5419e8685075500e63ac81c3069e032410583930b9e0afa01ac00f000a00b401780ab02ea0e2405e84bd172610d405787ed0fba0f943d78035158a2adc89d813a806b12f405787d70f661b2405787d51e9a45bc09d402f803e0014559868f155e27dc2ed802f150e216c3df80be805f007c0028aaf156600b400780ab018202f425e88090fba1ebc1888aaa805b00b40028af3093202ac2618435015e113c3eb80cd0ee23502016c02d001e00d40178a8c806b003c0168af3000a02ac33f8435005e0fc432d86830fae1e6c2ed89f0805f0e2403782db2102039c2289061086100b6002801f155e007c4fb8ab30156176c3c440058072001400dd077068219ec02a91eb1801002e075811c8013025c009804b1039001601c801b001e00142b7812900160024299802d05ba00d41f884eb00ea35440af8bd8805b01f41aa84eb067a0622004c0390036003c002800b025215bc4ff81c1038600b401a81c700020d4c1f884eb00ea00246c0813d050a0e7c6b0402d825215bc236863f07e213ac03a83ad1b3e36541e18bd88017008c563868f02262a3a002c01b00722b1c21b800f005e00b4031803305ba01b4203834d005e006c01c800f00a614244ff814f05ba01b406283b300f601dc315862d244a0fbc002840300160c1c1f3839f1b9a1ba40f38201024a07d41ee899480ef053c36381af097a0c1c72c83ef24e6129c158803d00ed01ee46b895f13c6275c1d3808b0219014e007802f05ba01b401c814f05aa006c4ff8053085e03cc4e186290a62110c28284bd0dd2077c03b806914fe25ec8fd8a3880ef252c49c892d08922542036c46d071210a43b6901d1a5d00ce03e8355067a00cc203806d08e603d48e5905d11022e4a036c0c908d6223a019c355067a01f41c483c7086200cc4ae4063805a00e400d802f00c60d342d8854b1386206411b406386aa08142d8805386aa00141f7839f220d00b61a9834f007200bc00781c1005a070c0268053035a415443d8307024a3964012889104220b9c063851c80a7003c0e181c100a611ac29780c909562c5c0cd4053801e0704319852b173e2552026c1c308da0e24214818b203a039a016c00f005e006c01c89c3038627fc56182c500ea16c42cf835300ee08dc29e80e308a5006e0078039003609b433c850d0a0e41dc1a08a3f0a9d006e007826d025200bc29d89e90cf200e400d804d00a600b4067839f1c9e156c895808d065a0cf419f8fe102f604f417183dd007a248c45e88bf1166231435c8e44805b09b429d806304da27a42bc853b00fa0d5403680e1005a47e400a809c80db19e444080730ace004c09e829680a70134007826d025200bc29d803900a6033c1cf8e4f067e04f401e88c880a7006c007826d005e14ec01c805300c708141a6820d0a9e46547d94053803600e4017853b13aa0134007826d025227a42bc8fd300fa0d54196833d00a611346c1904b00c601b40fc81cb109e036c15c826f039101b629e809101ed018e4d589ad04de269a029c32d13aa04a425e870f1c0e01ec031806d00a63ec4440864b01ee4334042406d8136032432584430dd2077c04240638aba246c15c405381ea472c03686d309fd01360c7800e805b04a4070802d1cb2036c11980cd0572072404182c50d1e17a45c887c48037003c136812913d215e4017853b0cf200e4026801b00fa0d5428b832d067a1a141658505019203d404a8833011a014c03180db0466033415c81c9058a08aa046c39f0301006e10289e90cf20d3406582ad1f6e006c1104053801e00e4017804d04da04a47e984bd0a7601f41aa8517065a0cf4342870f0596381c03d817903f2014c06d82b9039217a471187f70f66231c0ac815b1835014e0d38085011a09e4029408d9ab6) (ReplayFast.packedGroup 6 0x16e00d919e803f006c8cf8005001a245a00dc0050002007c00d89170d1a357434484bd121619343308911074e1bac1b9837f0ac2243a00dc0010036016c5e8868d1aba1a2425e8661010e249c49789210cbe120c46f80a7017a0dcc5b489291c8a0bac38640bd80020e9c3758920814f2494191857f05f1021e02d86890c9a1a3425e8d5d17a2000448388ff013223dc34789030aee229487488fc8037007c000801b11da1a346ae8689097a238433080c311cd012e7b885ec8037012c34785e10002016c3468d5d097a006c47b405b803e0004482404b803e0004482800117a2241a00fc005001a021c000865b116a23c4334801f0132240c46d85db11e61a54170804b0a0e23e40b681bd0fa21eac3a18a2106560ca409d825d05de492c47f85e30b060282025c00511e223cc170869511b6026448185db0cb6241c198856d11f2012c63d813a803f000445a8005001a021c07f912b11e623d433f80bb11b6022c0f681e3000a23c434a805b2226007c12288170275007e46d88f50cb614f45b4801f13b5016e17086950bc2196c1988cb900b631ec2f1825d037101ae00281d3242600140e989c280cf1244659401f87ca01aa000c005017a0334006866709a2294c52a8001149e007c01689eb0b120e9c5d480672322080a033c815014d000606480bd000a033452a800d14a61344000807d0932215c3bb87df21ee080c05382d909ea205403340cd817a0004065c00514b5032605e8001000a074c52d40bd80020c5c18989c3062e000409a8ab900fa001426783a7018e00b406480bd02b6032c56191811c021b5463940cb800a0b642f689ff09ea416c36a8a7f011632b2064c00515720e9c063802d24de38046ff913f2302129c5619159102a17b205ecab9074e001405e8d970bda460456140c789d615bc09480271b2901f603e831712f501f600289668003001403e8967000a2f446ae812900fa02fc34686890cc2031c0008a5514ba29641d385850bd2365c6f58da6818f00146ae807d017e04a452a89af0b1a0e9c0348d97005e2f6a062c00513d5000609484bd000a0b642f684f520b600bc0008a03140a2824061c37b06bd02fe08c8a4e80030b6427a800101162b341d38d971af615fc142827b1596356c6b7925503da036205ec02f0daa347a03ecd5d0d1a12f43448661017a04d405f8a89074e35745448129000a1c3c3e38d1f1c02056c0ac857f00fa2fb46de885b059a1bcc8ac40bf817e0e9c060c48712e902fe09a8d5d0d1a04a4002870f0f8e347c29581591b7902f61898957137a26d42418857026a0e9c18140bb800a074c48240b7800a080a051d0eb000a19a4478409d9206026600288f1013202dc05788ff11fa028c16082d505b2085446d80df03e6232483684f90b0207f43d3809d0e3e18b443f823c814702dc04c8005014616a42f680b901da18d2051c099016e02bc47e88ff0afe14d400288f10ce623240fe80a30eca178c2b987ab0f3e11f2051c005017608541cc80c3014502ee03a80af03e6038205cd12703d616a42f6864f09ce3dc47ca8110816f001448281d3001a0b6447e85a5232644dc2388f71014d0266002846d013224140e9800d05b244dc47e409988da001405b809911f902de46d88f111fe19cc05b82d911920e9c27c40b791b6177c31986350bc616a406f8552815f168c056c6890d1a193491384e6815713045f140a7800a17b40e9409f800a23c204ecca31d11015629c85f10baa09941708054813718d403885628133168c894803117a2112c89c40958252049408384a8812719742eb87d08097114c1fe804a812305a4184881c811b47c407685ec810f00148a54085970210f2013c02f1c0a0ec41308027027e0f52041caa50af62a7a015c65d005501f65448585151901ee00a812280c7018c03d83c90782305203dce6f07b6304203cc2e1135d01de374813a80df17a43378f4d0f52388c17789a880db176c8d140558662065a01fc4cf23a1000e043805521f2000c2048403016a031401f400380aa000c31a4063879e306202bc03d11920c1c376806300ae0bdc2c6806c80c724241b2890d08b62f0a02bc2f3045208ec61940038a021b3402b8055000618bc43c856124e2276403781af05b2026432c830700c501be2218087085d018e018867c80ab0154031406d923a0cc44a64063a2360a348b440558a7a021c02a806301f21082031c4390fdd015621c8b690dae14248d5400380aa17f4221800316d218bc31886d70a22024a001c0551196000c2218dcd1cba17f42b587ee8007015429e85fd00c616942bc88cb08860eb4043856700061b5c2888507085e0dcc0a286770cf61b8c3308e5d089a03844f189c900da0e9c7a18e61113e12ea036c4c713bd018e2d280630ace3d8c08f863280c71bdc038863280ab465c1b183710ace15842d28fdd232d014e0b5814903d10136002800c80970de422c8f48807339640dd87fe806b01d4076924e80670e649368fc6805f0ecc1d880b50be500b604083b0804346c436f401f80060e242b440118cce4452002c005015a004400f900d017602dc05c884900422134183883503e20d34070401f805a001400f8d25017602e405b80ad20ee0d0430782d9226e0d5429681c4805b001405c80bb003e349430992551a8e1afc01690bd01ba04c2016c0bb016e)) (q (ReplayFast.packedGroup 6 0x1040298ab1027614dc4ff85df00c63da44e587c7026a36e40af815917ca3464127825120b600ea031c2d906aa0cb42ca851a80bb014c5538ab91562016c09d8537000a27fc2ef804110ea296c2d582d914de482c170805d06aa0cb41a28343242e065c3a385e30f4244cc2fa846914fd01762d58ab913fe177c2bc834f0b6a09d402e82ed05c219cc29b81570bc6065c1c182ef0b4101767c8807d13fe29fc0e387ef0116116c674405b9572014c020805d00b6018c03f83550a3616aa03fc2d90b55018e2fe85aa80b729bc029910f15622a9c03185fd00b62b0a031caa700ba014c558887500c62b0c5538a6f00a6443c02d8ab080c70b6472e8355068a0d0c23487f114fe0f9488e405d90ea017456182d91cba17f407880d50ad606940e2405d8082014c30a85aa80a7010402985790b4a2b0c0118ab900ba01fc00289ff14b6021c9258609082a018c09a84cf074e085c30682470076031c8c7872706ad021e02080530af2169456180231572017400286e300c7001452d8415115e04d41d38dd505de0d3c382405d800a27fc52d813b14de015e132805680a7010455c85a5004600144ff8ac30af2296c53780530276482c02b4053800a2ae452d88af026a0e9c029815b02b2304436a8dbc80a700140208a5b10ea16944ff80231572014c09a84cf074e031c457807d00fe29bc02e81710a0e0e243938a9d00960c240b68d1f020636ca02ec07d000a27fc53f812b0116149c656405785c219cc29c85e500b245540cb405394de2b0c2bc800514b62a9c26f846100a604ec03f805700ba097403e85c707d2178c2a6405d85c2001403e81b507d22e243c986e30e8a2e1c177832680a7016487f86ee8083014c0208ab880a700640008875000a296c16c89ff249247ec2f68053082a04d42659249028609d42768de280a70b641aa86350c620d1415e80ed0e35012e93791a7095d010602081830096014a02dc5d700af162c03e405380120064002813500fa06d43e38dc48097002400280190036105409a84cb09da3832020c009062e2b0c00d802300961614020404b8bc6179409d8453249607b47a48dcd1eb6228a020c00900320c5c537869500fa06d402084610c3d010633987c10f861e6c3d68639171e15cc1a782ef174500c600c8009062e2b0c018804108c2008c137404180120c5c2c28ac28063002418b833114dd0066004801b003223ec18b8aa68053388c92b8724803f1a24326801b000a0b642f6863524ba03b405c84768033006c34684e70036002447d8005062626e400c85ed0d1204d43268aa10d1a1b5401783a71c0215fc54f922700862d9a00cc01b11f6002409a868d097a2a845e88aa90d1e2a944fa8a650bb620ac00c87f9150a1df420c802d15260e9c2c282a71c0100660778970801f001452840098012001400d8a508013003c01480090bbe0312004c009001e006400f80290cba1a3425e868f000a00c48b3897e80630064004800f003e00a432e868d097a1a3c002857f074e06ac14a8041006204ea020d167130100a60028a52803f003c00f4019801e006400fc0cb001b0014006914a80332f440028a5c801f003c004800500321a24346864d097a010c023801f00521b54020856080530014007801900121a34344864d0086011c00f8029082a02a4093856080531a34344864d0086046c2b081270052018a023c6890c9a006c3468bd1000a1b3c86d8561225218d404d812724d60b641a9859d069a0e7c09f80568087006c00291ab0ac2050409390d3007a3e448314019801e002400d800500d6006416c808d0c690066004800f00ba006c002847509be007c00c8043008e012c6cf805b00a240040af80b11ee231f2025c15b02b231f43798e7a8087006c5b480430096416c27683cc8097011c7978d0d08263cfa023c01b09d9006600d84750012017400c905b00822da4023805300870da42768042808f2da482d801b08ea002400286bb1f2a02d4604804b032501060238f7101d2010409380871b8205246a74087829a056469140419c12053473d4019803611d4004805d0152045400c812702c6016a00cc01b08ea00245b4804106d22b4400c405d800a293202dc0051cf6367c88486bb1c1205440aa401f88b60f42007c009003602b4035801b001e39cc04880130012137c03e81b500ba007a025c24515721614570401f801201f400d8005025202fc2778d510b6a0d4c7b98366801f002400d8005015e01ac16c91930c6a11c40254009800a006c4868009122e1324333801f09da09140074009800a006c4868bd112320024487805b122a118421d891080b7001402d80311225016e0028009121e2f4448c89110afe06aa004c0050012016c4848283244d016e002868d097a2f4448c801b121a007c22d915f010a1e4c3c885e30ece3d3402d891316d21ba41b983e5082d016e0028a0f1221007e002805b17a2007c48c405b8012001448b805b001a244c487853d244e24242f088dc803f1a6400480050036243400f890f00b6244c29e92271212075c46e405b800a175446e401f800a177c46e40098036001400f890f00b602ec277891712162434269808705b218d400485891221002646e891710222ebc78680a70bc20a244848d1108e20022053c1670cca2442043c90b121a134c32f89150b362ebc46e85db061d) (q (ReplayFast.packedGroup 6 0xe625e8009062e1a340004029809211ba011c585206d006e26c883a801f003c005c00514a2008c5508029001614f4041864d0ca626e49288cd503e607f42d68e888017002c4dc800f800a006c55380190b4e2a7c00784bd00062a8429a8a5100462a942c284e7074e04d438787c700720dcc0ff90571a3e1e940ad8108807329940148df106fa29d40e889711526005e2db816d1b65003e0018aa114a2008c552801b154e3dbc5548063074e003c267813506e6009c0258dfe801f1194542400b8052003c10c804119aa03dc229802300362a9c431800b115239643ff80390cf23f4c1bc81d9002e13f412b400b80520864007804119aa03dc4ac89f500462a941628aa1009a08c41d38eb1001630da026c00f043a0102007c023154a2a842c38219005207cc7ee88b901c601341558071001e1cac2af8854809b00a410c81f31fba22e44fa8023154a0b14550800522862942020c023154a2a842c389f5058a0864014804d1d3601042d6800511510136002821900460aac5528aa10b0e00a4528906503fa0134744800b01ee16b2026c21900462a8401480fd0b5a159c4ac800507b229440fe8e8107863072020c9f500462a941628aa11cfe003e0fe800e8047006c55380190b52008a019c313000500a65508029154a04ec4fa8a6500b21ed43d68724805327d409d801b154e001452880230b522f445548aa100aa2992011c00514a2006c55389f513722a841d384f9153e168c651811b05e1006e0028a51062e23ea008d26f1f85000e008802311fa006c1c48003097a174c02784b08007004401188fd0006006c46d809d0052241433b85bb11920b1447f83a70e1e23cc34a85db01321d3c47d8461061e2e941558b98805300444798695013a236c2ed865b099a41c4051401b8036130447b401b91fe23dc35c8033008200cc00186770b76004401988f30d2a00a400d809c8083004400188b5013a178c2f28fc720ee04ec19688f1029623cc14588f8806723fc008809d120a43dc3eb88db0bb6014a014d14d0005004600888fd0047008c00140118022240c0208029007600444818029120a196c47a800311fe236c2f08065170604ec2f181e111e500a65e880028023000c008890517a200a447a8011120a11742d3804d00b6000c47f88c9101a1c3c1d381b106820d0c0198ecb1b06110410d405b91ea0044482804d08ba23fc2d388c90af2000c7e385e30ce202843d687c30c460b1446d404d8b4e232447f81fd013d00a600889050b4e18542af8e4f000a416446488ff11e207f447a845d0af2016c09d80290bca14e4026815d11f5016e00889050b4e232447f86150abe393c00288f103fa156c47a845d0af2038c014804d08ea22bc395404d89c60f7c47b402991e6000c1eb84750a0e22d447c85b702da2ff471283d31c51000e026803b0052241c47e80031206013403b88c88053016c22680290006240c230845d11f623d427185310712174c03083b1059a023a02dc9070006016c481407786de23fa026c8ff120e000c481804d11f6017623084c7025d013602680290006240c48384e300ba23f447f80770c9e12a41b9806280ef013483e802880bb00a402684e30006240c483880d00b605d422e88f4809b00a448380031206241402688fd002213341c488ff0bd2066402e81d1027500a603b88ff005223d4001890308ba176435c84f7120d01de00189030b0a23fa014c9070006240c01488fd11ee13042dc40638b221c2a014c8f70982120c35c88ff005201760018903120e23e40be91e68053000c0bc88ff120e000c481866d0d1e04ec01487250a721eac3e6800505d623c200dc8c9026e236a001c0990006241c47a80630036017447f406ba18643f42fa401b8036168c8cf4063800623dc47a86b9120e1a3c482804d11fa006c47d837b08b622d408b88da8007026447a8907000623ec00d88fd009a23fc482866b0a6a17d42bf84e30f3a1ea41d3826d03d615d447881fd1191000e48384c7081a018c47e845b00d624142d18085088e23fc2f1832d0be2000c03b406b8d1e196c8af87930532236a031c8f511fe017e2bf82d280bb1a9447e405b91fe19b446d85db0259008e026890511fe15242bf80230bae197402d88fb11e61a54263830e80b702ac02d402392060274896802311e9016e3a788f68047008c47e837d0bba1b84479404f809e0252008c8f50bb2196c2cd80110fae014e0de88f2808316942d1803a8037006c2d2803b0b46006a01dc06b017500c601b89ae8047037c47e400180d6014c558800514b600ec563866f14de0cc400085a505b244dc92a801900fa11342f184df07d2311c353400180762b1c537800100622ae2000c0231586001452d803b158e014c558800113fe15e455c882b00ae1fdc09d87450f7a01f40bc805e8003014c558800513fe296c01d8ac70cde29fc2f08a6f06620004561845d008215e41378ab8808329fc01d8ac7000a296c33789ff00a62ac4537833100022b0c22e801909be111a000c5e10b4a0b6489b8001003247c403e8947008203c40da838080a7001452d803b158e29bc198835d13fd010634789fb0c6100ee02e804100a6016c267813b156215e443a800514b6482c01d807d10762a3c20a8135157216ac01683a705b21a5c6ef81f90ad500ee0028a5b14de0b8402d920b00ba) (ReplayFast.packedGroup 5 0x260028a55000a002c4d780090026003c00685a90b4e004452c8a5309c61194527400d800a002c4d780090002196c00684e10b4a27ac02085db21ee1f5c0de8a4a802700144b3800b135e00242bc84df0026000400686650b4a1a0c02087df0f32009a009c4df000a259c00589af001216a42d38a5914a6175c230865d1a12292a005c00504320c4c0058fb1200e01cc727807520ba005400980b30162083c0bd808912cd002e10c8313000a259c005801d007a33640348bb3027e050400980b1012d0076005803b002214ac7c880690626002401d8005082a00742d18a55006207cc1d383b3184900760078313000a3f143848a5880170c4c004803b0022001403d8129094e002c27185b51f224834107804f01c2007431682aa8017417403d84e3241a00a400283130016259c0da8213014900a6002926f20ba138c25389af026a002c4ab89b1036a12dc32489b7075a1fb2013c4df0a7d004634680270b52001c0198fd3002200d44d740118d1a009c2d185a91fa6000c014800f002207cc1898037007d00a634680270b523f4c28f802900a21a3401380030d1e168c0038fd300a60c4c4b381a313d6453c3c9405394a607f41d384c70e1e3b32028c68d004e168c0038f6f1fa6297455983a709f22802013c051000e1a342bc8f6f1fa6009c52e85e900a6294c2d389af1b7e1fec361806d13d5014e0288f6f1fa6009c52e847f000d009e001800700663f4c0134051800e00cc7e98a59006b000c013c135074e133c0138dff24de3652014c399042a419445140258d1e01bc04940118d1a16a401a400780aa014c54480070d16193c1a58fd324dd001e00880551fa629540298a890d16193c1a584a900a2000c092832f026a133c012839b13f200a46e88067000e0a146e183531bcd004602a805315121a2c327834b1fa6295434685a7137a00d4008800280ab1a347b78abb001e016453c80551556168c23a8ab7098e116c2ec8bab0a8101567e98a551ede2aec02c8a790bba197402a40599ede2aec0298a891fa62954345864f129e2aac32e89f90bbe015619d8a6880a73f4c4ba8a55090e000a019c03300aa0722019c059022a1a3401981eb0b4e1a2c3278f6f00a60d2c40d4053874e2a445468295150d00ce02c8055136a00cc029405980b23dbc07d405980a60164019805b12ad016634681eb0b4e016402dc119000501664bc897306fe018a02ac68b0c9e4722029c68b022a193c25580531fa6259a029cfd3017e000a027c0811efd013600784cb08be013431d85d90c8a41d2026c4cb116d007e2d4801e8097168c8a380af008e46ac90f40498b0a1bba020c0b71585)))) (q (q (ReplayFast.packedGroup 4 0x255c002857f003626d40168135074e06ac4cd89c50cee272c3e389b104ca377a006c00b12ae266c00689b1001e26ec005800713361f4c06b400f80120c5c0008011000e147c2d180af0a7a010c023400d8016002418b8001000e00144e08461004e176c3c987970e8a1b0c4de85850c3e178c2f489c50cee2f4435885ad13620cb49258079021d001e0058007137a002418b8001001e002c003801109c626d424184bd0cea04d41d384b90ef61dc442b8956800f001c0048317000200642d385a90af2003c00884e3001a04ec84c8013151a298402b89f08027002418b8001001e00642bc85a90b4e001c00884e3001a04ec009801b08ca25e2006c00d00120c5c000800f0022138c00c80070b4e00141fb81290766005442d83a7026a1f1c68f401580120c5c000800f0022138c25e80070ce600642d48535002a29b4546869505c21bd200ac0070032002418b8001001e003400883f70766138c2bc8005074e04d42328a6112da009454885070f8e005c541400d80120c5c000800f0022138c00c80070b52169c2bc800d155e2a1c0bb8a76801b002418b8001001e138c25e8007003216a400a8465001a29ca00aca8d00d629f2009c5390d2200ac3398a67155e0db4543400780120c5c000800f000e138c0608a88801b0df42fa91bd0045) (ReplayFast.packedGroup 3 0x40058ab7001e16ec09a8661002212f453e83a722be226c25d400f800e002418b8001001e2adc09a8673002212f41d384bb0efa1e540d18978801f00240078aab000e0014533870f0f8e04d41d38b7f12e6162c2ed89f6801f002418b8001000a1f1c38780070a3e004427384610bae197409a800f12ea25a402f83a70a6a0614170896b1bfa04ec24b82db12de074412690d30e2600f2007c009026a001c230851f036a162c53483a71bfa207c6de400d830a2aea005c00b12ae001c006813b001e270401387970d8601244de400f80120c5c00080070a3e002c007804b1375003e004800b062e00044de800d0276)) (q (ReplayFast.packedGroup 2 0x1d2c0228a68800f001c3cc81a312e9003e0048135062e0004006800b003e04ec2d48039224e198450787f90efa0e9c25d400d8016001c28f8009062e0004008800f0b4e16ec5e8864d015a004c0218461001a017400a8a78801b2aec0068585074e04ec4578f36802b001c28f804d0011004e0038009062e) (q (ReplayFast.packedGroup 1 0x3400585a9000a17b48938677003e00bc36a813b026a001c55d8a0114e20e9c1328ddf1eda0082003c009062e0004006800b003e04ec00789f9000e) (ReplayFast.packedGroup 0 0xc00483170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30984 : (runProg 6 (evenMask 217) (s30984,get4 s30984 0) p30984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h36 h43 h46 h64 h76 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s30984 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3974 u76 76) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R (R Z5207 u26 26) u86 86) u90 90),Z940,Z940⟩,⟨Z1914,Z6768,Z1914,Z1914⟩,⟨Z2855,Z7276,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4348,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1083,(R (R Z5372 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2083,Z6879,Z2083,Z2083⟩,⟨(R u28 Z3091 28),Z7494,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z5713,Z1385,Z1385⟩,⟨(R u111 Z2336 111),Z7016,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3451,Z7706,Z3451,Z3451⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4963 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1729,Z6245,Z1729,Z1729⟩,⟨Z2670,Z7124,Z2670,Z2670⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4056 u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),(R Z5266 u86 86),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,⟨(R Z2900 u64 64),Z7313,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4628,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5398 u26 26) u90 90) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u46 46),Z6900,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3233 u64 64),Z7546,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4849 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5778,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7047,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3517,Z7785,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),(R Z5063 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1768 36),Z6579,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u36 Z2686 36),Z7166,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4200 u86 86) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R (R Z5304 u86 86) u115 115),Z999,Z999⟩,⟨(R u71 Z2016 71),Z6817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z7372,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4748 u76 76) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z5414 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6924,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3328,Z7605,Z3328,Z3328⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4889 u76 76) u115 115),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u96 Z1586 96),Z5842,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2542 121),Z7068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3586,Z7844,Z3586,Z3586⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z5085 u26 26) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u36 Z1824 36),Z6725,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2758,Z7197,Z2758,Z2758⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1025,Z1025⟩,⟨(R u36 Z2047 36),Z6854,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3018,Z7454,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4774 u76 76) u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5506,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2262 36),Z6955,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3386,Z7639,Z3386,Z3386⟩⟩,⟨⟨Z564,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z564,Z564⟩,⟨(R u65 Z1689 65),Z5869,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7091,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3658⟩,⟨⟨Z859,(R Z5184 u115 115),Z859,Z859⟩,⟨(R u36 Z1842 36),Z6749,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u62 Z2792 62),Z7232,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3984 u76 76) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z945,(R (R Z5217 u86 86) u115 115),Z945,Z945⟩,⟨Z1922,Z6775,Z1922,Z1922⟩,⟨Z2866,Z7283,Z2866,Z2866⟩⟩,⟨⟨Z247,(R Z4392 u93 93),Z247,Z247⟩,⟨Z1092,(R (R (R Z5377 u26 26) u90 90) u115 115),Z1092,Z1092⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6886,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7499,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4802 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),Z5736,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2431 111),Z7025,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3471,Z7718,Z3471,Z3471⟩⟩,⟨⟨Z657,(R Z5011 u78 78),Z657,Z657⟩,⟨Z1755,Z6301,Z1755,Z1755⟩,⟨(R u36 Z2674 36),Z7145,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z979 28),(R Z5274 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6801,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2911,Z7328,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z316 7),(R Z4654 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6906,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u111 Z3254 111),Z7562,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4855 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5782 u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2485 111),Z7054,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z5069 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1776 43),Z6647,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2710,Z7173,Z2710,Z2710⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4228 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R Z5312 u86 86),Z1006,Z1006⟩,⟨(R u71 Z2022 71),Z6824,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7381,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4752 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1201,(R Z5423 u93 93),Z1201,Z1201⟩,⟨(R u43 Z2248 43),Z6928,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3352,Z7612,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z549 28),(R Z4893 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1598,(R Z5854 u115 115),Z1598,Z1598⟩,⟨Z2560,Z7074,Z2560,Z2560⟩,Z3594⟩,⟨⟨(R u1 Z814 1),Z5100,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1828 36),Z6733,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7204,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3831⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R (R Z4296 u26 26) u90 90) u115 115),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1044,(R (R (R (R Z5335 u26 26) u90 90) u93 93) u115 115),Z1044,Z1044⟩,⟨Z2059,Z6859,Z2059,Z2059⟩,⟨(R u57 Z3022 57),Z7463,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4780 u76 76) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5541 u93 93),Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u107 107),Z6977,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3413,Z7662,Z3413,Z3413⟩⟩,⟨⟨Z602,(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),Z602,Z602⟩,⟨(R u65 Z1698 65),Z6007,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7106,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3675⟩,⟨⟨Z887,Z5191,Z887,Z887⟩,⟨Z1876,Z6755,Z1876,Z1876⟩,⟨Z2830,Z7258,Z2830,Z2830⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3992 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u115 115),(R (R Z5224 u86 86) u93 93),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1928,Z6786,Z1928,Z1928⟩,⟨(R Z2876 u115 115),Z7294,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z270,Z4532,Z270,Z270⟩,⟨(R Z1101 u30 30),(R (R Z5381 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),Z6890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7510,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4808 u76 76) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5741,Z1393,Z1393⟩,⟨(R u111 Z2443 111),Z7032,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3491,Z7769,Z3491,Z3491⟩⟩,⟨⟨Z705,(R (R Z5048 u78 78) u115 115),Z705,Z705⟩,⟨(R Z1759 u100 100),Z6357,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u36 Z2678 36),Z7152,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z984 28),(R Z5290 u86 86),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z6807,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7347,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4720,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6912,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7581,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z493,(R Z4861 u76 76),Z493,Z493⟩,⟨Z1566,Z5825,Z1566,Z1566⟩,⟨(R (R Z2506 u110 110) u128 128),Z7059,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3545,Z7810,Z3545,Z3545⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6713,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R (R Z2717 u100 100) u115 115),Z7177,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4244 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1015,(R (R Z5320 u26 26) u90 90),Z1015,Z1015⟩,⟨Z2032,Z6833,Z2032,Z2032⟩,⟨(R u121 Z2957 121),Z7387,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4763 u76 76) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1213 96),Z5463,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u43 Z2252 43),Z6934,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z554 28),(R Z4899 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1640 96),Z5858,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2581,Z7078,Z2581,Z2581⟩,Z3609⟩,⟨⟨(R u65 Z843 65),Z5142,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1832 36),Z6740,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u62 Z2777 62),Z7211,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3840⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4306 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5339 u26 26) u90 90) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,Z6865,Z2072,Z2072⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7472,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1347 28),(R Z5564 u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2295,Z6988,Z2295,Z2295⟩,⟨Z3425,Z7672,Z3425,Z3425⟩⟩,⟨⟨Z615,(R (R (R Z4945 u26 26) u78 78) u90 90),Z615,Z615⟩,⟨(R u65 Z1704 65),Z6041,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z7112,Z2634,Z2634⟩,Z3708⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5198 u26 26) u86 86) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1897,Z6759,Z1897,Z1897⟩,⟨Z2836,Z7265,Z2836,Z2836⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4036 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5261 u86 86),Z970,Z970⟩,⟨(R Z1949 u46 46),Z6791,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2885,Z7300,Z2885,Z2885⟩⟩,⟨⟨(R Z295 u78 78),Z4564,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1135 7),(R (R Z5393 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6895,Z2136,Z2136⟩,⟨(R u62 Z3188 62),Z7518,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z453,(R Z4812 u76 76),Z453,Z453⟩,⟨(R u28 Z1414 28),Z5747,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u111 Z2451 111),Z7041,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3503,Z7776,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z5056 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z6505,Z1763,Z1763⟩,⟨(R u36 Z2682 36),Z7157,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z5299 u86 86),Z989,Z989⟩,⟨(R u71 Z2007 71),Z6812,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z7365,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4743 u76 76) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5410 u26 26) u90 90) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2213 43),Z6919,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3321,Z7598,Z3321,Z3321⟩⟩,⟨⟨Z531,(R Z4881 u76 76),Z531,Z531⟩,⟨(R Z1578 u32 32),Z5833,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2518 57),Z7063,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7826,Z3550,Z3550⟩⟩,⟨⟨Z780,(R (R Z5081 u26 26) u90 90),Z780,Z780⟩,⟨(R u36 Z1820 36),Z6719,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2741,Z7190,Z2741,Z2741⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1021 u92 92),(R (R Z5324 u26 26) u90 90),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2038,Z6848,Z2038,Z2038⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7405,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4767 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1226 96),Z5492,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u36 Z2257 36),Z6940,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3378,Z7623,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4907 u78 78) u93 93),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),(R Z5864 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,Z7087,Z2589,Z2589⟩,Z3620⟩,⟨⟨(R u65 Z851 65),Z5151,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1836 36),Z6744,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 Z2786 62),Z7226,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4332,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R (R Z5368 u26 26) u90 90) u115 115),Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6872,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3048 121),Z7478,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,(R Z5576 u93 93),Z1359,Z1359⟩,⟨(R (R Z2319 u46 46) u47 47),Z7009,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3443,Z7677,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R (R Z4949 u26 26) u78 78) u90 90),Z625,Z625⟩,⟨Z1720,Z6081,Z1720,Z1720⟩,⟨Z2666,Z7120,Z2666,Z2666⟩,Z3716⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R (R Z5203 u26 26) u86 86) u90 90) u115 115),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1902,Z6764,Z1902,Z1902⟩,⟨Z2849,Z7270,Z2849,Z2849⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3976 u76 76) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z5211 u86 86),Z941,Z941⟩,⟨Z1919,Z6772,Z1919,Z1919⟩,⟨Z2859,Z7278,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4356,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R (R Z5374 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6883,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R Z3092 u64 64),Z7495,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z5714,Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z7017,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3458,Z7707,Z3458,Z3458⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4975 u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1743,Z6269,Z1743,Z1743⟩,⟨Z2671,Z7138,Z2671,Z2671⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4058 u26 26) u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5267 u86 86),Z976,Z976⟩,⟨(R (R Z1971 u110 110) u118 118),Z6798,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2903 u64 64),Z7314,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4636,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5399 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z6901,Z2164,Z2164⟩,⟨(R (R Z3234 u47 47) u64 64),Z7547,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4852 u76 76),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1461,(R Z5779 u115 115),Z1461,Z1461⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7048,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3519,Z7786,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R Z5066 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u43 (R u36 Z1770 36) 43),Z6593,(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,⟨Z2703,Z7168,Z2703,Z2703⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4212 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,(R Z5307 u86 86),Z1000,Z1000⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6818,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2942 57),Z7375,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4749 u76 76) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1194,(R (R Z5415 u26 26) u90 90),Z1194,Z1194⟩,⟨(R u43 Z2245 43),Z6925,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3335,Z7606,Z3335,Z3335⟩⟩,⟨⟨(R Z545 u107 107),(R Z4890 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1588 96),(R Z5845 u115 115),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 Z2550 121),Z7069,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3589⟩,⟨⟨(R u96 Z804 96),(R (R Z5086 u26 26) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u36 Z1825 36),Z6726,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2761,Z7198,Z2761,Z2761⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4288 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1028,Z1028⟩,⟨(R u36 Z2048 36),Z6856,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3019 57),Z7455,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4777 u76 76) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5534 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z6957,Z2280,Z2280⟩,⟨Z3388,Z7641,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4926 u78 78) u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1692 65),Z5871,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7094,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3663⟩,⟨⟨Z864,(R Z5185 u115 115),Z864,Z864⟩,⟨(R u36 Z1844 36),Z6751,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2825,Z7234,Z2825,Z2825⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z948,(R Z5218 u86 86),Z948,Z948⟩,⟨Z1923,Z6777,Z1923,Z1923⟩,⟨(R Z2872 u115 115),Z7285,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z267,(R Z4420 u93 93),Z267,Z267⟩,⟨Z1095,(R (R Z5378 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u57 Z2100 57),Z6887,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7504,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4803 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),(R Z5738 u115 115),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u111 Z2435 111),Z7026,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3472,Z7721,Z3472,Z3472⟩⟩,⟨⟨Z663,(R Z5019 u78 78),Z663,Z663⟩,⟨Z1756,Z6325,Z1756,Z1756⟩,⟨Z2675,Z7146,Z2675,Z2675⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4100 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R Z5276 u86 86),Z980,Z980⟩,⟨Z1977,Z6802,Z1977,Z1977⟩,⟨Z2914,Z7337,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),Z4680,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5403 u26 26) u90 90) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6909,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3255,Z7569,Z3255,Z3255⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4856 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),Z5783,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2487 111),Z7055,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3525,Z7799,Z3525,Z3525⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5070 u86 86),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1777,Z6673,Z1777,Z1777⟩,⟨(R (R Z2713 u100 100) u115 115),Z7174,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4232 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1008,Z1008⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6827,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2948 57),Z7383,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R (R Z4754 u76 76) u93 93),Z334,Z334⟩,⟨(R Z1203 u32 32),Z5458,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u43 Z2249 43),Z6931,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,Z7613,Z3353,Z3353⟩⟩,⟨⟨Z551,(R (R Z4896 u76 76) u115 115),Z551,Z551⟩,⟨(R Z1605 u93 93),(R Z5855 u115 115),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2566,Z7075,Z2566,Z2566⟩,Z3595⟩,⟨⟨(R u1 Z817 1),(R (R Z5110 u93 93) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1829 36),Z6734,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7208,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3833⟩⟩,⟨⟨⟨Z162,(R (R Z4298 u26 26) u90 90),Z162,Z162⟩,⟨Z1046,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1046,Z1046⟩,⟨Z2064,Z6861,Z2064,Z2064⟩,⟨(R u57 Z3029 57),Z7466,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4781 u76 76) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1342 28),(R Z5547 u93 93),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6978,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3415,Z7667,Z3415,Z3415⟩⟩,⟨⟨Z605,(R (R (R Z4941 u26 26) u78 78) u90 90),Z605,Z605⟩,⟨(R u65 Z1700 65),Z6015,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7107,Z2620,Z2620⟩,Z3677⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5193 u26 26) u86 86) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1879,Z6756,Z1879,Z1879⟩,⟨Z2831,Z7259,Z2831,Z2831⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u115 115),(R (R Z5232 u86 86) u93 93),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1931,Z6787,Z1931,Z1931⟩,⟨(R Z2877 u115 115),Z7295,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z271,Z4540,Z271,Z271⟩,⟨(R Z1102 u30 30),(R (R Z5390 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),Z6892,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7514,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z436,(R Z4809 u76 76),Z436,Z436⟩,⟨(R u28 Z1402 28),Z5742,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z7037,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3498,Z7770,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5050 u78 78) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),Z6469,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2679,Z7153,Z2679,Z2679⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4126 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z985 28),(R Z5292 u86 86),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1990 7),Z6809,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7349,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5407 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2198 43),Z6913,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨(R u43 Z500 43),(R Z4862 u76 76),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1569,Z5827,Z1569,Z1569⟩,⟨Z2507,Z7060,Z2507,Z2507⟩,⟨Z3546,Z7813,Z3546,Z3546⟩⟩,⟨⟨Z758,(R (R Z5077 u26 26) u90 90),Z758,Z758⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6715,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2719,Z7181,Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4252 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R (R Z5321 u26 26) u90 90),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2033,Z6834,Z2033,Z2033⟩,⟨(R u121 Z2961 121),Z7390,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4764 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1215,Z5466,Z1215,Z1215⟩,⟨(R u36 Z2253 36),Z6937,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3373,Z7619,Z3373,Z3373⟩⟩,⟨⟨Z555,(R Z4903 u76 76),Z555,Z555⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5860,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2582,Z7081,Z2582,Z2582⟩,Z3610⟩,⟨⟨(R u65 Z845 65),(R Z5143 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1833 36),Z6741,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u62 Z2780 62),Z7214,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4307 u26 26) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),(R (R Z5363 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,Z6867,Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z7474,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1349 28),(R Z5565 u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z6990,Z2313,Z2313⟩,⟨Z3427,Z7673,Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R (R Z4946 u26 26) u78 78) u90 90),Z620,Z620⟩,⟨Z1712,Z6073,Z1712,Z1712⟩,⟨Z2635,Z7113,Z2635,Z2635⟩,Z3710⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R (R Z5200 u26 26) u86 86) u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1898,Z6760,Z1898,Z1898⟩,⟨Z2842,Z7266,Z2842,Z2842⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5262 u86 86),Z971,Z971⟩,⟨(R Z1950 u46 46),Z6792,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2888,Z7301,Z2888,Z2888⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4568,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1137 7),(R (R Z5394 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u46 46),Z6896,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7520,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4820 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),Z5750,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z7042,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3505,Z7777,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u100 100),Z6509,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2683 36),Z7158,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z990 28),(R Z5300 u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2010 71),Z6813,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2936 57),Z7366,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4745 u76 76) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5411 u26 26) u90 90) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u43 Z2214 43) u47 47),Z6920,(R (R u43 Z2214 43) u47 47),(R (R u43 Z2214 43) u47 47)⟩,⟨Z3322,Z7599,Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),(R Z4883 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1579,Z5835,Z1579,Z1579⟩,⟨(R u57 Z2521 57),Z7064,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3581,Z7828,Z3581,Z3581⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5082 u26 26) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u36 Z1821 36),Z6720,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2743,Z7194,Z2743,Z2743⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4272 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1022 u92 92),(R (R Z5325 u26 26) u90 90),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z2041 36),Z6849,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7417,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1227,Z5495,Z1227,Z1227⟩,⟨Z2258,Z6944,Z2258,Z2258⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z560 28),(R Z4915 u78 78),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1666 1),(R Z5866 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z7088,Z2590,Z2590⟩,Z3627⟩,⟨⟨(R u65 Z853 65),(R Z5167 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1837 36),Z6746,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u62 Z2787 62),Z7227,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4340,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5369 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2080,Z6873,Z2080,Z2080⟩,⟨(R u121 Z3057 121),Z7479,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R Z5582 u93 93),Z1378,Z1378⟩,⟨(R Z2320 u46 46),Z7010,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3445,Z7683,Z3445,Z3445⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4950 u26 26) u78 78) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u36 Z1723 36),Z6087,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2667,Z7121,Z2667,Z2667⟩,Z3718⟩,⟨⟨Z917,(R (R (R Z5204 u26 26) u86 86) u90 90),Z917,Z917⟩,⟨Z1903,Z6765,Z1903,Z1903⟩,⟨Z2850,Z7272,Z2850,Z2850⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3978 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5212 u86 86),Z942,Z942⟩,⟨Z1920,Z6773,Z1920,Z1920⟩,⟨Z2860,Z7279,Z2860,Z2860⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4358,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5375 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6884,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3105,Z7496,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z5730,Z1387,Z1387⟩,⟨(R u111 Z2429 111),Z7020,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3469,Z7712,Z3469,Z3469⟩⟩,⟨⟨Z653,(R Z5009 u78 78),Z653,Z653⟩,⟨Z1744,Z6271,Z1744,Z1744⟩,⟨(R u36 Z2672 36),Z7139,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,(R (R Z5272 u86 86) u115 115),Z977,Z977⟩,⟨(R (R Z1974 u110 110) u118 118),Z6799,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2904 u64 64),Z7324,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4640,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5400 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z6903,Z2166,Z2166⟩,⟨(R (R Z3235 u47 47) u64 64),Z7550,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4853 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1464,(R Z5780 u115 115),Z1464,Z1464⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7049,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3521,Z7789,Z3521,Z3521⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5067 u86 86),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u36 Z1771 36),Z6633,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2705,Z7169,Z2705,Z2705⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R Z5308 u86 86),Z1002,Z1002⟩,⟨(R u71 Z2019 71),Z6822,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),Z7377,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4750 u76 76) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R (R Z5416 u26 26) u90 90),Z1195,Z1195⟩,⟨(R u43 Z2246 43),Z6926,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3337,Z7607,Z3337,Z3337⟩⟩,⟨⟨Z547,(R Z4891 u76 76),Z547,Z547⟩,⟨(R u96 Z1589 96),Z5850,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2551 121),Z7070,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3591⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5087 u26 26) u90 90),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u36 Z1826 36),Z6731,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7200,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4292 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1032,Z1032⟩,⟨Z2054,Z6857,Z2054,Z2054⟩,⟨(R u57 Z3020 57),Z7461,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4778 u76 76) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5539 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6965,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3390,Z7654,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4931 u78 78) u86 86),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1694 65),Z5872,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u122 122),Z7100,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3670⟩,⟨⟨Z877,(R Z5186 u115 115),Z877,Z877⟩,⟨Z1871,Z6752,Z1871,Z1871⟩,⟨Z2826,Z7242,Z2826,Z2826⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R Z5219 u86 86),Z954,Z954⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,⟨(R Z2873 u115 115),Z7288,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z268,Z4516,Z268,Z268⟩,⟨(R Z1098 u30 30),(R (R Z5379 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z6888,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7506,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4806 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),Z5739,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u111 Z2437 111),Z7027,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3473,Z7728,Z3473,Z3473⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5039 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1757,Z6327,Z1757,Z1757⟩,⟨(R u36 Z2676 36),Z7147,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3741⟩⟩,⟨⟨⟨Z35,(R Z4108 u78 78),Z35,Z35⟩,⟨(R u28 Z981 28),(R (R Z5287 u86 86) u115 115),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),Z6804,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2923,Z7339,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z318 71),(R Z4698 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5404 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),Z6910,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u111 Z3256 111),Z7572,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4857 u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,Z5785,Z1553,Z1553⟩,⟨(R u111 Z2489 111),Z7056,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3531,Z7801,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z5072 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6675,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2715 u100 100) u115 115),Z7175,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4236 u86 86) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,(R (R Z5316 u26 26) u90 90),Z1009,Z1009⟩,⟨Z2030,Z6831,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7384,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4758 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,(R Z5459 u115 115),Z1205,Z1205⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6932,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨Z3355,Z7614,Z3355,Z3355⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4897 u76 76) u115 115),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5856 u115 115),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2570,Z7076,Z2570,Z2570⟩,Z3596⟩,⟨⟨(R u1 Z823 1),Z5138,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1830 36),Z6736,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2771 u125 125),Z7209,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4300 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1047,(R (R (R Z5337 u26 26) u90 90) u93 93),Z1047,Z1047⟩,⟨Z2070,Z6863,Z2070,Z2070⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7468,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4782 u76 76) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1343 28),(R Z5550 u93 93),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6980,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3422,Z7668,Z3422,Z3422⟩⟩,⟨⟨Z609,(R (R (R Z4942 u26 26) u78 78) u90 90),Z609,Z609⟩,⟨(R u65 Z1701 65),Z6029,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z7110,Z2623,Z2623⟩,Z3696⟩,⟨⟨Z894,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z894,Z894⟩,⟨Z1893,Z6757,Z1893,Z1893⟩,⟨Z2833,Z7263,Z2833,Z2833⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u115 115),(R Z5258 u86 86),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1937,Z6788,Z1937,Z1937⟩,⟨Z2878,Z7298,Z2878,Z2878⟩⟩,⟨⟨Z286,Z4552,Z286,Z286⟩,⟨Z1129,(R (R Z5391 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6893,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7515,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R Z4810 u76 76),Z440,Z440⟩,⟨(R u28 Z1403 28),(R Z5745 u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z7038,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3500,Z7771,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R Z5052 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1761 u100 100),Z6471,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2680 36),Z7154,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4128 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),(R Z5295 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),Z6810,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7363,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4735 u26 26) u76 76) u78 78) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5408 u26 26) u90 90) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u43 Z2210 43) u47 47),Z6916,(R (R u43 Z2210 43) u47 47),(R (R u43 Z2210 43) u47 47)⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩,⟨⟨(R u43 Z503 43),(R Z4866 u76 76),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1574 u32 32),(R Z5830 u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7823,Z3547,Z3547⟩⟩,⟨⟨Z771,(R (R Z5078 u26 26) u90 90),Z771,Z771⟩,⟨(R (R Z1817 u107 107) u115 115),Z6716,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2735,Z7182,Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨Z87,(R (R Z4254 u26 26) u90 90),Z87,Z87⟩,⟨(R Z1018 u92 92),(R (R (R Z5322 u26 26) u90 90) u115 115),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z2035 36),Z6835,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2962 121),Z7393,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4765 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1217 96),(R Z5468 u115 115),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2254,Z6938,Z2254,Z2254⟩,⟨Z3375,Z7621,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4904 u78 78) u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5861,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2584,Z7083,Z2584,Z2584⟩,Z3611⟩,⟨⟨(R u65 Z847 65),Z5145,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1834 36),Z6742,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u62 Z2781 62),Z7220,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4308 u26 26) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5366 u26 26) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),Z6869,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7475,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z386,(R (R (R Z4788 u26 26) u76 76) u90 90),Z386,Z386⟩,⟨Z1352,(R Z5566 u93 93),Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u47 47),Z7002,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3428,Z7674,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R (R (R Z4947 u26 26) u78 78) u90 90) u115 115),Z621,Z621⟩,⟨(R u36 Z1715 36),Z6077,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2637,Z7114,Z2637,Z2637⟩,Z3712⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5201 u26 26) u86 86) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1899,Z6762,Z1899,Z1899⟩,⟨Z2846,Z7267,Z2846,Z2846⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4042 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R Z5264 u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1951,Z6793,Z1951,Z1951⟩,⟨Z2894,Z7308,Z2894,Z2894⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4576,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),(R (R Z5395 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u46 46),Z6897,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3211,Z7533,Z3211,Z3211⟩⟩,⟨⟨Z462,(R (R (R Z4821 u76 76) u93 93) u115 115),Z462,Z462⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),Z5766,(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨(R u111 (R Z2453 u107 107) 111),Z7045,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3506,Z7780,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5059 u86 86) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z6511,Z1765,Z1765⟩,⟨Z2684,Z7159,Z2684,Z2684⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4192 u26 26) u86 86) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,(R Z5301 u86 86),Z993,Z993⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6814,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2938 57),Z7370,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4746 u76 76) u78 78) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5412 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z6921,Z2242,Z2242⟩,⟨Z3325,Z7603,Z3325,Z3325⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4886 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u96 Z1584 96),Z5837,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2538 121),Z7066,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3583,Z7832,Z3583,Z3583⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5083 u26 26) u90 90) u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u36 Z1822 36),Z6723,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2744,Z7195,Z2744,Z2744⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5326 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u36 Z2042 36),Z6850,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7428,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4769 u76 76) u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1228 96),Z5496,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z2259 36),Z6951,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3384,Z7632,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4916 u78 78) u115 115),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1672 1),(R Z5867 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z7089,Z2596,Z2596⟩,Z3653⟩,⟨⟨(R u65 Z854 65),Z5175,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1838 36),Z6747,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 Z2789 62),Z7229,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4342,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1080,(R (R Z5370 u26 26) u90 90),Z1080,Z1080⟩,⟨(R Z2081 u100 100),Z6874,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3069 u107 107) u115 115),Z7481,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5586 u93 93),Z1379,Z1379⟩,⟨(R u111 Z2332 111),Z7011,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3446,Z7699,Z3446,Z3446⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4951 u26 26) u78 78) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u36 Z1724 36),Z6155,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2668,Z7122,Z2668,Z2668⟩,Z3719⟩,⟨⟨Z926,(R (R (R Z5205 u26 26) u86 86) u90 90),Z926,Z926⟩,⟨Z1905,Z6766,Z1905,Z1905⟩,⟨Z2853,Z7273,Z2853,Z2853⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3982 u76 76) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,(R Z5216 u86 86),Z943,Z943⟩,⟨Z1921,Z6774,Z1921,Z1921⟩,⟨Z2865,Z7281,Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4364,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1089,(R (R Z5376 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u57 Z2091 57),Z6885,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7497,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),Z5732,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u111 Z2430 111),Z7022,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3470,Z7713,Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z5010 u78 78),Z654,Z654⟩,⟨Z1746,Z6297,Z1746,Z1746⟩,⟨Z2673,Z7141,Z2673,Z2673⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4064 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z978 28),(R Z5273 u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6800,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2910,Z7326,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z315 7),Z4648,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6905,Z2177,Z2177⟩,⟨(R Z3237 u47 47),Z7552,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4854 u76 76) u115 115),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1469 u30 30),(R Z5781 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7052,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3522,Z7792,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5068 u86 86) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z6639,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨Z2707,Z7172,Z2707,Z2707⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4224 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R Z5310 u86 86),Z1003,Z1003⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6823,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2945 57),Z7378,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4751 u76 76) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,(R (R Z5417 u26 26) u90 90),Z1198,Z1198⟩,⟨(R u43 (R u36 Z2247 36) 43),Z6927,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4892 u76 76),Z548,Z548⟩,⟨Z1597,Z5852,Z1597,Z1597⟩,⟨(R Z2556 u115 115),Z7073,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3593⟩,⟨⟨Z811,Z5092,Z811,Z811⟩,⟨(R u36 Z1827 36),Z6732,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7203,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R (R Z4295 u26 26) u90 90) u115 115),Z141,Z141⟩,⟨Z1038,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1038,Z1038⟩,⟨Z2058,Z6858,Z2058,Z2058⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7462,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4779 u76 76) u86 86) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5540 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6976,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3412,Z7661,Z3412,Z3412⟩⟩,⟨⟨Z599,(R (R (R Z4937 u26 26) u78 78) u90 90),Z599,Z599⟩,⟨(R u65 Z1695 65),Z6005,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7101,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3672⟩,⟨⟨(R Z885 u26 26),Z5187,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1873,Z6753,Z1873,Z1873⟩,⟨Z2827,Z7244,Z2827,Z2827⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3990 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z5221 u86 86),Z964,Z964⟩,⟨Z1925,Z6780,Z1925,Z1925⟩,⟨(R Z2874 u115 115),Z7293,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z269,Z4524,Z269,Z269⟩,⟨(R Z1100 u30 30),(R (R Z5380 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),Z6889,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7508,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4807 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),Z5740,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u111 Z2441 111),Z7029,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3489,Z7732,Z3489,Z3489⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5046 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1758,Z6341,Z1758,Z1758⟩,⟨Z2677,Z7148,Z2677,Z2677⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4120 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R Z5289 u86 86),Z982,Z982⟩,⟨(R u7 Z1984 7),Z6806,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7346,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4712,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5405 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6911,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u111 Z3257 111),Z7576,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4858 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1564,Z5787,Z1564,Z1564⟩,⟨Z2498,Z7057,Z2498,Z2498⟩,⟨Z3534,Z7808,Z3534,Z3534⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5073 u26 26) u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6695,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2716 u100 100) u115 115),Z7176,(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1012,(R (R Z5317 u26 26) u90 90),Z1012,Z1012⟩,⟨(R u36 Z2031 36),Z6832,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2956 121),Z7386,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4762 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u32 32),Z5461,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u43 (R u36 Z2251 36) 43),Z6933,(R u43 (R u36 Z2251 36) 43),(R u43 (R u36 Z2251 36) 43)⟩,⟨Z3357,Z7616,Z3357,Z3357⟩⟩,⟨⟨Z553,(R Z4898 u76 76),Z553,Z553⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5857,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2576,Z7077,Z2576,Z2576⟩,Z3608⟩,⟨⟨(R u65 Z840 65),Z5141,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),Z6737,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 Z2774 62),Z7210,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4305 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1049,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1049,Z1049⟩,⟨Z2071,Z6864,Z2071,Z2071⟩,⟨(R u57 Z3031 57),Z7469,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4783 u76 76) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1346 28),(R Z5563 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6986,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3424,Z7669,Z3424,Z3424⟩⟩,⟨⟨Z611,(R (R (R Z4944 u26 26) u78 78) u90 90),Z611,Z611⟩,⟨(R u65 Z1703 65),Z6031,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7111,Z2632,Z2632⟩,Z3707⟩,⟨⟨Z906,(R (R (R Z5197 u26 26) u86 86) u90 90),Z906,Z906⟩,⟨Z1894,Z6758,Z1894,Z1894⟩,⟨Z2834,Z7264,Z2834,Z2834⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4030 u76 76) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u115 115),(R Z5260 u86 86),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1945 u46 46),Z6789,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2881,Z7299,Z2881,Z2881⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4560,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1132 7),(R (R (R Z5392 u26 26) u90 90) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u107 107),Z6894,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),Z7516,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z447,(R Z4811 u76 76),Z447,Z447⟩,⟨(R u28 Z1404 28),(R Z5746 u115 115),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z7040,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3501,Z7774,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R Z5055 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1762 u100 100),Z6489,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2681,Z7156,Z2681,Z2681⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z988 28),(R Z5296 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),Z6811,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z7364,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4736 u76 76) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5409 u26 26) u90 90) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u43 Z2212 43) u47 47),Z6918,(R (R u43 Z2212 43) u47 47),(R (R u43 Z2212 43) u47 47)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z4877 u76 76),Z514,Z514⟩,⟨(R Z1577 u32 32),(R Z5831 u115 115),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2512 57),Z7062,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,Z7825,Z3548,Z3548⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5080 u26 26) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1819 36),Z6717,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2740,Z7184,Z2740,Z2740⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4256 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1020 u92 92),(R (R Z5323 u26 26) u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2036 36),Z6837,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2963 121),Z7398,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4766 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1225 96),Z5471,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u36 Z2256 36),Z6939,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3376,Z7622,Z3376,Z3376⟩⟩,⟨⟨Z557,(R (R (R Z4905 u26 26) u78 78) u90 90),Z557,Z557⟩,⟨Z1659,Z5862,Z1659,Z1659⟩,⟨Z2586,Z7084,Z2586,Z2586⟩,Z3613⟩,⟨⟨(R u65 Z849 65),Z5146,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1835 36),Z6743,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u62 Z2783 62),Z7221,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R (R Z4312 u26 26) u90 90),Z194,Z194⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5367 u26 26) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),Z6870,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3045 121),Z7477,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z387,(R (R (R Z4789 u26 26) u76 76) u90 90),Z387,Z387⟩,⟨Z1358,(R Z5573 u93 93),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u47 47),Z7003,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3441,Z7676,Z3441,Z3441⟩⟩,⟨⟨Z623,(R (R (R Z4948 u26 26) u78 78) u90 90),Z623,Z623⟩,⟨Z1717,Z6079,Z1717,Z1717⟩,⟨Z2638,Z7117,Z2638,Z2638⟩,Z3713⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5202 u26 26) u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1900,Z6763,Z1900,Z1900⟩,⟨Z2848,Z7268,Z2848,Z2848⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4048 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z5265 u86 86),Z973,Z973⟩,⟨Z1957,Z6794,Z1957,Z1957⟩,⟨(R Z2899 u64 64),Z7309,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4588,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z5397 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),Z6899,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7540,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4822 u76 76) u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),Z5772,(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2454,Z7046,Z2454,Z2454⟩,⟨Z3515,Z7782,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z733 71),(R Z5062 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1766 36),Z6577,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u36 Z2685 36),Z7163,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4196 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z5302 u86 86),Z997,Z997⟩,⟨(R u71 Z2013 71),Z6816,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z7371,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4747 u76 76) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R (R Z5413 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u43 Z2243 43),Z6923,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3326,Z7604,Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4887 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u96 Z1585 96),Z5840,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2541 121),Z7067,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3585,Z7833,Z3585,Z3585⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z5084 u26 26) u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u36 Z1823 36),Z6724,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2757,Z7196,Z2757,Z2757⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4276 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1024,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1024,Z1024⟩,⟨Z2044,Z6851,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7438,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4773 u76 76) u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u86 86),Z5503,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u36 Z2260 36),Z6953,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3385,Z7637,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z563 28),(R Z4919 u78 78),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1680,(R Z5868 u115 115),Z1680,Z1680⟩,⟨Z2602,Z7090,Z2602,Z2602⟩,Z3656⟩,⟨⟨(R u65 Z856 65),Z5176,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1839 36),Z6748,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u62 Z2790 62),Z7231,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4344,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5371 u26 26) u90 90),Z1082,Z1082⟩,⟨(R Z2082 u100 100),Z6876,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3071,Z7490,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4794 u26 26) u76 76) u90 90) u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1384,(R Z5712 u115 115),Z1384,Z1384⟩,⟨(R u111 Z2334 111),Z7014,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3447,Z7705,Z3447,Z3447⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4961 u78 78) u115 115),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u36 Z1726 36),Z6205,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2669 36),Z7123,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3721⟩,⟨⟨Z938,(R (R (R Z5206 u26 26) u86 86) u90 90),Z938,Z938⟩,⟨Z1911,Z6767,Z1911,Z1911⟩,⟨Z2854,Z7274,Z2854,Z2854⟩,Z3914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30984 ok30984)
