import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36064 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 121506840682637) (lf 7895909108658213191704) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172895966150788) (lf 1026932872340865100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 8191327221019652587528) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155211) (lf 3375461) (lf 1155211) (lf 1155211)) (node (lf 8412526040113556504708) (lf 8855473066865280729112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939107644646129676) (lf 138000521404464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 7969741118750436147220) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 1116976278524854279) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 7822230229749414133804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400632900) (lf 1130496975293464602) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13651122103079349665842) (lf 7969903251635556663322) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 48930482233367) (lf 1035930175722176523) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638710399027) (lf 8486457135990288580660) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241869901) (lf 1130514570298343492) (lf 6241869901) (lf 6241869901)) (node (lf 7986733119) (lf 8560181059691454447664) (lf 7986733119) (lf 7986733119)))) (node (node (node (lf 1335431) (lf 3211583) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 9150359763266782461976) (lf 6375858207) (lf 6375858207)) (node (lf 14564253893) (lf 116555346821204) (lf 14564253893) (lf 14564253893)) (node (lf 128108608643239) (lf 7453178237092054122508) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046750217) (lf 6862999529118679597084) (lf 7046750217) (lf 7046750217)) (node (lf 5436465223) (lf 1130522262853320712) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 8559982887014198624278) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190542357) (lf 1116978477548142603) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 918828888023990316) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1130514567882424352) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 8560199065293870940192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119307280507017) (lf 1117004866834595916) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094009373) (lf 1026919678201331764) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1130525566220091472) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 1044949469739221054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 725166411895472272) (lf 837753100688637976) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15638143113) (lf 1117010363385856086) (lf 15638143113) (lf 15638143113)) (node (lf 1908841) (lf 8191120057635816423436) (lf 1908841) (lf 1908841))) (node (node (lf 1433739) (lf 3506553) (lf 1433739) (lf 1433739)) (node (lf 90068884532267570048622602) (lf 9150422815860589019164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 1103500665357533196) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 972859988790198294) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 1116987274648551468) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 94565114265644) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1130512369261789222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 8560262117887677497380) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 126452897726554) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644392003) (lf 8855392020763685584954) (lf 6644392003) (lf 6644392003)) (node (lf 1585318752055656528) (lf 5534689829625983565832) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3244303) (lf 8191291226307494019142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 8855392002071987912728) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1080990361923141722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145191) (lf 6272586620770541846548) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288604689) (lf 702645114081869848) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 8855401011470265925660) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 1130488178931875862) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 6125039693076896153626) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777031044749778950) (lf 1035926877187244043) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1098977826827436180) (lf 8412553066105004310580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043033) (lf 1130534359763107882) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 8560181056392919564330) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 126453166194790) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940561512599404548) (lf 9150666026733141884986) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007363) (lf 8191093033839028895752) (lf 15504007363) (lf 15504007363)) (node (lf 3391773) (lf 8191327260602071187536) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 548875) (lf 548875)) (node (lf 990878240020267148) (lf 702645111867277336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 8855473095452583051340) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003056068993060733092) (lf 6124985642184786214924) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 10847144907794593103878) (lf 9150666008041444212760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 138003608412254) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 936830091722735636) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 774704900767711243) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 8486313016404165951532) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785989) (lf 1130512368456482842) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007251) (lf 8191327230915257237530) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 1080966174479351866) (lf 2214797333) (lf 2214797333)) (node (lf 34638576050203) (lf 963869282344288308) (lf 34638576050203) (lf 34638576050203)) (node (lf 761885) (lf 1130517868967493702) (lf 761885) (lf 761885)) (node (lf 210014640521278) (lf 8191327243009885143088) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 10671579287) (lf 7896017195049270280216) (lf 10671579287) (lf 10671579287)) (node (lf 15638077639) (lf 8855464092651374805076) (lf 15638077639) (lf 15638077639)) (node (lf 128108608413863) (lf 6272613637970259607564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046286980976582794) (lf 3457393) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 860197) (lf 810733700873879580) (lf 860197) (lf 860197)) (node (lf 6375989323) (lf 1130484879725854732) (lf 6375989323) (lf 6375989323)) (node (lf 7584210991) (lf 8560009908611962896406) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 810742500255236140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703057) (lf 8855355984270085161004) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 1130534359092019232) (lf 119311441748119) (lf 119311441748119)) (node (lf 958517) (lf 8560289137286418513952) (lf 958517) (lf 958517))) (node (node (lf 7969714099905612644488) (lf 116557561413716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1432179320012783646) (lf 8855473082258443518004) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122609909481630) (lf 1130525566756962392) (lf 122609909481630) (lf 122609909481630)) (node (lf 3383707) (lf 1071978764487606334) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 3422904355) (lf 7896125281440327368728) (lf 3422904355) (lf 3422904355)) (node (lf 1044953874094915720) (lf 9150611998930776129622) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 66528037642343) (lf 7674755338759085572108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695879) (lf 3391869) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 918820093004709916) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 1130488178797658132) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 8560181045397803286550) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 918833289090400308) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466515) (lf 1026915280154820652) (lf 1466515) (lf 1466515)) (node (lf 48934106603545) (lf 1130525563401519142) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023655) (lf 7305676356389798494246) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 131950724382810) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 1035930175722438714) (lf 15235326147) (lf 15235326147)) (node (lf 1585317652275527712) (lf 8191020976244990836744) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3178773) (lf 8560262136579375169606) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 963853890255241240) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163810721930) (lf 1117024657037197402) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712016101) (lf 8559982885914686996500) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715085) (lf 810731499300257803) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238059478307651620) (lf 1116978477548650524) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107210014928) (lf 7969714100451206758426) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429659287) (lf 98963160465419) (lf 14429659287) (lf 14429659287)) (node (lf 11946737814) (lf 9150422829054728552500) (lf 11946737814) (lf 11946737814)) (node (lf 16711884953) (lf 1130517867491098672) (lf 16711884953) (lf 16711884953)) (node (lf 1711431637323710524) (lf 8560199070791429079082) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85837127537679366701088780) (lf 1117019160754192486) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264581) (lf 7453232278088559411208) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178785) (lf 8560289168072744091736) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 6862963498122637312024) (lf 2214846487) (lf 2214846487)) (node (lf 14430036163) (lf 9150666036628746534988) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616135) (lf 7969660049559096819724) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 1130493675550572552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 8191291198819703324692) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 918820095219302428) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 7527109346167288709164) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1130525562596212762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023635) (lf 8191093047033168429088) (lf 2023635) (lf 2023635))) (node (node (lf 2214797321) (lf 954875280517398604) (lf 2214797321) (lf 2214797321)) (node (lf 137451504287898) (lf 8855401024664405458996) (lf 137451504287898) (lf 137451504287898)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 936856480001851454) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 810731502924365848) (lf 2214830105) (lf 2214830105)) (node (lf 14564335813) (lf 9150621005030519259220) (lf 14564335813) (lf 14564335813)) (node (lf 131407143297191) (lf 8191075021639542636556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (node (lf 7046832137) (lf 8855247889082935050268) (lf 7046832137) (lf 7046832137)) (node (lf 7449862223) (lf 1130493675819008012) (lf 7449862223) (lf 7449862223)) (node (lf 7449927759) (lf 8781415873493153955862) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108257235091) (lf 954857688331354156) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 8412670155297269645356) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631495) (lf 1130512369127571492) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 8560036937906308562980) (lf 2007221) (lf 2007221))) (node (node (lf 972865490711117960) (lf 1080980468130512980) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 2097312) (lf 9150666023434607001652) (lf 2097312) (lf 2097312)) (node (lf 122609909481630) (lf 1044957167193227358) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260681) (lf 8191327254005001420868) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 918817893981454360) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 1080981565830152278) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161893) (lf 8781587004781436207116) (lf 7584161893) (lf 7584161893))) (node (node (lf 7600842271574581133446) (lf 3506557) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 837764100167843978) (lf 954848888949997596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436448785) (lf 1130500273425743892) (lf 5436448785) (lf 5436448785)) (node (lf 13577312605488510795824) (lf 8560226081394077073430) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7822230220957885309074) (lf 954862086377865268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187605) (lf 9150620983040286703660) (lf 3557187605) (lf 3557187605)) (node (lf 5973385241) (lf 138000118300714) (lf 5973385241) (lf 5973385241)) (node (lf 8121032793) (lf 8560081975002093977638) (lf 8121032793) (lf 8121032793))) (node (node (lf 837756402579759242) (lf 125353654567012) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14161633475) (lf 1026922976736215098) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 5903651732698609958920) (lf 6778806339) (lf 6778806339)) (node (lf 3227927) (lf 8781695123058330501190) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10268778629) (lf 3318163) (lf 10268778629) (lf 10268778629)) (node (lf 99517413499013) (lf 83569997987864) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132727140427) (lf 1117018059967381604) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076604459) (lf 7453205263087864905748) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 954846693215076376) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 1035913683316555804) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130514567211335702) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464106941382832) (lf 6493992588950267789338) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7895918115861830975622) (lf 1080962875944468532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16510140566) (lf 8412634130898297126964) (lf 16510140566) (lf 16510140566)) (node (lf 50033349713947) (lf 138001863180350) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105589) (lf 8781623050071129653290) (lf 2105589) (lf 2105589))) (node (node (lf 85837127663781805736230924) (lf 1117024657037197319) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369609413) (lf 963882476483821644) (lf 15369609413) (lf 15369609413)) (node (lf 59930162274341) (lf 6494019600652427411464) (lf 59930162274341) (lf 59930162274341)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 774702704831594520) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 963886875604074580) (lf 15503909063) (lf 15503909063)) (node (lf 65428391780423) (lf 6125012663782550487052) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552868493) (lf 3441003) (lf 112711552868493) (lf 112711552868493)) (node (lf 401447) (lf 8486276978811053899804) (lf 401447) (lf 401447)) (node (lf 8707854107422429315212) (lf 1130512367248523272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 8781623037976501747732) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 1035913683047514123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 837764095804915756) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 1130496975696117792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056371) (lf 8191237162221244547104) (lf 2056371) (lf 2056371))) (node (node (lf 84122774184073) (lf 1035940073810214988) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124077) (lf 98963160776756) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 972888576092618814) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 10805829785) (lf 7822257240352062128152) (lf 10805829785) (lf 10805829785)) (node (lf 14564237449) (lf 1026938369496268886) (lf 14564237449) (lf 14564237449)) (node (lf 8781695141208057757862) (lf 8191093036038052151308) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302673) (lf 3408249) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8412553052910864777244) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 137998105034764) (lf 16040730831) (lf 16040730831)) (node (lf 131957436235982) (lf 8191147084731138834454) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 86321931657349) (lf 1035922481624170540) (lf 86321931657349) (lf 86321931657349)) (node (lf 1080961229026328720) (lf 8412679162496524402732) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8191327264458147414166) (lf 1130496976098770982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 972867685371592740) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029725442067) (lf 1035945568885194763) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 9150503897146556252218) (lf 4765294659) (lf 4765294659)) (node (lf 6376071201) (lf 1130534363923857512) (lf 6376071201) (lf 6376071201)) (node (lf 3260685) (lf 8781695121958818873412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 954846689926742040) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 125351439925338) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506789404901) (lf 8781695091172493295628) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350187) (lf 8855392004271011168284) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948559) (lf 1130517865612050452) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 8781623039076013375510) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 98965375369268) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 7527109350565335220276) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043093) (lf 1130517867088445482) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315284712) (lf 8781650069469870669862) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888236565) (lf 1117018059967332359) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 8855473085556978401338) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 6125057697579801018376) (lf 6913024035) (lf 6913024035)) (node (lf 3195163) (lf 8560262138778398425162) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106507) (lf 3473761) (lf 106507) (lf 106507)) (node (lf 810742502000967812) (lf 1026904285038542872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162629) (lf 9150666050922397696102) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535279146) (lf 8560009907512451268628) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14027202705) (lf 83571944275992) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 1116978477548781596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 963886882651390098) (lf 1130534358420930582) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974931) (lf 999883785980330010) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 954865384912748602) (lf 1677910037) (lf 1677910037)) (node (lf 8120606745) (lf 9150503893848021368884) (lf 8120606745) (lf 8120606745)) (node (lf 12765561280206010400794) (lf 138003205521470) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1941725) (lf 1071953475719905328) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 6641530511643681980440) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 1035940071327088716) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304034852) (lf 7969786148149640167432) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195179))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 548869) (lf 548869)) (node (lf 720662262378037388) (lf 702645110793535512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 8855464088253328293964) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 8781623031379431981064) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269899) (lf 3391845) (lf 1269899) (lf 1269899)) (node (lf 1026919682631049348) (lf 9150620972045170425880) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 100344827939109294114897932) (lf 16845283390) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 8781397857995132813332) (lf 7315742797) (lf 7315742797))) (node (node (lf 3422773267) (lf 1116976278524854283) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1130500273828397082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023669) (lf 8191264180520473935898) (lf 2023669) (lf 2023669))) (node (node (lf 1677910025) (lf 1035930178205564986) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399019) (lf 954862084163272756) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869853) (lf 1130525565414785092) (lf 6241869853) (lf 6241869853)) (node (lf 7449862207) (lf 8560199074089963962416) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1597575) (lf 3244351) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 6862999526919656341528) (lf 10805829787) (lf 10805829787)) (node (lf 15637995717) (lf 1117009263874228308) (lf 15637995717) (lf 15637995717)) (node (lf 131407277777095) (lf 7674539165976971395084) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 401445) (lf 7527082315773431414812) (lf 401445) (lf 401445)) (node (lf 6376005711) (lf 1130525561388253192) (lf 6376005711) (lf 6376005711)) (node (lf 7584211051) (lf 7674566193072293806102) (lf 7584211051) (lf 7584211051))) (node (node (lf 46732801155093) (lf 1116978478823964700) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071953480082866342) (lf 8412634126500250615852) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232641372183) (lf 1130517866417356832) (lf 52232641372183) (lf 52232641372183)) (node (lf 991349) (lf 8560226086891635212320) (lf 991349) (lf 991349))) (node (node (lf 88520954912905) (lf 1117004865827602443) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658617006051033448476) (lf 8855464075059188760628) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 778319) (lf 1130531063778312272) (lf 778319) (lf 778319)) (node (lf 3449251) (lf 1071971067906097214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 8855274908481676066840) (lf 1335331) (lf 1335331)) (node (lf 1044953874766020804) (lf 8486529212276024311894) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 62129454243941) (lf 7969786150348663422988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695883) (lf 3187075) (lf 1695883) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 7822338307344378200092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1130525561656688652) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946257) (lf 999881586957074454) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136316053) (lf 1116987273641295883) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 1080958476085837868) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1130514568285077542) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 8781623046772594769956) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 126450683035659) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 1585318752055656480) (lf 5682263782215928414216) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3260687) (lf 8560226107782356140102) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 3557138469) (lf 9150539907251877609496) (lf 3557138469) (lf 3557138469)) (node (lf 113813212455107) (lf 1117019159478976602) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712016103) (lf 7305604288900155785236) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436088337) (lf 774702708119928856) (lf 5436088337) (lf 5436088337)) (node (lf 33538124898317) (lf 9150548916650155622428) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080978823360118928) (lf 1130491477466808342) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057856689) (lf 6272613645666841002010) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777031044682629126) (lf 1035926879670681652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134152566636692) (lf 8486340042399976734772) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885013) (lf 138000520953904) (lf 16711885013) (lf 16711885013)) (node (lf 893021) (lf 8781541985277836836906) (lf 893021) (lf 893021))) (node (node (lf 33537051025421) (lf 1080990361923141643) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758931139) (lf 7896161338824648720460) (lf 13758931139) (lf 13758931139)) (node (lf 15504007331) (lf 8560027915313891016712) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 8560262142076933308496) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 990879889489035404) (lf 8855139800492854706200) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504854511622) (lf 9150621000632472748108) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074083391570215076) (lf 6272559594774731063308) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419427) (lf 6641602571436743295004) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 8191237155624174780436) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013707411) (lf 774704907143184412) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 810742498040643628) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785941) (lf 1130514567479771162) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007219) (lf 8560262112390119358490) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233365) (lf 1116994970222804999) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 8412679166894570913844) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 1130525565549002822) (lf 6241820749) (lf 6241820749)) (node (lf 210014103650366) (lf 8560262124484747264048) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 810731501850624024) (lf 14966579351) (lf 14966579351)) (node (lf 14027382921) (lf 9150611997831264501844) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526567) (lf 7305631306099873546252) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7046733833) (lf 8412526031313100505116) (lf 7046733833) (lf 7046733833)) (node (lf 7449731147) (lf 1130485979237498892) (lf 7449731147) (lf 7449731147)) (node (lf 7449960551) (lf 7674611229068567592982) (lf 7449960551) (lf 7449960551))) (node (node (lf 83418980732527781374738436) (lf 837764098019508268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126800) (lf 9150503889449974857772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881991) (lf 1130494776941264932) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040053) (lf 8781695102167609573408) (lf 2040053) (lf 2040053))) (node (node (lf 972865490711134356) (lf 1026937272601968724) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17248428193) (lf 9150620987438333214772) (lf 17248428193) (lf 17248428193)) (node (lf 14967029918) (lf 1130531064315183192) (lf 14967029918) (lf 14967029918)) (node (lf 3178761) (lf 8191264203610218119236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 6644129827) (lf 918817892907712536) (lf 6644129827) (lf 6644129827)) (node (lf 1044953874766020744) (lf 1035945569153761366) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7584161895) (lf 8191264172823892541452) (lf 7584161895) (lf 7584161895))) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 8855355975473992138780) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465229) (lf 1130491477332590612) (lf 5436465229) (lf 5436465229)) (node (lf 62129454063665) (lf 8560199059796312801302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 918833289358835764) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 8855464070661142249516) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 1130531060959739942) (lf 8120901719) (lf 8120901719)) (node (lf 2023639) (lf 8560054953404329705510) (lf 2023639) (lf 2023639))) (node (node (lf 102814874558611) (lf 136348502523994) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 102261695660090) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8781316786604770230280) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 8781623065464292442182) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 8855401009271242670104) (lf 99517413499043) (lf 99517413499043)) (node (lf 113263322349706) (lf 8855473108646722584676) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712081641) (lf 6125039689778361270292) (lf 16712081641) (lf 16712081641))) (node (node (lf 11879456909) (lf 810731505138958360) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238057828838834188) (lf 1026906484061798428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 1130500273559961622) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 8191075029336124031002) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671546515) (lf 98965375500340) (lf 10671546515) (lf 10671546515)) (node (lf 16510238886) (lf 7822338320538517733428) (lf 16510238886) (lf 16510238886)) (node (lf 1117012018962530456) (lf 1130525564072607792) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2105595) (lf 8560226092389193351210) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 131950724382826) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840311491) (lf 954875278302806092) (lf 125907840311491) (lf 125907840311491)) (node (lf 55531981545509) (lf 7969741112153366380552) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211553) (lf 8781650096957661364312) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 7527046284777389129752) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 963886874530332756) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 8559964867118130970636) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000834017453136398098442) (lf 3260777) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288653861) (lf 7895981168451274506268) (lf 3288653861) (lf 3288653861)) (node (lf 8117504253868195217548) (lf 1130496974085505032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177957) (lf 8560226080294565445652) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 954848892238331932) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 7822257251347178405932) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 1130531060154433562) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023603) (lf 8560081971703559094304) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 112159514902604) (lf 5972959257) (lf 5972959257)) (node (lf 137451504222362) (lf 9150548929844295155764) (lf 137451504222362) (lf 137451504222362)) (node (lf 14832803997) (lf 1130517869235929162) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 972885277557686334) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 10625473221738958618640) (lf 8855247886883911794712) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638077637) (lf 1080980466318524500) (lf 15638077637) (lf 15638077637)) (node (lf 135805189808295) (lf 8560009903114404757516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 860169) (lf 9150395794262824747036) (lf 860169) (lf 860169)) (node (lf 14027448523) (lf 1130494775330652172) (lf 14027448523) (lf 14027448523)) (node (lf 110620845065368920025317422) (lf 792716001950433302) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 94567328858156) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 954857686116761644) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 1130514568150859812) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 7969759141945038684196) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 17181311136) (lf 918836584605384762) (lf 17181311136) (lf 17181311136)) (node (lf 6376104025) (lf 1130531064717836382) (lf 6376104025) (lf 6376104025)) (node (lf 3178765) (lf 8781623064364780814404) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 8855355973274968883224) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 1117010363385987158) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032805) (lf 8191327223218675843084) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 837765199679471754) (lf 8412670146501176623132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965201) (lf 137998641905684) (lf 7583965201) (lf 7583965201)) (node (lf 13577312604388730732592) (lf 8781587010278994346006) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7822230218758660702340) (lf 963869285632622644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074917) (lf 1080958476085968940) (lf 4094074917) (lf 4094074917)) (node (lf 66526426865689) (lf 1130511270018580522) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 8560199068592405823526) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837755303000948874) (lf 1080989262411497479) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235375299) (lf 8855464078357723643962) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 6051225685288554807304) (lf 6778806307) (lf 6778806307)) (node (lf 3277079) (lf 8191291228506517274698) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10268844169) (lf 3375457) (lf 10268844169) (lf 10268844169)) (node (lf 125906229502117) (lf 1080947480969560088) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162635) (lf 9150666049822886068324) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 7674566191972782178324) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 83572212580376) (lf 14026940553) (lf 14026940553)) (node (lf 95119232770189) (lf 8855473069064303984668) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130517865746268182) (lf 14295916691) (lf 14295916691)) (node (lf 9445818463007429755056) (lf 8191120065332397817882) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 1116991672695062580) (lf 1253401) (lf 1253401)) (node (lf 135251876954262) (lf 8486421107193269551156) (lf 135251876954262) (lf 135251876954262)) (node (lf 12765570287955625001034) (lf 138001997414462) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105581) (lf 8781650071668893925418) (lf 2105581) (lf 2105581))) (node (node (lf 88521223397525) (lf 1117024657037197323) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674949) (lf 963882477557563468) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304280644) (lf 7305676339897124077576) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 8412490000317058220056) (lf 6375596059) (lf 6375596059)) (node (lf 118211393151171) (lf 8855401042256591503444) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 3457387) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288653833) (lf 774704904928591900) (lf 3288653833) (lf 3288653833)) (node (lf 8707854109071898083468) (lf 1130514566271811592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 8781650059574266019860) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 85771235967004) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 8855274919476792344620) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1130500274231050272) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8560181050895361425440) (lf 1859795) (lf 1859795))) (node (node (lf 119307280507029) (lf 112159515033676) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124061) (lf 1080962874132348980) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 1130531063375659082) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 1044946171204288574) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 10805813401) (lf 7896044216647034552344) (lf 10805813401) (lf 10805813401)) (node (lf 15637979273) (lf 1035945568885227606) (lf 15637979273) (lf 15637979273)) (node (lf 9076843046387410583718) (lf 8560027917512914272268) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433745) (lf 3424633) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 8486340029205837201436) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 1130512367516958732) (lf 13893198023) (lf 13893198023)) (node (lf 131957436235950) (lf 8560081966206000955414) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 99516339658901) (lf 94567328989228) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 9150548925446248644652) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1130500274633703462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974951) (lf 999889283538468900) (lf 974951) (lf 974951))) (node (node (lf 50031738724379) (lf 1035945571368353878) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 7896161328929044070458) (lf 5033730115) (lf 5033730115)) (node (lf 6376005665) (lf 5460866824533992112136) (lf 6376005665) (lf 6376005665)) (node (lf 3326221) (lf 8560199086184591867974) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 8412670144302153367576) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1080989262411497562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 7969669061156398088212) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731785) (lf 3441023) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948557) (lf 1130525562193559572) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 8560289131788860375062) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256524826167014998022) (lf 1026919677798285323) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 99517816152213) (lf 7822257255745224917044) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764505) (lf 1130522265135022122) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153058410315284696) (lf 8781695105466144456742) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 18143888236557) (lf 1117018059967332363) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 9150620990736868098106) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 6272631650169745866760) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 8781623067663315697738) (lf 3244315) (lf 3244315)))) (node (node (node (lf 221195) (lf 3490145) (lf 221195) (lf 221195)) (node (lf 1026919682631049378) (lf 8855464059666025971736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388872717) (lf 1117024657037197418) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355929156955920744490) (lf 8781370836397368541204) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1204243) (lf 83569997447179) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 9150666010240467468316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 1130491477735243802) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 7969885237237047148570) (lf 811091) (lf 811091))) (node (node (lf 48929945346069) (lf 102263641817146) (lf 48929945346069) (lf 48929945346069)) (node (lf 991257) (lf 7896161325630509187124) (lf 991257) (lf 991257)) (node (lf 1810525) (lf 138003608223806) (lf 1810525) (lf 1810525)) (node (lf 1153058959936815324) (lf 8191237171017337569328) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 121506572230805) (lf 6862891440528599253016) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747289221) (lf 112157300310092) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 8560081958509419560968) (lf 128108474425541) (lf 128108474425541)) (lf 3244331))))) (node (node (node (node (node (lf 286727) (lf 3440941) (lf 286727) (lf 286727)) (node (lf 990879889489084564) (lf 8412417942723020161048) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027664488512300269574) (lf 9150611993433217990732) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074085041039229124) (lf 8781650052977196253192) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1400971) (lf 3424613) (lf 1400971) (lf 1400971)) (node (lf 1368103) (lf 1080947480969691160) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 138001997799494) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 8191120062033862934548) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570256915) (lf 1116976279800709144) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 810742496966901804) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 137999044558874) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056437) (lf 8191291202118238208026) (lf 2056437) (lf 2056437))) (node (node (lf 48929945346057) (lf 102263641948218) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638710399003) (lf 8855392017465150701620) (lf 34638710399003) (lf 34638710399003)) (node (lf 761941) (lf 1130534361507938372) (lf 761941) (lf 761941)) (node (lf 210014640652382) (lf 8560226095687728234544) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1204363) (lf 3277119) (lf 1204363) (lf 1204363)) (node (lf 10805829783) (lf 7527082313574408159256) (lf 10805829783) (lf 10805829783)) (node (lf 13356277897) (lf 8486529211176512684116) (lf 13356277897) (lf 13356277897)) (node (lf 131407277777063) (lf 7969687071156861091852) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288637449) (lf 7822230220953321111580) (lf 3288637449) (lf 3288637449)) (node (lf 7449747535) (lf 1130531058946473992) (lf 7449747535) (lf 7449747535)) (node (lf 7584211047) (lf 7969714098252183502870) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801187861) (lf 810742494416699399) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8486421102795223040044) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1130525562998865952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958565) (lf 8191327234213792120864) (lf 958565) (lf 958565))) (node (node (lf 119307817394325) (lf 1117004867103031372) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341807) (lf 9150611980239078457396) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 1130534362313244752) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 1044953867785797694) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 9150422813661565763608) (lf 2885984291) (lf 2885984291)) (node (lf 972891882010476680) (lf 1026938369899003990) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66527500755045) (lf 8781442889593360089100) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 8412634117704157593628) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913489) (lf 1071939182068744214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 1116987274916986924) (lf 99516339626117) (lf 99516339626117)) (node (lf 1532083) (lf 1116987273641672748) (lf 1532083) (lf 1532083)) (node (lf 5973401685) (lf 1130517866820010022) (lf 5973401685) (lf 5973401685)) (node (lf 2040055) (lf 8560289139485441769508) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 126453166162010) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 963872580879171642) (lf 13624713411) (lf 13624713411)) (node (lf 1585318752055590944) (lf 5903624711100845686792) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3293455) (lf 8781587036667273412678) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 6778363941) (lf 963853889181499416) (lf 6778363941) (lf 6778363941)) (node (lf 927853687049044106) (lf 131948912394330) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803301) (lf 7453178241490100633620) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436219409) (lf 810731499300257799) (lf 5436219409) (lf 5436219409)) (node (lf 33538393350181) (lf 1026906483659063324) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 1130493676490096662) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 7305631313796454940698) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893331) (lf 98963160465415) (lf 10268893331) (lf 10268893331)) (node (lf 12013854871) (lf 837768493851426868) (lf 12013854871) (lf 12013854871)) (node (lf 14564368537) (lf 1130512369932877872) (lf 14564368537) (lf 14564368537)) (node (lf 892989) (lf 7969903260431649685546) (lf 892989) (lf 892989))) (node (node (lf 18143888187405) (lf 1080990363735162982) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 954875277229064268) (lf 14295802051) (lf 14295802051)) (node (lf 1035953273856082082) (lf 6272640657369000624136) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490077) (lf 8781623070961850581072) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 9150287705672744402968) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1080976068272013388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 7305577262904345001996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 6862963500321660567580) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 1130485978969063432) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 8191246162823429537812) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 810733704162213916) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 8855247897879028072492) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 1130517866014703642) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 8560289133987883630618) (lf 2056439) (lf 2056439))) (node (node (lf 1677893641) (lf 1116994970222805003) (lf 1677893641) (lf 1677893641)) (node (lf 11584825526706189451290) (lf 8486466143189543338036) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241820701) (lf 1044943973053694022) (lf 6241820701) (lf 6241820701)) (node (lf 17249018097) (lf 8781623053369664536624) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 999887088878043286) (lf 8412526029114077249560) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15638143175) (lf 1035944469642133588) (lf 15638143175) (lf 15638143175)) (node (lf 127008828350631) (lf 7453205258689818394636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 3506545) (lf 385041) (lf 385041)) (node (lf 401417) (lf 8486313007608072929308) (lf 401417) (lf 401417)) (node (lf 6375989319) (lf 1130488178260787212) (lf 6375989319) (lf 6375989319)) (node (lf 7449960527) (lf 7969759134248457289750) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321931657363) (lf 918828891043889196) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 7896161321232462676012) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 1130496975964553252) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 6494001601647080685604) (lf 2007269) (lf 2007269))) (node (node (lf 972861642219094152) (lf 1035944469373550603) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441952) (lf 1080962874132480052) (lf 1441952) (lf 1441952)) (node (lf 14966964382) (lf 1071975466422616152) (lf 14966964382) (lf 14966964382)) (node (lf 3211529) (lf 8191291225207982391364) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 8412634115505134338072) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766004360) (lf 8855473100950141190230) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 8121032807) (lf 8191291194421656813580) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (node (lf 783720904639398026) (lf 9150503880653881835548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7583965263) (lf 1130494775867523092) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510992464) (lf 7969930271034297679894) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6641530511650192507012) (lf 954862082686615559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 9150611975841031946284) (lf 12550824083) (lf 12550824083)) (node (lf 5973401625) (lf 1130534359494672422) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 8781415882289246978086) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 136348770959450) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 1080966172667232314) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 7969669054559328321544) (lf 6913040483) (lf 6913040483)) (node (lf 3162391) (lf 8560289158177139441734) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1677860873) (lf 3490139) (lf 1677860873) (lf 1677860873)) (node (lf 125905692565667) (lf 9150548914451132366872) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 6272613642368306118676) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14026940557) (lf 837753102903230488) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238059478307602444) (lf 8855464061865049227292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839151123) (lf 137998776123414) (lf 5839151123) (lf 5839151123)) (node (lf 8892402629997261095088) (lf 8560009910810986151962) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642899) (lf 1080962874132037639) (lf 14429642899) (lf 14429642899)) (node (lf 16510238870) (lf 7896125296833490157620) (lf 16510238870) (lf 16510238870)) (node (lf 51133398212635) (lf 1130531061630828592) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056429) (lf 8191327239711350259754) (lf 2056429) (lf 2056429))) (node (node (lf 85837127663781805736280076) (lf 136348502524010) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 8855392030659290234956) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430971973) (lf 8560036922513145774088) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244321) (lf 8781695132953935151192) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 7822194189957278826520) (lf 6375612447) (lf 6375612447)) (node (lf 14430101703) (lf 8412679184486756958292) (lf 14430101703) (lf 14430101703)) (node (lf 57731273252903) (lf 5903651734897633214476) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293082253) (lf 3359083) (lf 95118293082253) (lf 95118293082253)) (node (lf 319525) (lf 774704903854850076) (lf 319525) (lf 319525)) (node (lf 8707800064226900869260) (lf 1130500272620437512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 8191327227616722354196) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 85771235835932) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 8412553061706957799468) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 1130534358689366042) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056419) (lf 7674728328156437577760) (lf 2056419) (lf 2056419))) (node (node (lf 5972893705) (lf 1026932874555457612) (lf 5972893705) (lf 5972893705)) (node (lf 1126002723126591642) (lf 1026919677798596660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 1130522267282505802) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 936857579513495614) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631641) (lf 9150395792063801491480) (lf 88521357631641) (lf 88521357631641)) (node (lf 14027366537) (lf 1117009263874359380) (lf 14027366537) (lf 14027366537)) (node (lf 9076870068535266394310) (lf 6272631652368769122316) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 3252619) (lf 1187979) (lf 1187979)) (node (lf 10920940892388130586632) (lf 7527109337371195686940) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 14027448519) (lf 1130496974353940492) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058063) (lf 7674638250666331865110) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108525670547) (lf 1026915282369413164) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 8855392013067104190508) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 1130525563267301412) (lf 122609976533143) (lf 122609976533143)) (node (lf 991351) (lf 7969786163542802956324) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 1117009265149542484) (lf 32437673631771) (lf 32437673631771)) (node (lf 17181311136) (lf 8486421110491804434490) (lf 17181311136) (lf 17181311136)) (node (lf 6376104017) (lf 1071978764957499486) (lf 6376104017) (lf 6376104017)) (node (lf 3195149) (lf 8560289157077627813956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 9150503878454858579992) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 9150666042126304673878) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098345) (lf 8560262104693537964044) (lf 8121098345) (lf 8121098345))) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 1130512368053829652) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192107217) (lf 8191327228716233981974) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957683957892) (lf 98965106933812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074901) (lf 1116987273641803820) (lf 4094074901) (lf 4094074901)) (node (lf 8120901657) (lf 1130512369530224682) (lf 8120901657) (lf 8120901657)) (node (lf 141303956185305) (lf 8191327237512327004198) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 837756402512576650) (lf 1080989262411497483) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8338874188302428700867) (lf 9150611983537613340730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 8191047997842755108872) (lf 7181492323) (lf 7181492323)) (node (lf 3326231) (lf 8560226109981379395658) (lf 3326231) (lf 3326231)))) (node (node (node (lf 684626317392527492) (lf 3408225) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565637) (lf 1116976278525394968) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1080990361923174502) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 7969714097152671875092) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11879587985) (lf 1026904287253135384) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 9150620974244193681436) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 1130525562327777302) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 8560054946807259938842) (lf 958563) (lf 958563))) (node (node (lf 18143619768341) (lf 1116991672963498036) (lf 18143619768341) (lf 18143619768341)) (node (lf 434201) (lf 918833287144243252) (lf 434201) (lf 434201)) (node (lf 12765570287955625000986) (lf 138002265882686) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105565) (lf 972874282441359408) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397517) (lf 1117024658312331376) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295801989) (lf 8855401037858544992332) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076773038304280612) (lf 7453250292487068925960) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3195197) (lf 1138823) (lf 1138823)) (node (lf 4228112407) (lf 774702705905336344) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489704943750) (lf 9150548947436481200212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 6493947545257412608012) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479093893) (lf 3506539) (lf 112710479093893) (lf 112710479093893)) (node (lf 319497) (lf 8855211860285916020764) (lf 319497) (lf 319497)) (node (lf 1695823) (lf 1130517864806744072) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 693636810148102166) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801122323) (lf 1080949681804935196) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 137999447212064) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7969903254934091546656) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 1080976070084001868) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094074925) (lf 1116991671688183860) (lf 4094074925) (lf 4094074925)) (node (lf 778331) (lf 1130534361910591562) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 972891874627551294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 10805813393) (lf 837753099614896152) (lf 10805813393) (lf 10805813393)) (node (lf 15638143185) (lf 117654858448982) (lf 15638143185) (lf 15638143185)) (node (lf 9076870068535266164902) (lf 7453250294686092181516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 837755299711893532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1130514566540247052) (lf 14966972619) (lf 14966972619)) (node (lf 131957436039342) (lf 8781442895090918227990) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525703317) (lf 1080958477897957420) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482931) (lf 1026915279752085548) (lf 1482931) (lf 1482931)) (node (lf 9076770979996205891734) (lf 137999849865254) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974935) (lf 8191237164420267802660) (lf 974935) (lf 974935))) (node (node (lf 50031738740763) (lf 1117010364661170262) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 8412670162993851039802) (lf 5033746499) (lf 5033746499)) (node (lf 6241853521) (lf 5682227753418909384712) (lf 6241853521) (lf 6241853521)) (node (lf 3162383) (lf 8781560015069509140550) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 8486457120597125791768) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1117018059967332442) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257893) (lf 8559964871516177481748) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473609) (lf 3473791) (lf 3288473609) (lf 3288473609)) (node (lf 59926672416811) (lf 8486466129995403804700) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432081) (lf 1130531059751780372) (lf 14027432081) (lf 14027432081)) (node (lf 141303419363505) (lf 8781650060673777647638) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84023517438318590189256710) (lf 1026919680415924276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134152566751396) (lf 7896044232040197341236) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885015) (lf 1130525563669954602) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 7969786166841337839658) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537319477275) (lf 1117018061242564708) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953940565911115702338) (lf 1080966172667363386) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15369789635) (lf 738665109840494600) (lf 15369789635) (lf 15369789635)) (node (lf 3293467) (lf 8560289160376162697290) (lf 3293467) (lf 3293467)))) (node (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 1026915284114751620) (lf 9150611964845915668504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 137998105485324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 7969732111551181389844) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 83572212711448) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 6862999537914772619308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 1130493676758532122) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 8560181047596826542106) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 102263910252602) (lf 18143619768329) (lf 18143619768329)) (node (lf 171531867422744) (lf 954862083089530932) (lf 171531867422744) (lf 171531867422744)) (node (lf 761947) (lf 138004279394366) (lf 761947) (lf 761947)) (node (lf 7986864223) (lf 7969885249331675054128) (lf 7986864223) (lf 7986864223))) (node (node (lf 88521223348365) (lf 7526974227183351070744) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 1080976068271882316) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 8560199052099731406856) (lf 128108474425509) (lf 128108474425509)) (lf 3260715))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 990879889489084556) (lf 8486204919017992585240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 1035940071595622476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041039229092) (lf 8781695088973470040072) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 3457381) (lf 1663115) (lf 1663115)) (node (lf 6912532515) (lf 1116976278525526040) (lf 6912532515) (lf 6912532515)) (node (lf 121510062301387) (lf 138002668888144) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 7969786154746709934100) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659219) (lf 774704900767711239) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8412526040109193527340) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 1130511268944838682) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007267) (lf 8560226083593100328986) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 102263910383674) (lf 5972893719) (lf 5972893719)) (node (lf 33539064422427) (lf 9150539922645040398388) (lf 33539064422427) (lf 33539064422427)) (node (lf 761933) (lf 1130514570432561222) (lf 761933) (lf 761933)) (node (lf 210014640652350) (lf 8781587024572645507120) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1335435) (lf 3309887) (lf 1335435) (lf 1335435)) (node (lf 14966595743) (lf 7822230218754297856024) (lf 14966595743) (lf 14966595743)) (node (lf 14564335815) (lf 1026937270387376212) (lf 14564335815) (lf 14564335815)) (node (lf 135805324288167) (lf 6125039685380314759180) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 303113) (lf 7896017197248293535772) (lf 303113) (lf 303113)) (node (lf 5302214727) (lf 1130534357481406472) (lf 5302214727) (lf 5302214727)) (node (lf 7584211023) (lf 8191075027137100775446) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801122309) (lf 810742494416699403) (lf 46732801122309) (lf 46732801122309)) (node (lf 7583703085) (lf 918828889097732140) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 1130531060557086752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958549) (lf 8560262115688654241824) (lf 958549) (lf 958549))) (node (node (lf 720660063086346376) (lf 963886877818667092) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341791) (lf 1035926877456089140) (lf 4228341791) (lf 4228341791)) (node (lf 14967029966) (lf 1103503968992739416) (lf 14967029966) (lf 14967029966)) (node (lf 3514795) (lf 1071975465952673854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 7822338305145354944536) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476048404616) (lf 8855464093750886432854) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7047274597) (lf 8560181039900245147660) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 8486421093999130017820) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 1130485979774369812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913457) (lf 7969885235038023893014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 837768496066019380) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466531) (lf 8486529189186280128556) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 1130522264866586662) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 8781650068370359042084) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957989897410068490) (lf 9329000538) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 9150548933142830039098) (lf 14161584323) (lf 14161584323)) (node (lf 1585318751787155488) (lf 7969660047360073564168) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3326223) (lf 8191327255104513048646) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 6778429477) (lf 8412679151501408124952) (lf 6778429477) (lf 6778429477)) (node (lf 113263389532298) (lf 136347495776346) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175145189) (lf 7969687075554907602964) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940489) (lf 810731504870522904) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 85769021243420) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 7453205266386399789082) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671562903) (lf 98965107064884) (lf 10671562903) (lf 10671562903)) (node (lf 16577257623) (lf 8855274923874838855732) (lf 16577257623) (lf 16577257623)) (node (lf 136903762026649) (lf 1130514568956166192) (lf 136903762026649) (lf 136903762026649)) (node (lf 761917) (lf 8191264189316566958122) (lf 761917) (lf 761917))) (node (node (lf 33537319477269) (lf 1117019159478976523) (lf 33537319477269) (lf 33537319477269)) (node (lf 15369543875) (lf 8412670172889455689804) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8781650092559614853200) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 6641602569237720039448) (lf 2214846491) (lf 2214846491)) (node (lf 13893165251) (lf 1117004865827848268) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 7527046286976412385308) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 1130488177992351752) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 8560181044298291658772) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 837755301926486044) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 9150395803058917769260) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 1130522264061280282) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023651) (lf 8781650062872800903194) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 1116994971498381370) (lf 5972893717) (lf 5972893717)) (node (lf 137451504287914) (lf 963869283418030132) (lf 137451504287914) (lf 137451504287914)) (node (lf 6241755165) (lf 1130531063107223622) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 8781650074967428808752) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 1318945) (lf 8486313005409049673752) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 8855473099850629562452) (lf 15637995657) (lf 15637995657)) (node (lf 135805726941351) (lf 7969714092754625363980) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (node (lf 860209) (lf 810733701947621404) (lf 860209) (lf 860209)) (node (lf 7449731143) (lf 1130491476795719692) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 8560054944608236683286) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190675) (lf 918828891312324652) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686383) (lf 954857685043019820) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 137999715647524) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 7969741127546529169444) (lf 2007253) (lf 2007253))) (node (node (lf 972865490711134344) (lf 116557561544788) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2097328) (lf 1116991671688314932) (lf 2097328) (lf 2097328)) (node (lf 122609909481630) (lf 1130534362850115672) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227913) (lf 8781587035567761784900) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 8486421091800106762264) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9150621006130030886998) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 8560226075896518934540) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (node (lf 837765199746654346) (lf 7896161312436369653788) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7583965261) (lf 1130496974890811412) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510992432) (lf 8191291199919214952470) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7822122132367603810436) (lf 954862086109429812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 8855473077860397006892) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 1130500274902138922) (lf 8120901717) (lf 8120901717)) (node (lf 8121147481) (lf 7969786164642314584102) (lf 8121147481) (lf 8121147481))) (node (node (lf 711654513434574986) (lf 1035953265466703883) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 1116994970223067194) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 8559964864919107715080) (lf 7181475939) (lf 7181475939)) (node (lf 3211543) (lf 8781650087062056714310) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436579) (lf 1026904284635807768) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 1080989262411546724) (lf 44535388921925) (lf 44535388921925)) (node (lf 59930564976683) (lf 7305631310497920057364) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10805715081) (lf 918817896196046872) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1130512368188047382) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107209818288) (lf 6272631660065350516762) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14429708439) (lf 1080962874132037643) (lf 14429708439) (lf 14429708439)) (node (lf 135251876954262) (lf 918833286070501428) (lf 135251876954262) (lf 135251876954262)) (node (lf 52232909840411) (lf 1130534360165761072) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056413) (lf 8560262121186212380714) (lf 2056413) (lf 2056413))) (node (node (lf 85837127663780156267462668) (lf 136348770959466) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295867589) (lf 9150539935839179931724) (lf 14295867589) (lf 14295867589)) (node (lf 57731139018789) (lf 8781397851398063046664) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 8781695136252470034526) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 7895981166252251250712) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 8486466160781729382484) (lf 15503843527) (lf 15503843527)) (node (lf 61029808365639) (lf 6051225687487578062860) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112710479126669) (lf 3391851) (lf 112710479126669) (lf 112710479126669)) (node (lf 2617548809) (lf 8412490002516081475612) (lf 2617548809) (lf 2617548809)) (node (lf 8707854109071898132620) (lf 137997836599304) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177901) (lf 8560262109091584475156) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 1026906486276390940) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 8486340038001930223660) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 1130494776672829472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056403) (lf 7969876233336327274528) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929301) (lf 1035940071326973963) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094124085) (lf 1035926877187555380) (lf 4094124085) (lf 4094124085)) (node (lf 121510263619740) (lf 999910175803162698) (lf 121510263619740) (lf 121510263619740)) (node (lf 3227907) (lf 1044943972181000254) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 10805829789) (lf 7527109335172172431384) (lf 10805829789) (lf 10805829789)) (node (lf 15638143173) (lf 9150666041026793046100) (lf 15638143173) (lf 15638143173)) (node (lf 9076870068535266394278) (lf 7969732107153134878732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187975) (lf 3375481) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 7822257242551085383708) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1130500272888872972) (lf 14966989007) (lf 14966989007)) (node (lf 132507192058031) (lf 7969786155846221561878) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 1035922479140667403) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686353) (lf 9150539918246993887276) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 1130534359360454692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 8560081973902582349860) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397651) (lf 1026938372113596502) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 918836585679126586) (lf 1597507) (lf 1597507)) (node (lf 6376071249) (lf 1130534363252768862) (lf 6376071249) (lf 6376071249)) (node (lf 3244301) (lf 8781650085962545086532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 7896161310237346398232) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1035953265466703962) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044900) (lf 8781650055176219508748) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448525) (lf 1130514567077117972) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107185) (lf 8560262110191096102934) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957885309060) (lf 98962086723595) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557072917) (lf 9150666019036560490540) (lf 3557072917) (lf 3557072917)) (node (lf 14564384981) (lf 1130514568553513002) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 8560262118987189125158) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1286173) (lf 1080989264223535204) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1035930175990972474) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 8560009900915381501960) (lf 6913024067) (lf 6913024067)) (node (lf 3162395) (lf 8191327257303536304202) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 125906229436549) (lf 8486529178191163850776) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 1117019159479009382) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535475754) (lf 8191075026037589147668) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14027071633) (lf 1035911484024225803) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 1080949679992946716) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 1130531059885998102) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 8781415875692177211418) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 918836587893719098) (lf 13745439023113) (lf 13745439023113)) (node (lf 991285) (lf 8855355988668131672116) (lf 991285) (lf 991285)) (node (lf 12765570287955624935450) (lf 138002668585022) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2007277) (lf 999895880608235568) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682651) (lf 6346382606463792283672) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369543813) (lf 9150548943038434689100) (lf 15369543813) (lf 15369543813)) (node (lf 107598678076771388835266596) (lf 8560054936911655288840) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 8855211858086892765208) (lf 6375596055) (lf 6375596055)) (node (lf 14027382981) (lf 1026937269984641108) (lf 14027382981) (lf 14027382981)) (node (lf 108203214782563847118798886) (lf 7305604284502109274124) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 860199) (lf 9150359765465805717532) (lf 860199) (lf 860199)) (node (lf 5436465227) (lf 1103500665089097736) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 8191048005539336503318) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 1116978477548142599) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 1130512368859136032) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8191264183819008819232) (lf 1728691) (lf 1728691))) (node (node (lf 119307817394327) (lf 1117004865827602439) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094074909) (lf 8486529193584326639668) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 999913474338046032) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 999913472794427454) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 10805780625) (lf 8486340027006813945880) (lf 10805780625) (lf 10805780625)) (node (lf 15638077577) (lf 1080981565830021206) (lf 15638077577) (lf 15638077577)) (node (lf 9076870067985174806694) (lf 7969759128750899150860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 3473785) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 8855274910680699322396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130517865075179532) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 936831191234363414) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 99516071190661) (lf 1116987273641295879) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 1035922479141044268) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 1130511269750145062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 8191327236412815376420) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 125353654517850) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570650179) (lf 954865382698156090) (lf 5570650179) (lf 5570650179)) (node (lf 5973352481) (lf 5903588682303826657288) (lf 5973352481) (lf 5973352481)) (node (lf 3211535) (lf 7969930297422576746566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 954846691000483864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 126450951569498) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905372803303) (lf 6125012668180596998164) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (node (lf 33538124898341) (lf 963856089278496796) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178579089) (lf 1130534358286712852) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 8781695096670051434518) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777027746147745798) (lf 1035926879402246196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134152566751380) (lf 837768492777685044) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384921) (lf 1130531061228175402) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410180968664) (lf 8781442906086034505770) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 51129505521691) (lf 126450951569419) (lf 51129505521691) (lf 51129505521691)) (node (lf 11953868503918561476612) (lf 1116994970223198266) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789603) (lf 7969732104954111623176) (lf 15369789603) (lf 15369789603)) (node (lf 3375389) (lf 8781650089261079969866) (lf 3375389) (lf 3375389)))) (node (node (node (lf 614411) (lf 3539297) (lf 614411) (lf 614411)) (node (lf 1026919682161262724) (lf 1035911484293300248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939109294114947084) (lf 137999716098084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194667) (lf 8781388850795878055956) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812111379) (lf 1080947482781679640) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 7527082324569524437036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1130494776270176282) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 7674755346455666966554) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 1026922978950807610) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 8412670159695316156468) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 138004682096702) (lf 6241869909) (lf 6241869909)) (node (lf 7986864191) (lf 8191246178216592326704) (lf 7986864191) (lf 7986864191))) (node (node (lf 121506840682645) (lf 7822122132363240767512) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182341) (lf 1117004865827717196) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 8191291192222633558024) (lf 125909316706469) (lf 125909316706469)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p36064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e3c2d385a51a21457e12a831d05a523e608d915d0e0a1c343b5915f06ea0ddc1ab88f9150e33f483c87590882323c14e82ad19fe340c18c824d0cc60a428afc7050e1a1dac518818d031e0dec6478d0f175e11043ac515d8e0a1c641af47ff845e0ec23cdc7ff002221c43cd515b8ed222e446588c8a2b31c3438b8541033e14da8abc0b307770eec03750d18172031486851558ed6454e0cb83b0a2a30c6c25c914f8dbe1af23d3c7a710b1453682685c2a2972364433c8cb10cd22ee45e88baa29334141418ceca28f218c43e88de90a7232c42951458ed60ec28a1c46b1ae945061698d50a27f1cf42d08788a27b35d42558d7ea277020c3b082d1059e00ac0659094a2731dac1d7428384520a0a665c0830ec2332a89bc0830ec200cc01a8cb919a6332e08481f903a532a60be817719964304654513591ae235483f51339a0219c468550a381de428a85fc0ef217d16ae2d58c8ea2632d142d28b3aa25f12e4068512d898a16b2695c2a51a5543d607390f4a15702e405f90aaa25744ac8968ca903b232b2896c1e503b63322895cccb19f60784657512980c61dac3b68075017a03cc35f86bd224f1984379432b8d761afc360849d06551e763ce805f0f861fd405986b1051144960738074a247355c8238d54a243119c244846d0066023a88fc2470c360a2288ec8b50fe5446e6748ccf192644660bb815aa22f22d43d751158ce2350a889c17d0465444602e80b31016058a887c51b0a4616c46a4481991ae2062244c087208e119c65d84891b11443628f8c3ca217350c30d8d868f6b23143da500d99fe342c30d90471a1122be3808769201a22ba884d1050f11441e391907f220b1da480688d48f531c942fa88810f5223543c451039ff62202880c051014543fe46287f8a1bb130486e50fda0360ed287dc20f03b602cc04790f98f7a230c3d950f780a6029a87ac081008e028a879c7610d462f5a878c76f008e012410450b5896642d2877c4ab095e361a3d0c83d01661e843e350ed8f8202ca875c0b3080e1f04874c8b5106d439e1de8406a16b020485a50e5877a148c20650e38c36101a870c02b05a5437e8608d1aa1bb14d42d850db895612bc86ccd67208e359286bc671077a15bc230428381060a0a86ad0471b15434e3e8815a86570cac05950d1809201d2867c7c50165433645a87d090171f4445a87c08f8b1f0c3ced03b02b50cae3e2832b0f3a202a865c2ad191d43263388cf0a18f01ec03e8d00a18b1aac58450af94621a8c519448d91861f321ddd0af0f550116122807d091a12246c28d9d008a0eec00850c3842e056a860c1f50fd542fe0ce80748fe3230c3f850bd8ed60ed285dc06300e942e625e85ac9067230c41947998942018410d80b30f821e6441b859b080942de07090aca1471dac85150ad846602cc85787e88fd71d840e8c08303a11f2e85681db01023312094c23302521fac46287caa16b1224233502d810e40b2858c8d9112f232c44b42838ec242c213dc27b00320a0a859c0832163043c0ea50af91861ef2856c1d703b2076c66f8cc52157013c05150a9895a12a4853cd91208e3672852c8dd11531b3c3d2c7a51151428e07883b4a1430a746a6509f8eda1c54382804b009a182a84ec7350f0e3ff67fe8ff0a137006c01782788f47235446d87a90f46228c44786cf0532187a84bc76f0e2e1c1484b509981de01d284bc3f30a2142563b0909381060752848c4231b71423e38c870d06dd42363a58169068e0db2845c72f07de164428850898e5e15643ad425784ae0964390505d8b2a4172843c72b0ac6198c3ab47a78f4e2302842c22f0769420e2c482310b8542060b4836e812f025c24d41eb837607aa83fc7350f1141f609d907b8e620cf41af50718ed2171483888c8a0f31d148365077a05e00c283ac5c30e4e139c43b88550a0541ce4299071919621d2818c72f09de156c2c9813d0a25203e3b49031101d41be3a1855d20db1e3c835c72b0eb522ce45987008fc71f8c42ac8bd10a941a607b83b48cbf1cac32f87410eb1419e428886591ae2192832c86511ae22da831c72b0cd61d5a42ec8d710b9418645e880ea0bf0cdc19780d0a0bb08f404b8206a0b71c543839014a0b30c7416650578b221a641fc8490a0ab1e14366905391aa235c45150519fe2413e2e0904d917622f443b504b8e5a18143bc851084a309441278394a093018c0788074a08f021c25d83cb08d54116398835ca087041c0a65041829a00ac13f43958ec20e5281fc0bd019a090281ec8392077227c3e950398186032401850378d0e40d639285f920671da44429031917a2332817c25104a61c82816c4bd08d540ae3a185a68ebf1e3c3af50298e821d72813c59d0b8940960778225033a0902811c1972043041c0a7501f8e561d7a80ec8331186212a29fc12f04d600c229cc53f0e2214e22d5cc9b0ade328a2d3c5ab019a169a80dc227203312dc2d6501784ee09bc01847098e2e1c2480ac5950ef5404e2c084550d0640462b9900f8ed22194806c8d7118d402e34184550cf1402645c88839196220a803c2e9200b1da440388ab119d400e38f871104520db2800c58108aa15e27ffc57d0ae93ff645b8ffb91ae235260dc54b0a9e306a7fcc4f109e600c27fbc56514653fd62be859b09d615ca7f9c6890b0e11f27f8c7230ea5) (ReplayFast.packedGroup 6 0x1f643fc883f038e070c22f846107160e1c2c7877d001e0f041df82dd057d42a60ef91671a2e42f43b590a922fa46ac1d9517d895645f28d5c227217a077c8b38d172152464c863820d00b602cc3e1889f104a1e0c8d591a91ab942a68c981df22ce431c106805b1a5245d41138db72152470605987c3237f227c41283a8a2fb45f425884af044e43528ded0471b310b7616e88aea36708348a08d75208e35cc8bfc5232221450e0ef91671aa2464c86380cd017e016c01b824500220afc1db8671228545be0be8101116a434a84cc17d213143be8778d91094e3672847cd7b045633b26a2d0b51ae9345e8ca83071aa1077e3b5908f044a0ecc847822522de345c8d98d49019a032c0ef86bd0dbe16ec6a2516fa2fe077c8d9829b054235ac8b78db2a373037406f8d1b0dbe348a8d0cd6d0c4635928bfc29b0542077c84782250d3e033406586bd234245fc68d51a1819a032c0ef86bd234235b436c85bb1ad1468606680cb0d7a45bc36f85bb1b45450625484ad1aea411c6b941df83be438e8718313062a34f2871cd4d062235fa0efd1b9211e08948d980cb017e1d840ef8d4d1a5235fc6db90e31ac20b4c12782971a6d438e8c98d1500f6083402d90a901661efc46287f90fb2033405c80bf0712091c15e82d50f9607040e2800d000215bc6ce904708ce364423690fb198a42d43cc8da483bf46e48d9919303be35246bd8d11228235741c490e3095612bc86ad0d51b31438e8a08d5d048e464c688807b041a033405f805b01661efc3e088c5116a1fe441b82c30ce23664823846b1b160edc8715141819602fc3b082d3201b093c14b8d3483bf423c112876b03be0eca20dc56f1acd077e25891b92326083406680bf00b6077c1d38cff2282431c6809133016619c4823846b0f82403420d8d08a283464c890d163052e33f20efd08f044a077c3c18d1c83bf12c48dc820d00b601ec05981df0f7a230c3d9878300f6032c05f87611aa20b3c8b882d5234232e269fc7831aa1077e25891b9041a016c03d80b30f8222d441b87bf118a20fc3fc87d90f7a230c3d9908f044a033405f81df208e119c235846d076e45041e284c9216a46f469f91bf1976076c8904d3f80f634fc659803903b6023a8dfc05b21c546f602d91bca28302fc066908f044a12c4106805b00f602cc3df88c50fb21fe441f81df08d60edc82387c1116a20dc8a091bd9a2e438c68f51418f0616ec6bb41df80f612c41068761236e1e0c69e9141190635d42b7867117960afc22f8461070e0e2c3be81dea36f1d848db8d1ca37719c45e551b9a11e08948d9919301961d8406d80dd01aa037c67d8d1d1a4a34a468d8caf1a4645c485a8d19236f34841c486710ade2f2a8dac0dd01be33ac36f8cf2a11f423c14e8ce683bf1a4400683bf078222bc0ef81c2a3671c64386822b06e5106e1db841aa2df0334065916ea36308dc880517d895612bc8be51af8ce23542458c2271a391c0646588b10e0146b616a82bca35734441138cfaa11f056484750bd845e42f28d4c3890751469e080807b234a07028a0c0cb017e1d841218247228146963ed88b50fa205748d1c51b0b4d468601981db0119467e6b091631a6d467635f8d6ea337016c0375199a30e361a8cbc07d00f201fc68c8cb51aae42d42dd8d58a32b0c341828d62a327088c8a25191819a032c25384ab1b1636dc8c7c6310d7d46363388d98999700cc01a8cb3199633328c5c05b007201ba8c4c3151ac1461e26d8466855718c48c18d310556363a8c2c60f0521460e06680cb0c4a1afa8c0c4b1215145fe69386db1a5145f669090471a3d45ee44f8824a2f31b6c35d517786361afa8bad1751a29458e1279162a2eb0e246b0517388d6359a41ec829107945c6040876105e20b3a8b7c6db0d7943e687c80b2a2db1efc059516b86361ba28b4cd4f0712358a8b3c08511f145961f39016a2c71d8404282ef05a1458602a915f849a09e28aac3890381445e02d80d5011a01bc865d1170f6d4266080815a9a1f15f4275859b0ae9332603e82bc91f71ad438a870d0ed61db431a84b50dd123e63b0915e8fdb43343f643a7874e1d6e141852d8e321c341b643a791f20e9c3ad8cc90a5a323c031804921310e9e1d38d030eb6332447c81a3219523e61d390bc8a5b0e9c1568d02874f1d6c66487190e1a0e9c031804901e201d40cc836c874f0e9c647441b916a20dc20343a78e321c341b687190e1a23e43ad8cc922aa041c0328d0500b61dac3b0852d148223ec47e83a5074e44ac1d882a7056603d41128cfd1a2605c40688055049a146c24e903908360a441db8d090c1e18942068d15106e1e0c45a8d110f82406c05980df1a1914b638c870d06d61d6c6649155020e0194682876b07620a9c1598195044a33f46898d0f02e2093429682911a2218943c18d14a2571c64386836a8f77213c41487ba91f30c641b5475b91f21dac8b083770eb6458c1da876f023623e48b083770eb6458c102835719fa45942b085a71a224404895859d15cd44060409100a2cb1dbc10289ef15f244ac880c0eb05ea44028b1c7190e1a067c1b6475b82361dbc382870d0ed61c5c289875b186a049457c823b0409458608d87190e0a0d7c47c876f0e2e45845d791630a26343c2a78b82a2c72e642ce8d110abe169a8b0cb990e0a1c343b5875b0ac2)) (q (ReplayFast.packedGroup 6 0xb0469b80450ff622d43cb4ce5a24612ac6b048b183be459c15588b1198f46248e148b1909a08ac15581bb03ae000416e919303be459c863820d017202fc02d80b30f7e1f0446288b50fb21fe441f87d12132435c8238cc71a5222c469090bd0ce21174160846d01160b540548cae998f06e40dd81d704560b748c981df22ce431c10681d903b6444c6638cab2202339286bc1d71a3e07640ed8cd51976440485591ad1a6142668c981df22ce431c106805b01661f0445a87d11a32426467442ab83ae000416e81df019a032c35f918f1a3e076c65d9101055535b60ef8001019a032c8c1918f0566363a426c1df05ba00048a19167036e464c863820d00b614b41c4830d0166435c3df88c50fb21fe442681c100160b0c6b68d8b1b6e411c8c64d6d800235b28a1c0cd0196450c8c08d8b232246f28a1c6bd231e1b7c6c584a31b11435e0eb81df22ce00040db852d061a0e248c990c7041a016c05987bf118a1fe442690d71b1636dc692904703b2076c6cc8cdb198619c485582d50581435e2968d6d8ade1e0c853484d80020b740ef80cd01961af48c786df1b16347c2dd8d888a5b35cc6bd9047045b15bc6ba41b7a24615bc6ae4001a326077c8b390c7041a016c426919d0002345468091cf061e02ca000c52d109a077c8b38761036e00041168bcb1aa235fc8d98c818ce235d2116c1b70002435c296820d00b6320411688b1230e33b2116c1b721ae08b2671c10119d132060db81b9228506de86b852d109a100c0ef91670e1a1c5c1178227190235446bf91b319da15042918d750ce215bc61e4001836e14b48ce884d2326077c8b390c7041a016c6b691d121ae464c0ef9167218e083402d87bd0f7e230c46287ab0fb2070c000810119c606440374d6d836e14b48ce884d2326077c8b390c7041a016c0df8d6d23a302cc8e1cd51061e35fa116d193045935b6296820d0f8222d43e88d6d0b3222c4847d08f2227468c8e84d6d8f8222d43e887bd11861fa486b852d041a35b488990d7233a077c06680cb018a02fc67a856f230a33c286bc52d233a21348c981df22ce431c106805b02b2423c6a88d7f061e02cc3df88c5107e46cc86b8d74a367464c0ef9167218e4674106805b0a5a21346bf8d51061e02cc06680cb018a02fc8c241b78a5a2134201919303be459c863870d0e2e06ec0db9143045e08941138c8119da15046a88d7f0a460c3c61e8671236535b6106805b1902338c2918d6ca287075c296919d109a0b748c981df22ce431c106805b1aa235fc68e830f03b2076c0598cd319721efc88090ab118a34bc16a87950ff2450a296d19d109a464c0ef9167218e083402d91890166473c8e182250a59475e06680b9017e1dbc3b680a30152006c029846b0921469e8d38d60a39f467442681df019a032c06280bf238e46168c2846aa387464c0ef9167218e4674106805b109a462405987bd11861fa48eb91cf1ac2470c68c51db88da119a8ecc3892399475e8e781d72326077c8b390c7233a083402d884d231202cc3de88c30f560b7468c81db196a44046968037046201ba8eac17700dd474e0bb815c99cb33a46558ce5215646b612291aca3a3016c0be815ca39f0e248c981df22ce431c8ce820d00b621348c491c0a39b016c8e051cb849609248e4c691115d471e0ef9167232647161d391331a2911863388460a387469c8d5c1df22ce0834115911319d1469e3c18d5ca3130c348c451858f8222d441b83b7005e016c8c28406a33b213420181df22ce464c106805b095e12b425090ef1a2a35846db8da5216a35fc113822b198a0e246948cf903b6461e0be91a6909b100c16e81df019a032c05f806b0d7a460c36f884d094e12846c9884f88d60f14223484d85ba033406586bd0dbe1b0435f860f03be460c8c99167218e083405f805b230e0acc6af8da3061a02cc42687c109aa22d4236883708ce101c1de8d9a909b213442788b5105220dc3e3840701660edc1de830d233311ac6ab518783be460c86dc2b31af935b60c1815c990322c46bd42dd85ba358c0ef82dd019a032c05f876b0eda320486d8d6f0d7a460c8c786f31aca129c8c38d669903077c8b382dd1a9e0c348c98d0307123204863820d019a032c02d876101661efc46287d90ff220fc6b68d65208e359c85e918f1ade19c45e582c3058211743bf856d0ae2002c12582490d2207048b9c3a1115d42f61868389001a003c0e38459058535b68c981df22ce431c16e8d4f061a083402d80b30f8222d441b80cd017e42f46b69199080e0edc1de9172a3330334065860f0c22467285ec7c1116a1f448c982dd1a06077c106805b230635bc85e8d1b0f0635ac115909919d542f611390a98f0635aa16ed19303be459c863820d019a032c05f805b05ba1afc35e91830c1e18c48548307217a0894113919901661f0445a883723560ac46d98cf721ca148c6cd840d076e11aa8d5c2b11b1d46663b5876d0de6033405f91ab1b1612a48cc51ab8ed61db437980cd017e12b425391871b3142f616e81df230642f41588d26a15342f468e90bd11620b740ef80cd01961afc318860f2326459c863820d00b608946768d171ae635ec29184ad0f42102a16ed0bd2326077c8b390c7041a016c68b90a9116234746828c831afe35446bd822522fa33b405981010f7e46cc46286710ade) (q (ReplayFast.packedGroup 6 0x37c3cc41df8ec20c0c18380d105a603ac6a7417d8ec2355c04288f9063e0b4c6a1824f008b0a5c6994001819603348c9800101ba035406f80451a0632b468690b5229e471a022c00101be035406e81df019a032c3b08045044e05f424482dd08361f2c2458d7b1b3236dc1c491ba89171f2c16e800101aa037c066817d09121d844268bcb09161e0c640448b85ba1d84426848b148316845e2448b83be011411280cb019a000406e80df02fa106c6d28d91044e122a426c7cb019603340ef800101ba037c0be841b05ba03542448045044e08943868717071233b46bf8d750ce2213429d910d1af1213600080df02fa1f2c1c48d77084e35ca3e5c0cb019a077c00080dd01be05f420d8045044e1e6e8b390c889171c3438b84270a75106e35e918f1aca1b7c6c442dd8002035406f80cd02fa1224022822701ba077c065852d05ba2134855817d008a089c06580cd03be000406e80d501be0b744269167036e14b41c4822509161d842b786711b16106c6d481850472290220dc00101be089c2138da085bb1af48c7841b1b1105f60228227044a000406f80d503be459c38687610e2e100c2a082dd02fa4324655838917962f1465e86710f961e6a65ecdb70a4633e2655c7170e1a100c2a08d7b19da35fc6bb8cb90a4642d46408c3c82fb0b7402282270002037c06a80dd0f2e1f2c3cd856f02fa35aa3e5c7cb0f061f6e66190b51b411f2e66290b51b491e6e8558d9c82fb077c8b3800101aa037c022822708ae1e5c1c482250916040416e80ad2326431c1de856f1b6e330c338817d236234d23cbcd7b1aee32e42b78d44891732f465590b519e5115e6ae8cb51ab215bc85a8d5685bb1c5c02282270e1a089420185410002037c06e81df22ce033406587610d7a46d415582dd09161b7c8b484571ad5122e3b08d771b420e2422bc52317890b7600080dd019a032c35e8045044e035416e841b8dbe32dc6b590b508350b760228001019a077c8c182270806037c06a80bf00d6368465f856f1b26119c24584468557353c36f8d588387109c0d740458002036c06a8caf01be348c85a81df22ce34640228d290e321c348db8d2504560db20bec05b006e09143cd82c2808b000406d80cd019646e435e400183be464c06680cb000201146849047231e471a022c00105ba464c0ef9167218e083406680cb00b601140be8225044e22c48a180b30f7e23143ec87f9107e115c8c782ab03861f2c67142ab88ae411c86482ab224604040e3839b07120e2c6418d7b1aea19c4230845f001e0efc1e0858f0efa472415f42ab99f20aac6bf445799de35546b982ab82020e240e3417d808a00048c981df22ce431c10680cd0196016c3b08d6d045622c4155817d08ae411c3cb87cb0fb223143df80b3211e44f41c48bcb1a6e1ab469447cb83860714080838919d91e5e06580cd03be0004458919322ce431c106805b19ca1e5c059417d855635b411580450002464c0ef9167218e0834066805b0ec242640be87cb208e423c89e810107122f2c0e386ad0fb645bc69447cb9b22347c87784a503b612220bed0990556032c06681df000235b4458822b008a0b748c99167218e083405c805b01661ef43df88c3118a1eac3ec87f9107e1f2c86b9047224604040e383891a3a35d40be915508c1448e6768cf1217a118286bcd730712435a84cc2ab019603340ef80011ada22c4115916719ca4262155c0cb019a077c6b6918f0556115a6b6c00103be033406588b11ada077c16e8001228601148c99167218e083402d912301654556001806ea2471efc462883f0ff21f64863820d224607140e1800d21920e246b98d7f208e11846ba5123841a02e405f81d721921f2c8918d731a3a411c0ec81db1aea334c65c8671009e117c23680a4a2471d841c490d71796411c889c78323191f2e6948d7f0f960e2416a81c700160af2864d1a71aa11f1e3c18d60837f1f1c059404580020b748c981df22ce431c10680cd0196016c0228225044e14b445881b722860e2405987bf118a1f643fc883f037e1144823884d197a432408081c0a1933224855c7831b3132262c183890ce215bc2b890bd05820b0c22e8c890efe0e848e54cbd99ea15bc678484d9b6e15bc85344519b221e0c6c541bfa326077c8b390c70196033400080451162083402d82dd044e450c05987bd1186212c05f86bd231e1b0436f8d8b1b1215bc26a91db1b0d011600081df041a0334065884d0456011445881bf197a115c823918f227a0e248478d3708a1423e67c84ab19e134de02d918688af08ac000919303be459c863820d00b6347c6778457020205f48d24cbda2ce35548c78ce4916322c4186830f1ae6463c6bf48b1a2ce35446aa918f231106fe022884d045600048c981df22ce431c10680cd0196016c05987bf118a1f643fc8457208e463c3cb81bf0382002c08082c3219233e20dfc84d008a1e5c3e088b50fa2166410681bf0712423c68e47978f7a230c3f481df22ce46ac68c445799de35546b9810122a90116426822b11620aac0228451a2fa34a2022c1df22ce000467280b10376075c16e9193218e033405c805b03b2076c02284a5095612246788cd7197a05f488090ab1a660b5401b8245057a1fec45a87af00dd01160ed80b1037206ec3b090a70f96331424f845708a20b5417a8da5176e) (ReplayFast.packedGroup 6 0xc5410c804500f6000402d80b30f8222d441b87d1081a459c6ab88f91aaa43742608ce90b62040428d852b02ba06146ad48f9877a1f2e02d852da3461012206c48b062a086402288f9006e10340228219062a01ec02d80b30f8222d43e8852d0002016c6a090dd0982339c2d881010a3614ac0ae81851a8d14b600084530a59103618a821903731e6403d805b01661f0445a883700020ef40dc8d3b081a033c2d8851b08091036042876105a6093c69541b9877a016c05987c1116a20dc000861b1ada103428d85b1096e1f2a01bc08500f6016c059804500021d8418b916321ae0b3c16982d5048606e422980371b0d114e26085ac806f1efc46287950f7a230c3d9807b00b634c465d803708a506e603d805b01661efc46287950f7a230c3d98c89006e0a5c6a18cb3077a06e2644c7bf118a1e543de88c30f6601ec02d8d3319620ef401981b98372023247cc31500f6086402d80b30f8222d441b80011aae34e447c8d5521ba13046448ce891f3000402d83bd0c3610346b6851b1ab212dc2d8448b808a1f6c6b0808511f235344c2848a991316c4080851b222126166b0808511f2353414b919e8fb7000489646e7860e0c4469d4045808a167437389851af6003e3ed807b04320e2400747db81aa037c3ed400f9b6e0c3c8238d8b095e021c02d80b30f7a1f0446188b50f661fcc6448ce51ad6003c69a8da1216a12cc8478cc29a6b1dac3b6876109921b2437786ab17b9003e02d80b30f8222d441b87bf118a1fe420382b1054a003c1dc8db31a6a0af46c1824d0c02016416a827c99cb411c6db8d8b095e0c3c02d80b30f7a230c3e088b5106e1fcc64480670f7e23143fc884b00020c642448da119ca34dc307829104861aac1614ce5861e021c1db800f08d20b0c23686a309a932266db830f1b16016c88f8d48930b16743738d5d010e23e46a490e7010e0c5c67246e7808a16746db80010e2a1c343b08d991912034c06e80d501be35ac6618da1010235ec86b8d5d0ce20e244c290f70632034425a8d8b0dce18d46d9861117ad1b9e18c86e706720a9c17a8d34a1ef1d8406e8d6b01be36846db8d4921ee43e4352861317ba1b9c6d950f98e2a1c343b08bd7085218da87bcd491b6e1c5438687611b1618fc30d8bd6a1af0c5c8b84c898b3a36646bd80450b3a36dc255807b00b6086418a80b30f7e23143ec87f9107e435c8b38d5d0ce20e2464482c30016070286bc0450b3a36dc255807b0432016c18a80b30f7e23143fc8d4921ae35743388389048e0b0a86bc59d1a9201146db84ab00f6086402d83150166435c873c29b1ad5435e04287bf118a1e543de88c30f66167403d805b0ec20c5c8b882cf05a6330c16a82430066114e048808d08a606e60dc8010a11f0b6c84750ab810e016c16e86a109aa166c2368405076e11a284cc4dd01a1423e8ed80908913021c244501d878a03ac24d4489896603e4244846aa01b459c6a84da98536358a36cc29d1a71122e14d8d6e812300cc0484045800216740228087208e12fc233846b1b1611b41db86d91b42122c04384bf08d6008c0efc1df0d791b6624584a101be1af435f86c10c1e135480e8d36808b167424580450972167435e86df0db235ac1588db2808b1674022848b86360c8480640458b3a3684022848b1aba36a410c8d7aa01b35ac14d8d489b5316746cc8d451af535b624f805b21cd351635f860f093e037c03d805b061a02cc3df87c1118a22d43ec87f9106e42f469b8d8b231e188c6a482a11b6534de02d8406891716743b08085091501162ce8d991b4201146bd4d25856636ca022c59d0986362c1de80bd0186127c06f804500f6016c10c8ce51aba0c3405987bd0f7e1f0446188c5116a212c3fc8837080e183c35d86c109aa11b422a846f08ea0b046c18cc305aa43da672c761091723e42454cb781ba035465b4ce39a9e0a6c69c4c8181661ef4461884d909613523e5c29b1ad11e666b387978536350a0efc08703be119a296c29b1ac9137e25182dd80b6166c205422d880a01bc28d817302e101163cc81bb037a01ec02d8045045a132416e830306360c7c3cb8d512282358c06a803305b643e404642dd845a12e400086bd05ba021c233846b09be122601180d085bb08b425c86bd0db21b7c2b78d670562366a116c04500f61dbc3b6822d010e12fc233846b076e0f1424d808909120c0c3cb82dd0a5912263b6822d010e12fc233876f08d60f1424d8023091108b611680458ade1d841c480450042007401180c701920b4c8cc47999af61d841c48d5d010a23e418f848b85a640346a4448980021dac35e80d10d7e03ac89341df89be03420dbc29d1a8501162b787610712077c0db808511f20c7c169824f008a115e3b08085063e0b4c01784bf08d501160228d4283bf0e242b781bb037a01ec000805b080612b424581df099203dc25c87991aae115c043846701aa00cc068846d011e0c0c87c41df8ade00043b7876d02fa021c25f846708d600bc1db83c50936077c074848901a20c7c6ac448b895a100c2b7807b00b6122c26484b90f32355c68c8457010e119c06d803308da43ec181830705561af23ccc4b90e2a1c3404288f9063e1af435f86d90c75122e2b780010ede1db43b0817d010e12fc233846b005e0edc1e2849b0112077c2448457063e0b4a244c07b05bb)))) (q (q (ReplayFast.packedGroup 6 0x183c35e86db22ce019c01b807b0002016c3b084c101ea0344043897d008a0e9405944c18806132401b807b00b601ac3b085bb201a34640598389008a117e4be884e87830ef423043bf8ec22902082c333014d000e0018105043234942608d72820b000c8959167020a331c01b807b00b61d8405987bf118a20fc3d78c831aa235cc6bf9047098235d46bd838b8ce22f5c5e5845f077e0f041c583870efa11c423988ae8f5f44ac8b38105198e01ec02d80b30006132401b876b0eda1d845e887830f5e0e245e586710d461aac5e68bc90dd218a46c584bd1b0d1ebe6ae84c11aa9000e082912b22ce00dc03d805b0ec2000c10c83131a4a35446bf84bd1aea0ef43388bd7179621040da88b50f962b9c3d78cb903fa334c01a818d00dd000e8959167020a331c01b807b00b602cc00187bf118a20fc4128d7b1afe12f46ba83bd17ad20968959167020a331c03d805b01661f0c44f8825000646a422dd1671aba12f43e088b5106e459c47c8d5680070414061912b0632019c01b807b00b602cc3e088b5106e0af46bf845b0006183c148824d054e34ba001c05b01661f0445a88370f7a230c3d580671a6e0a9c1db8003077234bc0378d71049a01640c68031020e334a22dc59908061c3438b854119da148c61e86ab08150af603d91d9030b1e0c4c24105a256459c01b807b00b61d8426284bf098634940c28d73190a35546c58d8707120c345e580b30cde19cc3c087bf118a1f643fc883f038a071c85e800b88b6163c0058105020645cc15e4d258432086c6bd418580f6016c0c280b322560c64692830d211e1aec36d90daa11f0c3431290da9a4b44ac8b38319211e1aec36d8d24a11f459c3128d258566357a0c2c4bf098a44ac18c80450c1e1aec36d8d25097e1f0445a883700b606146ba83bd0b4210120c2c5a10309403668e830d1a3101163e088b5106e1efc46287d91ada34dc0228d749b6702148d789c69b070c6c8a74d5b893a122a6a3c7831b42357407c8d1a9a6b36843c18da49a67183c30a86bb0db6368a698c8c5107d346e042831701a13396043846697bb128c24f90d4866b03d406842cf8ec20214167833501a12f6607a824097af118422d8d5108ea435c65c4bd18f7e23143fc87d9043201ec8538985217a1efc462883f0fb2086424e80bd018600dc03d90a7130a116c1c4846d08de11d40e28d85198a075c02980a491ab34e486b8cb28ff736dc2dd8d288fe7346c65c47a9833e112a0c2c05b0f7e1f0446288b50fb220dc022840482fb05f430a8d490a46339a0becdb30a4633da022c219006e01ec00683bd038e0e240be4037808a061401b80db01be0b0a3a9c5711ae51866059880b02b900de0228001006e16b22b6c3b7077a06f46c9452d8e2a1c3435e86bf0cc218ea189c20f1a390b0e68e8243a03635da0dec08708d500de0c28045098200dc6b941b98536350201bc185008a12dc6bb8185008a13146bf84bd096e12742cc807b00b61dac3b68761006e0c3c0dc86ef1aea320c6b1856d0ce21b245ee81bd070e02cc3de87c1118622d4425883709aa35b42398619221106e60c28045097a35d418981b9030a01142628d7f006e0c3c26084b7093a02f406780c90b3201ec02d876b0eda1d841de86710a5a2f5c30886190d4a2f7437486670cd62f441488bdf0e4a090c83f82c311aa1fec46b88b5116e20dc3a9854b080914b638a870d0c1e18d46b68661106a0ce446282d50ff20b02189c045097a06146ba849d00f6061402284c51afe00dc187805b037a02cc3e088b5106e0ef429641b9808a00dc25e81b9036e0114262870d09821c5431f81851afe16643b0867117ae1a9430d86170c2218645ee8d4b0cce0ccc5e88b19054e1a3c3d441b9830a01142628d7f006e0c3c24e807b00b606f405987c1116a1fcc88f8d3c806f06148068045098a12dc3b5876d006e1bbc0c28d7f097a130424e87150e1a18fc67181b9037a0c4c30d8d351a750c4e3b090f317b106e60dc8309062634ea01bc185201a061402284c51afe12f426084b7019e030c38a870d0c7e00dc6988ce51a36061465c4ce58ede1db40448475092e3392698c7611aae442c16790f306662f62672c761176b2edc3558bb4806f0614022849d00f606f40dd8ce50f9600dc68dd0d71aa100de0c28045098a35fc25e849d196a00dc6594ce5830a01142628d7f097a12746ab8d43006f0c4c01b47cb80660ef423a808f0f6e22d441b87ca998712dc2608d88830b011400081850b5932ee033831901a1061602284bd030932c668d901b1ad1322663f901b1a32435c6574c7f997e435c6ac4c7d9ac2435c66248218e2a1c346444185830a037c06a80dd015e02b410c8045096e10346c98d69197e435c6ac8389048b09144628821075109163ec87f9107e09123edc76b0eda132425290a70eff0c8465886bc830b01140008185093a16b22b8c321231d092e38a870d06361af435f84530fb5092614d82a1234106160c2830d071201ec10c91cc848b0e24186821900f61d842b8856d217a19c422e82c3130e0b04236869100160914125824905aa1dfc0e081d70742022c4578c7d18fe01440554cb18d7e18943794c8986361af435f87db8db618ea206c4b7098a36920c2c045081a0612245c0010b59103600090b8830b011400087db030a114c87741858916) (ReplayFast.packedGroup 6 0x114059806d0f7a1f0446188b5109620dc26f84d51a223664236808308cd0f06001800101b6035406f8d23197e430468642cf8006131402284c3097e1274061800b061a01f48a8831b0002016c3b080b30f8222d43e883c1059e34340da828303aa33cc07d810908b3148c8e98cd88783000c000805b0ec2342414181d519de03ec084911919a90b3e001800100b61d840368d0b1b320a0c0ea8cf101f6042429191d319ad071e14181d519e203ec8bf400ba2a20c6c00180010ede1d841e081c722ce3564680800b01061fac0ea8109059e32ec228c0eb01ea082a167c0031a020a0c6748761010600040ea8109199e05dc01a83a700b612fc26284c3030a357415e82c388b201be291806f080a20cc3d540af800600043b08d051aa2020c05741c7863600040e388210d7a01a416786d8838f0f0418d8003018612fc26284c3038e0af40c2804506220b0a1e0c0d501be31fa161c07f093a0c6c001805b01661f0445a883700da34340da8d330506439467942bd800600043b08d09015e35520e3c00300021d8467f80af1a71061600180010ec2342c6ab80afa1c20752036c003074e115401b4045843a088467a82831a2100de03f805b001e02cc30787bd0d76230c360884c801f016c03f87a11ad9000e00180df01ba036c29a82bd00f600dc00180af008a14d422d8d7f01be0004228831900ce071c0c280dd01aa003c2448d750782210445a883701b60b0c65583bd0ce235ec68e805b00da29c4202819f0a3a35e222dc001006e000c06e80d501be14d400784510632122402280d30ec20e245e5897d197612dc8898001006e000c06e80d501be14d400780d308a21d844be8cbb096e036c6948db7096a12dc22d800288a3011400080370006037406a80df0a6a003c2288cb91afe34f485a8d750ce2117c29a8001006e000c06e80d501be003c15084291af9117e69e8d7f0e2a1c3431f8d730c36317a228c045056e000401b800301ba035406f8535001e036c3b083891796114420190470ada1e0c338845f203634822b6c4510a6a353400080370006037406a80df0a6a003c15084291b7111463b08037008a0e2429a87150e1a18fc5e48535006e1d845e586ab2141011600180dd01be14d406d8045057b32c415e40458006035406f853501b632243f9879b0006035446a80db01be322429a8c7d000200dc022856d08a201a46a3456d8e2a1c34201861b0c7e27046a34045800200dc00180dd01aa037c29a800f0e2a1c3425a863f08a2186c62f86a309b20112007c7611ad235dc6d28c7f07121e0c5e58da10ce2364c25e800e8a6b14d425c8d83227114d600180df01aa0374069803700021d846b48d77197e31fc18d8389010225ec06884c5098606d400180df01b6348c22dc0370ec201b451e9159077d106e6b384a91ad50e2e3b590fd1b6d0cd61588d4a862744546a64003800644e215ecd63055742a46b742438ed61db43bf41c59ad6148c675404598ca1aac6304003806e0004192912b00ce459c18c8003093a002c022841b230207146bf800f01f2034435689c6838b460401b8d5b08bd0116005849d0632100c256800f0912360c877400f8b5a3682005c49d094216b45ee40038006002c10c831304863492005c00b000644ac18c916700ce0c9401b8001001e106c0e3877d038a01120e3cd771afe03e424487fb01a107163b081c4808b34fc6b0400f9986003c02281850f06117a0c2cd77096a35ca022c00f1b4a12d46c8400f8972130c6c4400b800644ac18c9167006e01ec000805b0016003c66380b30f7e231441f80450f5e01ec89591670632000c005800f00ce00dc0008761030a07161c4897d0f06034407c8da4801f0c9402d86bd0d7e360c155860f1aee15b418690ea8017000c895916700f6016c00581b5198e02cc0078d77096e35ea007c7bf118a20fc00181b52256459c01b807b08b6003c25b84bd081a0f046c941b5898a12e46d0400b800644ac18c9167006e01ec000805b0016331c05987bf118a20fc15e80459aa235dc6bf8489078235d2005c07b0ec212fc25c8d931aee321c6ac83bd061a0e240598bcb0f7e19bc3398781118a1f643fc883f038e002c0e24003a2560c64033803700f600043b08003008a086410b831301ea349467680d10b6214d4040808712fa35cc65c8d75036a1f2a022c00322560004022833507161df46bd84531ae51fee6d98d748efb459c01b80010b5a117e3b08d8b1aba36dc8238389237636621c5c5710916362a19ac07b00b6000c8958319008a22c405987bf118a20fc8b380370ec20cd43be8c831aa235fc6b99047071635d219ac00322560c648b38067006e00043b085711ae635542dd83891a3e25f419a4045800644ac8b3807b0002016c022845f198e02cc3d785ad1af51ebe3df88c5107e44ac8b380010b5a003e01b807b1b6e357400783c11b31117e201912b0632459c35e86db091635ec264803700d61d846ae8d450712117c6cc4045800644ac18c916700ce00dc03d805b008a331c05987bf118a20fc3be8d511afe0f046ba808723091df6001912b0632459c0338037036600043b0877d01ea03444be878322e91df62cc87830ff5011600184c922560c64033803700021dbc3b680450b76347407a80d10102021c65c84971aea130623a8992808b44ac18c80030d7e)) (q (ReplayFast.packedGroup 6 0xa841df800b01b604ac18f82b10f310efe00180010b5a011206dc00101b6037486f8cb685630ef4253807f0dce1d84041800103aa042407d828300b602cc3df87c1118a22d43ca87d119c60ac4195cce7199a443c8e942b18ec2020c00081d5021203ec02d8247002200d414d8cd08543003c00580031a060a8419086bf0c4a0ac468942a18016071e00181b79a060a6c67f412b880614b2007c00b0eb6003a082d1951a2e353a037c3c100b6333c6748037806a4752007c003098a011425c83c10986127405e80cf0186016c6818d0b1a1a3424183807f006e003c236846f08ea183c6838cad00a6029c16a832a8017000c1d3800100b61d84005806f1a0a45246bf808303aa44dc016810919a605dc082807d061e19c46ba846b093a12cc25e83c11af6087c8ab410580de02bc18b8d5080df002c000876f0eda071c0379167063206dc1df840d0992021c233846b203a32ea037c1c7000600043b0810500de021c823846b1a1200b40ea406f820a002c87181c700060e9c000805b0ec201bc04182830fd607540db81d701f6042418b845f0b62146c0c282a10ce2350c6c38cf119ae091c295803502ee36540af87cd0fa6230c44f87c90fea04ac14484ff0c2636042118d9a85430a0c6ab8ce9043a11420c2c0010b6233e466f8d4d1b22087401a81770a5606146d787cd11861f2409584ff054242446c2445f862e000c02281b508a2116e3c190d488a31d84041800103aa042407d828300060e9c02d807f095619c46678ce902ee056c3e9889f0f8602cc06d80d51a32430465a41b5800601143b080830002075408480fb0506016c6b08db7030a01f48c087d3113e1f0c22880b280df000c0008d091a2a114c0374105838e00042d6800b038e000c00081b5010e11ac0169095020906d6005840321c6071c00183a7000243bc0da81b7062e469c03e91130ec2020c00081d501f60a0c001804519f232f4888845181b6035418841b78ede1d840db440d800647121dfc003074e00046868d15091244ca167c0cf0186000c1d380010ec212dc20684bd1a1a364c0ea867100560b4c6ac406b893a000c1d3805b00d601f405987c1116a1f440c2867119e2446466b418580b60b3a035c49d019e030c02d806b030a01fc059880b22350c4e6788cd7057b01f401a817722ad071e38c870d0016071c141836c80db1d8406780c30002075401582d3021203ec1418003074e01b425e82bd05bb087467c8cf1058719c467442bda312037c24e8003074e016c16182bd00fa02cc3e088b50fa20c4c02d861b059f33e488c8cde8587037c24e80cf0186016c0078d9d1a86061467882c319ad01b6141870d08061c5431f8761019e030c00081d500560b4c8c4810901f600b43f581d701be132424e8003074e016c38b8045098e1504234846d059e01b4864807d01661ef446187b3109613542dd83bf0572024c16e86a1062334a48608cc485bb168461d42cf800601148c4805b1b6e35746a48cf519b60b0e03e824702ee1e72036d18901be000c1d3805b00da0af403e80b30f7a1f0446188b5109620dc855859b222233e215ecd610c3634e2036d18901be016c3e3807d00d9071e00183a71a2a071c8b382bc838f000c68a83a719fe071c15ed133049712f403741c7800644820dac003020b3454037c7831a2101b605987c1116a20dc16e400b800600043b78761063645441e0800b1a0a020c3f581d5003e04240368003229234143b08083000207540848cd302ee44dc02d849d097e13142618d751af635cc1de806e8017454418d800300021dbc3b081050496041400591510006071c15e831b036a1af215ec31b020a1af4000882100d2417a0e3c76f0eda020c0408087195a125c2608d0a836b019c000905e820b002c8a883c10006000438687610e2e030c24e84bf098a130c02281c7020a34340da8d930506075403f8cf30a8203ec2918bc5074a44420e3c003098a0114261849d018645441e0831b0002016c3b082bd1a1201f4186828303aa02cc67780fb02121f0466a88b502ee434a082c003098a011425f849d018645441e0831b00021d8408281851a16366403e830d038d04163ad810482fb148c8e9410582fa459c00184c5008a127405e80c322a20f0418d8d01061a00dc007846d08de11d43078d07195a1aec029810482fb000c2628045097e1274061915107820c6c000876102fa350c0c28d0b1b320c4403e81c682fb000c2628045093a030c18d80010ec20b0c14181d500560b4c0be830d062234e20bec3bd00fe45441e0831b00b6003c059860f0f821aec45a86db106e05f420242c380061314022849d22a20f0418d8cff0622003c30786150d761b6c689400ba2a20f0418d800300021dbc3b0800b1a0a020c3f581d5003e04240368003229234143b08083000207540848cd302ee44dc1d3805b093a12fc26284c31aea35ec1618d72801745441e0831b000600043b78761059e002c125cd0d036f020c3f581d5003e0424036c45101a1002e8a883c1059e000c000876f0ec201b400585711a12020c3f581d519760424228400ba2a20f041678821208e01b418d86bd00160c3403e80030002016c125804517ba02cc3de88c3109606dc36091510782000c1d3845509a901b618d915107820b3c35e86c10d7e183c005830d00fa000c02d84a10916) (q (ReplayFast.packedGroup 6 0xc340008c8f218e45440828d0d1a2601b467d80db055233f2036c0610426038c05987c1116a20dc203860f0d7e13142dd8d108017002c89591452272000464b80db00ce1db48b3807505fe011c037400ba27244ac8b3800b198e45140be818500ea019c38c870d01b61db403682fe80eb03d418c80670e321c3419c807500320054148836d044a02ba0c2c389043200043b08c9b194e12ac3388245179505f68a2912b22ce019c00087190e1a324c036912b22ce32d40008c931aae45143b787050e321db406d8d2d06ba01d402490f1009a333c6a9849903c20d5c23b8aa2815f198447d8cba80174514895806700021c64386800b193605f4036c04700d9002e8959145015e002c0be804700e905f608280f50632459c03387190e1a1db406d82ff067201d400c801505220db447d812b844a034206dc0670e321c34025806c80170e2406d8389010204140008ca501ea1c14386876b0ec2002c3ac8cbb098a16ac5e782a906ee0dec6488b5f147a440409d915c820b0c64312917881b700048a88c9d01ea1dbc3b687611916125c23a8977176616ac11384c5197502be8a8912b063245148b3806700021dbc3b68c931ab202bc00c80490096011c878909f009a0a446678d2d092e32d46a9862508ea07846af85ef158902be0009167192601d6033806f8e321c34036d0bf06d901ae0b2811880b7093413e4045883214f201bc0371a460364657403781c6035c65f4035898615c200fc31f0d7d003e3e180b28017033406586bd22a208dc19991d68007066403a40018006000402d87610016003c6828d632292020c14181d501b600ac01680fb0212007c6ba904708d611a46b980cf093a12fc25984bd08da02bc1698cc71afe35ec03e821f00de02ca00fc003001e45246828761010600040ea810919a605dc07d800b01b60e9c03f801f1a7a459c6a881050ce235fc01b8035043e08446bd8d1d098a406c121403580b600d40594037893a129c3a9403580b61f1200fc00b1b52003e00580030002003c00f806722ce041401a80372172011201bd047010e113c00180010ec200dc8538d0903aa00b423584bd08b500de043800100b61d84035803703aa036c01680fb021211ac234849d096612f423682ab00da01bc059807d00f2357465a90c1232d01be02d87bd0f82230c45a884b0fa201bc67984591b4101be36484d480db016c6b08cf9057a337a01bc0030002016c6818ce1218e345406e84af01661f0445a8837006e06f41db84050a36148c2d88d1080d7000c000805b0506340c8638d1501ba12bc05987bd0f82230c45a87ab106e00dc0de802d076e0f146838039045900de001824b1a2900d603384bf0642077c121401f8016003c823844f003e06e486c401f8016003c00f808700021d840e381d5005a11ac03684b3097a34d200fc003000212fc0de802d212a06da007c003074e003c00f9167081a0a0c16e800f003e459c2068761010600040ea81090016036c141918900d6016c3b5803719e2335c6ab803502ee01f403780b3093a1f6c8c08d9321fa3662037c05b077500de007801f22ce10343b0808300020754084800b01b60a0c8c4805b0ed601fc01b80b3095212ac24f8db721fa369201bc003074e459c0e2805b0f7a230c3d5806f0ce200dc667406f8f7a230c3d5805b006e337a00fc06b0016000c00081c70506007c10e804508a633ba00fc00b00d6007c3cb90d8803f003c871800b00d6071c041828301b61d8400081d5005603ec084801f00de04ac25484ab093e0e2c6d2412ba2760b5403f8761010600040ea810901f61fac0eb80db0506016c05987bd0f82230c45a87b30fa204ac14d8ccb011a32cc1798d2a8257016c675911919a101be3b080830002075408480fb0fd6075c1418451030a06d2035c00f0016000c1d3806b22ce103414180db05ba10343b080830002075408482832312100c877805b025601bc1898d5680df00042d6918900b601fc05987bd11861fa43d58003074e0a0c0e28761010600040ea81090fd6075c25b82cf00de1f2c3388ca904660c42095c40d0ec2020c00081d5021203ec141840321de000c1d3805b025601fc05987c1116a1f440e2817d0ce232f48e98cde82fb016c667817d1ab907161618cf88257016c6ab8cf119ae366403e81770a461862035c00f0016000c0e3806b008a0efc03682ce80d7002c00790e3038e1d84041800103aa042407d802b0506036c00f85ad001e438c00581c701060a0c06d87610002075401580fb0212007c20190ef00b604ac05987c1116a1f44195800f0016438c0e382830ec2020c00081d501f6036c20190ef053601aa095c7170e1a100c2a087150c7e01fc6ce8cf11b32442c29189b880d7359c67581c500fe444200fc761019e0b4c035400f8016000c0008761001e04ac00f806704860c842b88d0901061fac0ea80d102120a8200fc00f077e003c00085ad0016003c09581c701060a0c000876103aa007c01682491a763504158862306690926005800f0256071c04182830002036c3b081d5003e03ec01686e705360922158c6b90e1a1dac3b68717083a14ec21684270de509260058d671aca33ac20d807f2222092428d841c85431dbc158412b801e002c000876f0ec20a8404187eb03aa007c084812b04860c8406882b181ee03b4105412b801e) (ReplayFast.packedGroup 6 0x1a4c33c89e29137199c1e048958d3e1e12448c74b0a81223e19e8860911b1d2c1b6488787e62216277838e90fb0fcc1c941e983d20ddc83d896090f71444305867a90db13bc20648038bde200a0f4c1e91385218e3298ff090930fe41d341e983d2160c2bf884890c31d2c426c16906d9212643189ac90531cc43bd467993be15de351867883d3046c0f48849135907a60f4857709de21344e189b910ce16742a587df90ea17022bbc1e9023601ec03f80791052218448c823111ee050c4b0839f03de1f7c382886510fe21b42dc8577138521b62e085990b4226e4425c74b02d2156c29d482983d2046c03d807910da1c1443f9027138507a608d872300f601e442589ad1052150c2a585550b7e26e447b84ef2062050c845891912c2265c0f4839f0e0a1464438c68313bd21061f9904a9053212c4d6873510823fc445c88c10eb61b9c438882910c521c642589ad0eb6046c03d80790b7621b60f4886390c22462420c841138521860a4813d12c20de447b4829823601ec03c81ef21060e7c414484180f601fc2ce85770db6219c46f88751082170a42cc9c3109f16742bb484d80f601fc27285791385212e08d88498a9e270c03d807f101613a4423c869108b215428148438cf6277a420c22f0e6a1e1436287d713c520fe3c8877a906f051c1b148338bbe1774018482f8bde144a415c4c90b81202e2bf880a902319f4408482991ee050c4b0482786660ed240cc513067620641c64825a2b63fc2410c33f0621207e34c89df103a273a23fc07f00f211fa40ec07f00fa203a40dc14906b9205e7f888bb113111fe267847e902301fc03e8693139e277c407c5cf0cf5202e27485789013020407480d0900f005c13c47fd8b2a41740688081040d1fee02980a48ff31fec10b87f88ff71fec74e821f1df11fee10e821904423a7a3fcc21b04323b0a3fac221043e3aca3f9cf77043a3ae23d9c03b00ba035c3f9806f091a1eca3f9c1e501190c1e18391c08fdf011c05247ed8d3a12623f5c0bd01761af23f3c27b04fa0d041af45e58bca1c823f2c5930ef50f3e2ca80a6879b0f3c1e687208fc3054c2c982068fb70cf482247d986721f5e3c883b08fa7203c1ac47d1806611ec8cd90cb011d1f361d5877a8f9711040d5412b80ca04aa3e4c389038308640e047c786be09fa296c52d01191f162ab84ef21151f0e1dc84048dcb11ec04746e18dca1b843bd47c18ee60ed23dfc25104f10f0e1e1817c8f7b12d40be47b989b61bca3d7c6870a291eae1f8869920b60f02107c20f0a5b1ee4296823287930f241e387208f4303bc0d1804921751e7e28b879d8dce17023cdc6730a2d1e6602590ba8f2f05c41b8c74b06d50da61b4871306e11e568df87fc8a7f04fc29f446180fe11823c9c079222d197e3c8865e8b570154820406f842201ba048c0790121000600085aa8bef1c942fb41c180f6070215fc07d057d10260308408880f0184203408d80f2023222ec07f08b91016030840488170184205428980be0a220b1c05d02c5057602e815c82bf01740af416180ba05820adc05d02b5023e03c808e812701e40494781899e3fca1acc72906b1141e39385068a0b1c9c28245038e4e140a280c7270a010b0603e82c08bf31c942fc45f38e4a17ca2fac7250be9071639581c480070194001477f917a22ca3bec8bd111d1da645e88608ebf22f44424515919614523aec8cb10891d6e46587e08953230c25447599056206a3abc82b10211d4e41588088e0b20ac3f346e790fa21ea36dc87d10d91b6643e88628d5b21f442c467390fa2122306c87d0fc9182e455889a8c1322ac44846079156211a302c8ab110d17be46b88948ae3235c446456d905222821d1c871074514d644f88168a5b227c3f744c1918a130225bc8c5096d14ae462882e8a33234c3b4451791a21da228ac8c90ed1144e46387688a23233c3b444df919a1da21d1c81f0745130640e83a280231e7c00844b78f2a0042254c7930021122e1c48219061a0ea2244c10100ba430a0eac20f03a911de03190be88d71d0484344698e864222233c08520b111963c6906288bf1cac814445b8e561d7a055c0810155029e04080a688b31cb430343618e620d82228c08708c9107604384688523019c14842d3810a0b4a166c08505990b4604282d087231d841c8441b8e561d5a206c72f0a25029604080a48147020405140a9810202a20b8c06502e10f063968604877f1cb430643bb8e5a18221d3c72d0c150e4e3978518871f1cbc28a438b8e5e14421b1c72f0a2d0d7e398835e86bb1cc41b143358e561d62195c72b0eb90c4e3b0839286231d841c741cf8106073a0e6c0830399074e04181d285bb113c00542cf8002329a161c00119450af60008ca08563000464e42ab8002326a150c00119310a0e0008c9484970004649424980023232122c001191d090e0008c96845b000465241df85aa0d3c13c41d580f603fc0ec81c0838f22ac40341c58aba1d0c3ab41b98372076c0ec8e0e837338b40f08e70836f1fb411941b58d3a12420c2c04700c644920bec069083905d64388826820b1dd41d740db9052210a059c04b2091000e0248002815f136c248407591861f5a037c0fd02ea056a005c75b001501b60168400806b0424018400ba272002c685912b22ce471401a8d09077a129c1908d051a02))))) (q (q (q (ReplayFast.packedGroup 6 0x17d2695c71b0e1e14f231ec7911a5518e631e870f0c7135666ac8ee503c238aa6acc1e503b2387a6a1c6590e8e350a6abc7350f09355634e80a10935354e6a98dc51b76076c6e14d539aa636fc0f08dd09aa707940ec8dbc8f5b1a4c1e040398072466c1f0852b0f5933a63478ce89aa3019403383689a9f158c83c4d4d8e8633e26a5c1230a0d35262738500852f0a4c14b8df89a8f234c4394d458e8a33e245ec69b04e622f48224d4380d2019c6a0c5db0c7534fe42e88729a7b0d141c84d3b82a605342c9838a9a730f142284d37842642b20b1c2170202058a69ac21d01fa05e40ad46f187a61c82185c19702e10a2618582888ddb1bb43b986f09a6734cc69a8a0502462b4a69ac11f024a296a699ca2d155604845bf4d2f80ca05c401280d09a5b019c148802701a134ae3b0877a9a531cdc7f84d258d2211f2690c4ef1a3f1d2c39047bd88921ef42264d1d8b9e17ca4cbc67f0b3a265c37d86f90cea42c43c249978b3a19fc4cb857289fb1bec27e85f6902316144084ced8bb633b2241c6910116144430384828f371d2c29b45738afa16742b947818b0e1e6c3c04d198d42175433a4d178d3a028417e4d1387ce0fdc018406d802e01b2686c0530155341e1d783250d9d34161cb88a89a071aac30f4cfd8c9627a267dc74119f31e3c19a4cf58102021434d827305fd33ce4288cf190ba149a677c2b9138d33b632e83c090070f041df85cb04c219dc40182e899d707fc3e64ce984ca17e2673c66b0669338e1ec903699c3133c3cf4cdf86720ed266dc9e30b8522ce2ae88b299b322d465c4cd78d5a140266ac23b040d334e2ca849699871a446614cd18aca1032667c5151172333639a8ff099971a0c49d4cb1810202141998cb083df146438281ee998f098c132895c998b173c2fa4cad810a32b466281db03c239b2662ccad0102021470581d91c5132d60408085010606ec0458cb51c3a0b5c70d4cc38d0a266a65fc6510be932f622a85729973154465bc4e90a05152627385490a05216e3ab885a8fc30204012801501061f841014cb5810202140418e171dde0b6c7784cb38a221e943664cb18d2e0bf2454c8a90a2132be28886050be532b604080850106386c77181e51cc132ae30586769953021c0418f011dce16fc77f4ca78cfe1a244cd4ca592521a144b54ca3994627ac345893a994719fc342893c9943194c2fa4c9d8b3a15d2048c0332336432c0484c9b84760ec23d3c7a70a05326604080830476080a422c84509bd325e45a8500904b1c8c4124c958e8615848364c9383c238ba648c31d04aa0a42647c3191909323602980a6991705a4277838b084614f2644c7710ed6096e12d825d0e41321e43388750b8532161268290990703e42714c7f98fe16dc2df8f1898ff3ec42dd8f1698fb2f747eb85bb1e392f762db85bf1e3d1e1e39d878697af089c0684bd1805a273c7fc814e979b2f346fd829d1ea11e660778798979b0abc14c82ad1bd92f2e3438870979344d445b4bc5882200c25d9c5cf0bed2b9e3678a418f4a22fa51ed14b0ae9023e23a808e93cf01540a949e38dce145a30cc05d0c31277e02c8030939f17844e1c7490e4127062578611080d26e618c8338935b19dc15b8310932f1b6c46f886b0c161a8c33a89858dee1e1217bc2f701d6029a4c0c3b103fe1dea4bdc345062125862ca80a1041524de49b86550ca22e9249bcbb10ca62e8a48cc0a505f923de32586ce91af11bc2e048d58ece210c2d0885111a73fec3c2445b8ad2116a468c5a10ffe21fe3b3854520e921c62e685f490b31a94367484389ce151428145718c3e15c4440481189ce204240ec6e711bd20462a2913f0a06215446d467982760d7a332c7450cca15de3c6833482af04240e6415182ae005c0a845678d461e1a0f4c1e9113a01ec46a856683d323540f4807b0acf01fc36d885883d323542b389ad0e4e07a440e851683d307a44f3807f00fa19e4408857703d2407c4f3481183d2279c334866b139e1a1c4f146798eca2354408891903d2279c03d80790cf207b411786f58f1e0ec233cc811123207a44f386790462234a33cc70510fe150c46a81e911a2279a2b3c8d5102224640f489e700f601e437a87650cf2150c2ac8567137223dc2d08231210607b43ad88748cf31bd433c859110e2265a33cc67911ae273a37ac8d5103a145c03f807d0dea210a40ec81112320e841cf839b126e25844c089df067e20748228273139d235640889190b06270a40fc109039d204646a89c303d2279c03d807f00fa15f4427886910d62154303860b130a26b4274881112f6273c40f85778f1a278c2bb89de903f07a44f38669038a106c4dc870f0a8a0f041eb8500902319f4408881f13c611fc4cb497b91ae01fc03d89c30afa213c435860b12f5261603f807b138615f4427886b0c1623542c98679139e235c4bdc81d13bd19e60f489e70cf20fcc33488fb871623e638d83c091af1a044ef48d5938607a44f3807b00fe150c3c7857d0b3a213c43388750ffe170a469c56911ed23462e1855d0b4226e2467c78f0ef523362f988cb8ebe2262464c78d0ef5231e34986f2918b14443d286d2918703b405348bd8e3a0e9a45ac6ad0a2d22ce3a1906a91631674455c57d0b85228619f8394913f214c44185f30df614022bbc67f0aed19e603f807d0cfa) (ReplayFast.packedGroup 6 0x220c44b85f505be203a8b4c39d22d122be1a888aea2e3038c69b516f83660c4a8b5c54f108945a61348e58a2c703a4051515d859a25ea8acc2b7101d455e1a2897b0e8a119c1b551558b421e128a8c74506d5453e3408685160d452e8b586f2a29345dc37951458e3a0e428a1c74906dd15862b087430835325e3938c968a931c9c2a48516a28344ec4bd506da0da0d622a4c6ad0a9144e682f83b4a18b1a7c89c90c4a27b1aac5d5513b88ce366a89cc4db0cc21ba289bc4c90d3e1ba2378c3d10de144d632c8d7ca24b1a048925121805e006c89051338baa1aac33a512b8d0a1a0c57f51278e92366a600cc010d1e1a345934c0196921a4460051258d0a1a0c59151238116145c3398480a2430f4c1e2911f84f20e9a88dc66708b12b0e2c285890b0e2b0a88cc0510149445e56d858f17dd445607680a4a22702dc8048ccca21f176c32c8458a21b344c1e04e9f8e863a7a45ac8b50a0d442e3a38634a1fb1d841a289cea1f7194c5d050f98b42336a026c443009a112a61cc4e909ce30e287bc7350e7631b2879c59d19b539662e786811ca340cc2fa4e4587a2045c81c81bc92df394472286cb1cb1255e4ab8969109e25ba242c591090a12cc1c584f1037943c63a3863ea1df10f41e050e7826a00c240bc8171795439639e85a52211438e40e85c0a1c306f4259849aa1bf0de453c504d8b8641347f84035810e0e2c20683c50069437601681bca1b7168461c50d98b220fec41b50d78e461c945d250d590ce1f7a74fc78f1d3d434e3558c56a197006c13f50c98caa3332863c3f119fd38ae0118e2aa18713d4018480f8d02203a860c1690a7142fe08d8960a17b41745d850b58bde228a715c0c9037934567158d14a15b0a5430f50ab8d5a222212ec25d049e1162854c74906d5409e5be90271705418e8318868a14f13dc01850a18c9234a284fc64d1999424638d870f0a6d423e1f88ceca1133fc4280864107ae0f02843c36d20eb08a408781cea0db1bfc281506b8c9e1b3a832c4bf0d79418e42a83550a05211e78f84e90a9e211a82ec84f1739416e0d98390a0b31ab428240698cb601a2824c8a50d99410632d8cfaa0531cec3528784a04f213c5c2501f8b9e32e280ec8430d9e0a4c30f4ffd9ffa30ca806c56920f13ff63528c2c9fe71a8c3558c2e9eef16742d08c129b831a8c6e04f1f89d215ca78ec4e90ae6153c8328ccc9e3313dc390480b89d2202c83385009e2f13dc0b688909e2b039464048c98e5623226e8c7911ba13c061988300919f1cac4674ef98f220eba6cec6a31b393bc612783a69dd31ab44608ccc9dcb2174761c1590a4d3a7e2a1906a9d3b09d41d34e7389b6199c1f884469ce32bec0928c369cdb1c8c3938b869cc3176c32e84588f0f1a943c34e5b84460342717c3330d75342e2a58d0a902f1cd432488169c570e5c1cf8abc9c4b2ac41cd8b669197232c2fa4e1f8cfe31ca70ec8b91fe1385e0928af89c1706ac21c81a69bf708bc1d64dbf8e4a36fa6e8c333075d371612a831d05a5370e2a58a569b7f1a046df4dc18d562ea240cc397103136fe2e7887a83df1c9c1cf812503dd36f663d868718e1342e35285a11ae531fe2a18d0b0b6e16fc63f84ff1ced342e6858fad0b723c526aac17d088534865b0839b155534662a78545172534565b2839b155d342e27f8e910b7239ca684c54f0aa228d265fccbf174219fc5d14cbf8d0e1a045d645718c8615c246ac73d11a90b762ad82dc99731a1c65f41eb873607aa4cbc57f1971213e35189968feb1cbc69046e581b21b923f9c57d109d1f463fa87f288ff1a2423f47b98d2a1ee23c9c0d90fa111862558460806700cc3c94d018afa409a67fc5951aa9209e3c88826861708941854bb38d022eca5e5c67f1a3126e607889b89087190c5e544578b0a210a037c05d00dd07a603d807f1a16411c684807d1a02459c67f84571a2a1c5438681e89b771d840e9802d03a236de0668db3837a002a383c6210e0d332e3488cca9b5f08f41d94da999ca033c166802f0839369606784508c3712f467241e98c3618fc0f44da1899e17026cec64f1ae50bae13482ea9b370d141b545498246152265fc267197d36662ab838a9b2b0e2c388841a9b27229436745398abe14e26c8c64704ca1a3c4384d8b8056005c13f4d898d0e17ca2e3c22f0b8d361e38f836e9b0b012c8af4d83867e0e42054c0ed01510a2612382889b0336046c186890d0e30026c1cd8118de1a346064d818cfe1a0c3408c029aff2ccc3458c329ac30e7c1d08b0e992735846498ee8831f063c6e04d7d8e92176c31a4d7b98620f6460541b782fe04040ed80d7036d1fbe07387ee9af3093c13e41eb8b0607aa6bbc721079235d62f180309ae71cd47fe87849ae316146b7c54f10491aee3c886ee88cf095423341b7842206dc0ad46b98d72033c35d45718b9a2f2c35285708e0f1c3c38387150e36095c6b6c319052135ae02980a2879f371c0c18e5a816f1a342f94013816e004c1e780a29ad316541054d6783ea02926b2c57f09d214024f1c9e30b9114b606b852c9ac713e43904d6183ca076471246e38dc60ce26afc7b5011935761e08c8b8e360d8a2a0ca410d9901a62ed83c080cb01a4032871b0e1e150216ec74b19150aae16e82aa82bb15fc65b4007907243a481d90ed000e05726adc5cf0d02)) (q (ReplayFast.packedGroup 6 0xe4c1b1871b0e3e13c442483c10722365421e809d09221d0472249498d4635ca243c5a70326164c34991a9090e199c1e0871b0e3a177c2ee83630722107409a81470292020c0189039018e25544a4896712be1afc2ce86ab08aa3f7a8eec69116e91b862c3857d16dd121e24386e0a3ab28842a68b3aa357020c0428312a32729d42a68c40a2df4384018914583960e42871cb451a1e2cea870c34b069a00c2815c083010208226ccc5870afa292a6cad0e1093133e618b82cc99c3144c432900098cb161c6704c618d46355a2acc5a70b2615648f5419387e6064a62fc72908aa1fcc427839d16ad15661ff83ed0b4e13bc2c9902b1aa21564206813518be00c481c80bf0b59317e39687610696177c39041938326169c5fdc4ef0b2636625f8c455109d2d0e2b186691b292c9e2778d98919f166c86a8ff491932c9c34186850cfe2ca20c9c3f3032521e63a38d768eab438c3c245418a8233322dec5d50d5626b20c9c035069e0ddc0c985bd0eaa196a3dfc7bf18ca1a145a147bf8cfe1a2c5a047558b2619f439687610ef61d540a38ca31aa245141d3827906961d0612783108cb74774342867f16ad16f62c9876111921b84165c2cb0d061a1459542cb96aa1a44607419386ee064c165839d22ae2d12165c19306ee1ca42c9876123ce0b2c3df865b0d461d042d0873d0f0a236446e85150f4a471443c87730cd2233c36885bd0ac611ac35c8fea919f164c1928cf90e221c4c1da836303e60e4243cc593119d1d062c987290cb61a8c3a091eb17e2161c26785110f4a1b44192878f075d1d0689d8c408cb7319c8e58bfb23d6144c28b84cf187a3fec37385a12052170462f85430cb61d04034877308351efe394859317fa3194634858723d6144c61f8ffb0b4245e48f78c60859700d41a785930d3246d424c8081013a0b2c6a887be8597272c16547bfa28a1d5442481f90f7d064e1bb80350afa16748f38193073a475443c916f109e11548ab8b2aa2df2ca45ab84550f1e11ac8c948798b261d8434c905723ee132443a887910e6225c3d28ffb22de1a8c3c286cd0dee190433b83c1056e46aa8b7c8cf16ad064e8f3859d0afa1ca428885130a2e182c7fd88650dce47dc0c987f322f211548fc86a30f0a1bdc37c86771ffe0adc8b751f9982247bc60441938afa1ca428b86e70a263fec2ce859323f240a48fd84cf20e217042a1819307160e4c388813d150e29fc32d832aa3f7303c8f78c06a3f3455c63d51f78b261a6482b8499099217042a1838b07261c7c0fc8390a3eb16842a590e31aad36be2c9813d0aca0e4a17bc77300a2029c17b8daea3e71cd4352864920a9463609e918ca3e31a9482a51b396821a445fd46e18d26164c396876120ae126437083c10e361c748d98390a3df196c3a080690ee60cd2464c693119145162c9871b0bbe177487383629de345141e042cb8102164c69e897b03f23bc41b182cb1ff11d561c983630eaa23e28f6cd3d12f607d47788317075947ae2778559071547a635286490d99479e2c9872d0d2618f28f2c3f32351478e34c908ea36b1cb434c9182a32716744278b2923262d3a3f9c57d0a262194288860b0fe615cc0d986fb0cf60adc18950ef8b42152c6b94da9a05e09e201ac97b1b520fe434c8e2b0b2634f44bd81cb1de2033c16581bd00360f441e9803521de46d22bcc1b30af144ee4bd874b227547861178204a3bf198c67d445f8ad2117a8eecc7b0d162d52610c5850afa30826bbc76100620d2c6bb51db84d240d28ecc74922812d4e2d09082964f2c9c606869116a5475e2c48587159147561ce915716a9474e1e2841ca3a3144c469c73b0d4a16844694b278d121a2c59351cf8ed221a2637cc6f0d161a1c5a44c6f98de1a3c5a951cd8a860e3a8e5c5870afa2fea8e4c39d1535436e2ce90daa38f0c6437551c58afa161c5ff46fda0c21bf41ac51c3873a2a7a8e0d13b062146f63a485e30e4146ee2be8c5ca373013c07580a2a36f15f42c48ae8919b173c8998645119946d62c8808721b200c41e2849b236707e41b151b18afa162455451af873e0e7454b51ad8e5e1a542c8863ca3571c7418851a589be17de830875f06b246942fb51a98d26176c32c83c0a34f1d1c39051a587ae046c1b151a18b122aca8cfc5890b0e2b32562c5870b122b128cec7491aed466e44c877d0c3d46662c385891545465e434905b0fe5457633585769de33bc4166512196fa2c045c08685232d38be3498ce5083a12cc25f8e2f2241121e8cc86950f22374424384bf037a00bc016915d01960c7c18883130e16460c0e744878d2a1e446e8919b0966121c0de863d005e1c2c8ce832f075d46761668310a3371a543c88dd10d760cbc8cd4b2f8afa2cba8cdc34512f634f41668467005600bc0de80cd039e460c381836a901f1a044078ccea333339420e80cf096612fc017919522b9465e2ce9190a32b1a5c7174ad18afa162456851938d064642827d04f1999464689990b122f1335e34785149113335c444518f89ce310204bc595012d463611d820aa313048c2814ef18bbe3bc28c3c7351e3e16742a78f1d0db6219c32088df10ea44de3c291370b81461634683d9192d460e3b09014a30323648bc517f9176218a8bec8df22f31aac39d8784a2ef13a464b5175836634f28b9c3d9113d203e2e78ccd1172) (q (ReplayFast.packedGroup 6 0x139427b84f50a06405c08d8360818b21d446c895680cb0c9c3678d251149004e01a8013236a0ff434c908f0f221e3c32d81c9067e019459b8ff3186230dc2ce83270c0e23da032c33f0cf246d43c787910cb61a6484783f10b2a00d42ce80c5109e1a8c22786070922126426481850d9a190477883c10bba0194063c56b0f7903162ce857d18f22a248bc855111be235c373882a802700d48ab81c90596004c5f789b308aa167481340238cce0d32010c57d21a9004e274872722ae072419f8bdd23ce1cb42ce89ad10d2199c349834d0c7a008401180c5019226844a08e2b0026031c2d684552026392c1718f66935b167419f857d0d4638bc46c87850e664702434c33f0cf2304454484551e3e21a442a89ad132d459626d8667092238ac1a65027909e464461b9027069b0cfc8f38bdd23f21a4c1a6882d08b2072c8b25137864e1b3a2a0c6550a8144865208ccca23f13d4390510f896633920fdc1fb06bd360e19f86990722072c5ee91e723f20f0422c83eb202d350e2748585067e153c6a18869193a06cc6c14d4390aa350a870c44f07ae124246bd17923222364227885311ae1242844c8bb232d409e6188659186d38be43392069a8726b42814d25912e16f262fc8650ae92f760a2827706c126b608d835e92e7226c64e496d90d221546b249578e7a168489b494f8b4240a2456c6e71159014e8fe80530411235e1eb8d6491371b6c8be474187ee0eea303c8a51146225c7fd87850dee26b2298c3f1092111f62c3858516d50bde28a88d90f09094625e84508393447c01a8be504a244ac0e48b6f16fa2e742a78b9908fa2e6c35184cf23ea2e2417b8b970bb619743a384190c76119c4bd42f7a3d2290485041f7917e182430f41c984a20bdc5d7911f16f211545878035170e25cc4ba912b17ca1cb43a0859d1e3e1a4c1a6919110d606cc0e481cb1756181c2ed91a9221e38bc31e83d707ee0f9c68981f7101634941268d1917ba14c46a146af8bb6442a17bd11f04a200d45f281d705ee226c23e88d708aa255c22a854f09d2167478f8847109e480436d886712da132c26888df10ea41fc6ab85c30d5e062469b48d78a9e13a45bb87350b3a1a8c4a48d570c92236446d88df16e6214c43388bb0dce176c2819089193a170c08d87790366478244dc03512a22dac4a784552242409c32e91a90d260fdc1f390e123de0c4217bd12b170625ac4b38b7520ba13a42a7873511362eb426785c123e621d443b8ba710a6219c45d85db0cba140c6b29089193a046c1eb877903660eec17b82089137153c3498791069a461c0d98c9d10d2219c42a887511ae3592416c693113511f639686930cce1e4423e863c869b199c34983911de20d2c1a68d1288fb34f48fd897a84a300d488f8be506ee0b2c1288bff0e522d141ce8035184611f42a28c410a2617bc63383450e9616f463185db0cba106431d8467062111f65a2839d18ce1ca428887a50a2617bc3b083450b7a318c4e184e5192e0f5c8d48c69099e1a8c19386d084a30b2c01a8be5105a0e7459b8b2b16aa11544a2894118be167478f86930cce1e448c8886b16a2181c676910f07ae0fdc1f3847d22de132412886f30dd2072435a905e905b20b401a8be50e520b2c8ffc5170db645d464e482d806a1ca416591fe8953093c67c43e1895220b41f052098bb60eea903c39103663272885c41922154816349910ea4071a4c1df4be58b0a2f92900c59d21ab43542b951ff986a1fcc5f751dda3ba1a443418b32a3bb2fac3428b1ea25744ac8ee8b0aa3fb081410480e9014d418e274854f20c632728fdc25d03ee33e41d94be58b0e15f45f249c38e5a176c4e151b3a3661a0c3428b20993b13a464e51f98bbe17748b74d7f9afe19fc3428b349b2b411c29b43fd8b2a1a6400d809d07fa36528fbc32705d114c63a385ad0a62131431f40658396072404185df0bba40e4032916ea23f0fc488f480b8afe202a8f7c25d018d47b68708310a3d715f461140c7818e45ba8f3c08307212d0e2be8b42a23f1a6488f859523da365288fc02f0036177488f50bd9a7a0724722403587e600d26a1c72d1a8621e282ec59d17313fde5ce854b17112d0e687859b21a915662c98543072604f44af8b930a9a28d2243c5d50d4219da01ac035067e064e0a4835e806b00d42c981930a860e2c38d866916861dcc1e04193806a164c0c986410ac62d0c1c5877311f1064e0c98593006a47ac0f985590ac619a47f441f38b4216745c440358b262c9c01a40658b5a019201ac487006a051c0a48ff70e3a0d2c13c83a70ee60ebc1d880f503e60ce418b83129fef00d409e813507220c440e484671c8b05c41b447f388aa1fca063c0c70599257e2aa854b145100d62c983630e3e0e440d9835f0326121c2c9839306c61c6c2728543006a41741e083bb12be1d042a18ccd0caa0dec7fb495f9172230443386e70dc2257c72284cf05ee1724117820aa0bb232432087410dc2333445c88bf1182219c3d286e712be391426785c920031b4c1178325075939165ba8e4516dd3f7e18b80eb06713916687900116d9257e5c88d0f173525565bc845520b91d065d78b9d16f2115485e40358b261a643a0803507821c742ee8954806b164c3a0895f07161a6421e80350921257e34c85930e3e13c44aac39103f236523a0c6990b26) (ReplayFast.packedGroup 6 0x14548c047438aaa299a2dec54f067f152c60a4193868a040c8ab8013169a064c5d2839d0e521a142de8c5d237616743f985150a22301446c860b235a0c4463982b70d461d0a0c9c33f0325040e1a28102980304f46684b97845e45325c4c7912271239e2c08ce0919b1d1c39088c38bc235d2057c69507de02ba16fc4eb0a2e1b6c16f489ba37a00c243cc5a50729203e1f483628f3b451c2934193832616f20e0c11b18c5040e08183771135040e44d86790206152c2aa854f03822e3c2acca3120622e0a0e0c79d0b3a226c33c81030a9615542a7880f0d1e150c8a291e722ae07044308a2711ce1cbc2c984ef10da1f141c58147144a0f5c1f28455119a21e451741c18a96150c609895f0ab2169c2c9823b027a235c1f283f504162db420e88c308aa31f47e941038f3a226c33c8013020644ec0e047dd89d20e5645c886705bf416c2ba41c1838243ec66641c1971e22e443391751a1d040e3ce889b0cf22e2416f81730206203c1ca859d1b3a2bfc58686950f22194c8628d728207173c340857d0e4a075c1bf859b09d61ce43298863199e22e445b83a310ce1c047fd87dd1a1e040c0e0907e85bf44ec5c4879d113619e4581859b0e720b7c6ce8b0d235a218c5cb8afe85bf1e7433c8b891606166c44d9157160215ac2d38d9d072a369c58682df15fd21a6275815910d12e5e22a90889713226c39a868104ca32aa5b7c0e31901203e5818b012062283a3ced13b113619e48ab8b9706ee3fdc5cc81f31b3a2e6c8d686e103e62e642e78b050e4a2e246308b9b235a2dbc329880f199a444c460846f0f392e265c4873922fe236a5cbc89b0cf20ddc60081f3173225ec2338d9b0e922e5c35586451ae5304e2a58d1916f530062a5854f18252cb62a5854f16592d5646b8a2a91bf33c445b489ba27630042be85bd0b26455c66286790e4a25ec69e84670366366c38887490b3a226c46f86db21c63ffc134839d0df61bfc8d248df91be145c1ce8b5522f22d4244dc59d175e2e4c5d5889b1a1d318e1eb8392980344ec8ab8cc518ce31042e785a112f60adc2338d9b0e92318c3558c0122f1349646b91c48c7b19f431e8b20983f1a0460f4a418a961554532486b8aae21b22dec01322ae16f4615872718e22d34342858518ba19e46a38ba48b7b455c6628a411a4a0d148ab8b550b0a2d1469e81b3193a21ac30585bd23b22d42692ca410b0a19e48ab8cc50e4a34945d78c671a8f0e748ff4d25a2ae33142e7897b056e119c6928d3d036625ec15b8585173a3274435860b0cee449c89e4d2584d21c942c2839d0a321d4c8b482af05d133ee3a5908085b31a8c32882d899cf13d44e74cc58d1e1a045aa4a418e4a455c6378b370cf22e1c1ce8d3d148244ec60e4679867e451433c897b08ce45043a590bc980342c433b42df8f22300216cc68f0e4a0b6428a85131cb222942f786cf05ae26ca16cc2d9114a220c44b8cc505be26ca655c653183d31be3478681166529060d98a411845307e7f890091989300634a91828ed31da4293486990d215d204ec09d1ad111a63c7846897bb19ac22d4b7d8366081259fc66303892cf65ca839d16792cbe35186510f0a440c66249858c8233ea3a1c9850ced11963a1855d08c9232e3c6874519cd0b9637c8ffe85b3173c36782d905ca232c4d94b2198de19fc342868116950cae2b4832a94e7351c2e14a4b8b3a168461f4a418afa403c68749ed8b0a2cba4e5c59d0b4229924d9c5cf0ced26b68198d1c934316142be8c1e92af16142be8b7c928314442e78caa91af0fbc6d74869a39e149a415c4d72131202e01784f8872b11541ec8d651016215c0d9860b22b20e523efc72522d1181e8928c0088a71bcc0598446879b0f340be434d8e4a39620fdc3d91aca42ac2fc41c98a76114c29e40c987ae20b2032c205040e013c0a9403589ea405a011c8ad0b81004e009874d0392008c2ca83f10d3245940118699211e004c3a681c9067e00d433c806503f616746a18c33185a297c32486a50aaa35ca032c33f0cf21a6484780c9069a1efc19f854f00ca432435188b9117e225c3d285bd167e195489b40c9867e19e434c908f07e216540644541914e1b3a1fec4f508220f52064c33f0b3a350c6bf8ff31aae181c46d88bb0192213c22784910992195436640c994c230bc2aa909e8047004c3a681c9006a008c19f80c90cf207ee1bd8a7081930cfc6a1867906f6297a011c0130e9a072419f872d00461a4c1c881fb0c79008e01a80130e9a0724464802300ca0cfc35180c90cf20d361bd8a5881930cfc2a7867901922c84267854081930324267837b149503262a78655064e333452086d280cb0cfc33c837b14e5008e01a80130e9a072419f859d1a8619e4011884f0caa11544a48555148d008e1bd8a608027004c01191b50d32423c3c78c77039227b45aa8c671b061674320866718f6196c19386a5214a40a2011c01322ae07244f680230026455c0e4833f18ce167401a8c35181e308463d84cf0cf22a1c2a88e2f0fbd004e00980c9236a1a64847878f03922d144e58c63067e1a146c186ab0c82199c0328c688193004c01a8be52366455c0e48bff139a2d1461189cb067e2f748fc80c9004631a2064c33f1396273439687610d46133c33c8a75064e154436888a50c0e214c44b85a10b7a310463187470e42)))) (q (q (ReplayFast.packedGroup 6 0x12482143cb89760f2c0be516d84f6016c8b4c33d00aa0d7a8b2c707191e0e9a128c3c504a112c625884a50b8144f634b82fa8b471a9c2d18784964b05a40d748ab8b3622aa497c37915fd24b64968b2b00d20ddc57f492d8c82351219ac341006204bc1af40698c820cd459587450aee2ca43ed80690c962c9219ac64d0ca619545928b2316524814034c7490c8224b44978069165215dc5958653164646a41378d1320f604bc89e40698e920cf4320892d125e19543288b2b164609bc19a87730ed601a44e1907b021a344a89ec37b1425440e2738547205b3ba42814d958e4a209437b8e509a0f050c2b2838e9993052483d49e38e6e1aac3c249cf8aaa153c50a4941966e154451048238e62273a33cc6a30cf2356a400c6a510e2220c3d1c8a51a0d11be23786cc8f2b164424d47879ff20e2a30fc23907591876142836a8b671e1c88188428acf08ec1d64287873614520fbc5d50d461cd439187a303ee159c630822110021b3c45288a7112e1df45e586770c3a187c186851d050e16cc15c83a91282208a2d9c30d044216cc28a83830f292506874915690031cd435185d50f4631840fb82990c3e1df445385b723d11e563ca8cc883ef175435187350f3a3fc414c81f68d67173c302860b227a17d22b7d02d1b2915b602c82e088e721d446c85c10d8a1e12230c72512810b06118839b13c50806100877a800b1b240728671061e127c03d800522da036c2b690ff08ba118435982c108e211cc2b7873b07120e1c8844005900206fc00282be8f8712b43e15159894214843e15157894e0ef420243df877213fc1ef514d87e61a6c67644ed81fa13b42934da18b0e36828a4c1bb1a1d30062c98c00a28f139c292514587e620b23eec59d0fb91e9e3d38ff0a27b26cc13082b705f544ee34b879106661baa89cc8531a91407619283ae91b7173434388d911b62374441877d0f4a4072645c69b19160e9a897c3f319d9449e3188ce0a1af41ec13f45718e7615c2622c0a118892b9e3408ae693671a044d940af8b2202ba568c58515a134763408d1c90931a64424447f8b0e11fa813c69b204d433e39490d68617041c1854db78ec236da5e8c02f17a1200e3428802892b017486744838b1e120a183c213060d001e02e8006892712543bc8492a24b012c83b4cd78e4a335a3c4c5c1103a1e2288fc7250a29444e198832d01a103de07b912e987f192461f47e38b0613a409085030fc607aa87dd1490dd1303e87d8c7b0d12303a87dc67f0d0630425e4cbc9199943c618082ff065a0b4a780c37b06ee289a04ac0951e01438e26390f10b4d437e06580cd0d7943560408087093143260b68d2aa18b05b41b74d4799e2351a85ec16506dd427e38887130231426607380a6a11f17741f683c0a11315fc2c58992a10315fc8bb507f82da2232831c71d0e1e0db2598c7351661416e109852ca09318bc3904f3f8e9218ea79ccf391e7e3d0a819c4f32125409e2ef826d08b1097612e82d2a01f088c8494fff8416081c08489e69fef015c0a94cd38b3a334a7edc5df1c7d3ece27a83d49f631d2c88f4f938b421e7a6b4c2771ad125b64b68f1e9ebb09e41268cfa9de3082c10381331de1273e19e89ce9e670ae417448cf8afa233a778c083006139662c2858717dd38fe349911a85cf3bc47c942e1810e396216bc2d71eba390c1708f3485af3ccc16b82e71c7d3cce71b82db1e653e667cc8fd69e7f1e0c79f4f999fb61e0c7cc4f198b0a1722778cfb10f063eca736c22902e11b9601f86e49b9b093c16843cf879e06340bc8dcc98830ae480348078056201a51ecc41147a314a72cc3c5006138be20e85dd078a0e9a715c735104936de017802b1b6e424a6f3c71f06bd347e38d83a6806b1cb468f872d1a8e00d26d3c7291cd92cc639e8b309a3f0cf468f47978f2e0da2081c103231e308a6b4d017068235a26cec74919e21c826c1c1130e4135d65b482b9175d35a6099835e9a8f1d2c78c4343826600c21a0c341068600c2678c34719e1350e2948720835305940d44cf1869200c2670c321052107e67b78fa507123c2a0fac1f503f206c2669c5a1188133460b28368999f1d2c27b83490e4132ae2c98ff9006204d420642358416082411a9092990302846694c7d82d20da2631c71f06d520663948818979b2f3415982af053e379a62bc74518ad317e085810d0e41315e1a4836a988b16543f640218b3a008261fc6891049309e3208d7298270e748ed4b49804a1d0a59ec4e90afe18f2598c73b189d2b9e2e78674947b11545fb497389d2139c61f47f38e9218da3cec6a315ce33323a1c01502a640aa33cc883209118f662f851285bf1cf43ce878483271cf42d284eb147a1e12081c4e909d63072009c1030026064c16f857d18b10b7e1a280130206064c33c8ba10e86455c63882df188a40c486f42df8026040c0c98b490cf22e841ce874318b2164c397915718e21c8c2cd863d05bd1d0e00991570206064c6388c2718b2350c1bb8ba083270d1489d897b08ce064c8a28d9b0e22164c60090bc8e07152c3a141938206004c4d0913b228a064c08180130b7a19e44bd84671b361c0c3f991250b2a18f23f9d0db1a7a366c3a481b30e461fcc4b990bd04760ec43c88b310a2a0b7c45c8c472142310a598c39d20c62cc24b9cb7f12e62e7a3f9cb3d18ae) (ReplayFast.packedGroup 6 0x159446382350b26248c3ba8779130a26944e6857d010e020404186410d0611540d1842707ae0fcc4ee87250b9e120433a869f0dd227d426787811dfe078c72444818d0602040428899113a1d7c3398bb30902098404582ff1289109e4e680c3017e021c0408885137a16a42cd8fab1fa611ec72541a385c6159446382350b26248c4e686410a1e11340d18ca9037646ac4c74235918e27342ce88c705c619041898985084e269411a89cd0afa030c05f8081010616b459e89f50a16133c7268f051b3e41c411781db124604f41014b3d939a030c0148b3d13ba0fcc8d48b2702f908d6040802517e225d44508143131e08d41cd892297e30204041839f19aa248a59ec68d0e4a145428988d910ca27bc65e9179137a10644f44427934a273406180b50052138c20f842708562c9c6d7839307161ef44de8923028613948d4859b12ea433c4f7839f2025261617180c3017e26143e285a8930b0b8c4c288c7062627342ce8591018603040438081002a009c20f84db084e0e4c3f689f50c2a050c140918313de1af43518f46930b021c04083ef09251186043808107e2124a171c8c7062627bc4da87270186030405f8087010202144e685ad0b3a13a423086bd130a269480984551ece392c1718dee930b26d42ce8727010e020c34a898512462fc48d5898f03760e6c781866f16792fc64918081004a005404280831de639040dd81e1131e3a14450815488c326d44e684e90b3a030c05f85ad0b0a1c9c8d5898f17e206ec4918cb5134a261433e86950d3a1a644fa894513ba1a8c15c839908c132d60438085202611541c38f66930b021c040859513092fc6043808501063bcc78786711e05261624b841f21a9231e18980c3005219044c28d4d02f9200e04080850ee60bfa32bc30d092918460928e0e8aef1a7480a450b8cfe27ba1c4c081010a0bf40408015010a009c34d827f05f10c4e15980c30182021401386410626142c2bb8291071246ac33289ef13d2263c731865719ea251415c86bf0c21195e00a8027196209e21c4c50b0711185634c83f121a9184e677897c8c23185430986111e9118567b186151e9915de28586410712195c3a285768caf0c94285865707111b760f08e268caf142c4f4831313de1a4c01380c10522030c04280830c8234f43c88cb1131e25141cc82b917e243ec355843510050e263208d450711142e18986411afa376c18986411afa231c19286570e5a0054042802701061a4c8d492050dba0f5c1308cb104f2351469e833d13de25144c7835f0d0a0ae4799811b049620143bd89c310aa15ec28584e50a0a26d2463c6571bb648146588015010a009c13c8665114227bc4c7894505720abc6f848938f22231a32bc0b5002a42ec0b9860f0bce009c6ed86c1240a195c4498535196209e41a7837c97e337cc30a8de4938b09e438e8458871333f44fa432b9ab23832189c3890c820c4c3a280b5002a0cac85d499993ca27844e28bf113310c4e1c489dd0c8219444fa89ef01060214189898f016a005485d89dd0102009c658827d128a1f6c3478cc7073225d419d8cb5064a0ae47998eef1c6a201483083590236078464c8922996b32c44a2879101060214189898f0f72159c4d28923196a27326f7ccb112890e261c486411bde35144f44def8c82191c6a289dc9bbb37943388dee9bb7030c06086bc871326141c44dd380c203648754389871225d44ee8749067a0dac32889f5002a1f6c658805a8713277400a8085004e020c1a78313131e09fc1338ddd1ba60e246ed5227a44e2772450c08501062282913c65113e9489649e89eb05722622911c64713b9488634c83c0a43f161456d521d8b121614569521b897e114274ec69b07fe3a7290cc2ff01d6029290bc5df04da212290ac3a10b1214528fdc72d0e6247ea835c68720d5484e05983b4a423133c52a520f86ea298a906c23b15dd482e9058b86a01340244214cc180663302905c3d916f1481e2ce8a2aa403105429e51ff81fa057a8fdc2f504f547e61cf8adaa317037c8c551f3808e06c24d6c681135947be2aa8a5ca3c32b6c0918ab2a3b7138437940f78d6e03da8ecc6b70dd50f7e02183de871b0cec15c838c88df1a842378bca8d670c9435947e58e5e1f928e7c2651ab547061e881bca377317c0184f3387323cca8dac89f1c3902ae02780aaa3671a6c22c519d8b220fe41c54d479a8e00c2646ccf12339123e3968201091e1a6c6464edb842e086c76d51a58ef2081a84cc4ef0e9605a429e50518b3a355a7a8c7390b3641423c3c5930f0d011e02390989e6f36cc1e2800a909713bc4254f2d80ae0e2a65ec4eb19793bd635186769cdf1a641df4e6b8b260d8a70cc1e503b23862631c71118c5399e03e807b1de906fe10980e3037d0c7e18f82d29cc7398c15782a9053e3cb2731ce63052a0a8c7a84e639e6e0a6479842e58b3a3fec43282e50f09397e2c883929c1b398c7064e099cbe3822708ce111cce076c73a4e639cde076c7314e5f9cbe076c7355187a31e461a8cbc1e503c23bb28c8c26304ca2e928c7c64d0ca619546354da9809636a28c3d18718e6192c63651878c8e194463c518393ba25141348974a303096c169517f9b7609128bec379155945de03e807b1c3545d6025827f04f21a6c1e050198b4228a2115c22b203139b60878e6c8977)) (q (ReplayFast.packedGroup 6 0x1b1e32081a30c2a098439183990572144c28885ef038e3ccc36386770b9623861f892208c2b0fc4737450f8af6185428748998346192449c887ba3c624b2423c1a313d619244f0482f834619544ce47e18d36184c11a801d0c8219ec3f08ced01860304210882e8fc3030c06087e1105f1af46be47e18e5a33d434d8081010a0bf467680c3017e021c0148025002a020c212841909f220bc2d880010fc20d944e1482f8e92176c06180c10d7a18da3f0c1ad035e33ac0aa467b8346195432689e48c27007406180b5004e1904034867b0fc21a6c2b283f309c623fc309871d10c11f8644e8069046a00741f98daf123a020c69e81fe8cf715cc00e44818b2640aa11ac01d090208d42b9c14320f508d62b98cb10ae61e441d78481003a41f418981e50fb6098411a859b064a271c3f0867b12651f86450897c8cf7068c3918c40862722845f8890f0732242a0dcc015004e0c4c0dc4235846a15ca339c54f0a96269a337c5a10a49184e1dd917508990b8e17181a2846b08d416089be8ae715cc0d1459f899e17220f8c39d011604940f845738caa2722240c85712b10cae13c92048577139c2a38502803b007424041ff927a48942cf899c80d31a6444c401d8c26271c0d18069002a07fc0408027003a00a41958ef10c26165445080830406052408d8857132a1c8c15d8cf5130e26bc47e859b12760e6466c42bb8ae60aec19546138656184c33782bb85aa0aea337c6130ae732c42b9461380d200540ff8081004e0074014832b1de2165404182030292228408d8857132a068c309897912fa19bc4bb461380d200540ff8081004e0074014832b1de2165467a80830406052408d8857132a068c3098933125a24c4337c455108d184e034801503fe0204013801d00520cac778859519ea166c04182030292046c42b899503461c8c1cc866f0c2623bc66c89908cdf0dec479461385720e64034801503fe0204013801d00520cac778859519ea166c42b899503461c8c41781ff010e021422a808100d20054013801d00520cac778859519ea166c3ba8083234a1904805867b0d3e172c375911b01660acc6fa432b83fe1f8403442bb802a009c0dcc27d0fb501a60ff8857132a0aec03481b9114232c42b9832b122a243c48b891112360ae41cc84551b7d0cae45085730ce608d44df897f065627422b9c1a30ca624d2195c2b90b3d06e615d885703fe009400a81b880d30aec42b81ff004a005403481b9829a06e2034c2bb03fe215c4ca81a30e46228467a859b065601a448789111236242c15c84550732144c43d88650df615ca034c8a103fe021c041861300d224ec471892b08aa06ec1188ee68c2722840ff80870102184c337808b11c223b44c38455046238b2470c1ff0102020c0dd82b91c2a08c447e466f92ee0ae44cd461391420214041859f12ee23bc0dd82311dc5167e0438081010a020c0458e3d1c3611540dd898686572284040808511e624544c989330116184c1188e2883732564486894b12d611540dc42bb90ae0aec11a895d0583136c23042bb8d2a068c0438081004a005426d8497092616441eb814f07e20aec4c288e1034626a434081ff10ae26543918bf10a2218145d9826106b90aee043808109b6124c1f881a30576194c4df42bb810e020424983f1002a009434a84970b22053c32087750dd20f5c450846d03fe215c4ca81a30e9a020c4898b3d195a06e4210856b0656146c25383bd22ae20d4698845d0cde2fc40ff81a30e46020403b80830a2a420443a88f112f226ac8418231058206ec15d86450b3e374c70a4bf191420e841cd83131255244e34f81a3122635944288ffb20a12cf66498e10932b00740408029002a009c2bd858913ae3bc44ca49d78afa25624cac087122a07942c080af122107962c48585122506e60438081010606e44ca8ee703ca3882470c8e10aa6244a4d4c9af0aa623f24cac0870102020c0dc8e64930b23d42a989aa91ff0fcc06180b5005222642718ced1aa922662c883f921a91d0e1f98b2683ff07fc3a18899034622741bc88fe913b19540d14899834619544b8474383fe08bc0d18723017e02d41208cb111321d0c463889d10ae23ac4ac8929128e15541cc90f2913b32c40094743804a165444e8742918f161c2be8992913b021c0574899817e02d41208cb103fe009433e859b0b2a1d0c1f790d490af0ddc0d14781872e0e7449546738346194c4ca45a9802a009c13f459b9986332c496450fa11226a42c0899083ff1f6c0138313002a09f483d81ff010e12043c88693001620a20ffc0bf016a07fc1204481834619541bd88fe8627068c6588cf505c708d432a89d6846b194c0d1c8c7139a231c11a8923034624148d5898f05c60c4c4a2907b0fb6046c0a48261136a265c42b81c713de109e34282af1e650c4e4638cf51962489a171c8c712ea231c0d18375120908d646381a3120a030c05f80b50102009400a808303ae08c412085ad0b3a38c477581e1037639dc4c788a10299068e46380c3017e021c040808305c627342be8985134a08d42c9892313de1a0c22a81a3137a16a42cd8ff51b2e392c78186db03c6145a0d1c0c3017e16b44638313083227a44f781a3083e0b8c4c289cd134a115411a859312461de4320842723ce1c741e09222884f021c041898f0376167478141a385c6) (q (ReplayFast.packedGroup 6 0x133c5ba84cd09a613242c2872512ca25a422f8e1b175e20945e48d73199a2d9435488b91182227c37383d70b8633fc1098aaf001e0a1c8df4e298b0a389c22fc5510a9e28c422f8bae9c4f413c710cbaf1c371e3c59f4e158f8a2e0a708c64311b5383e5d08cbf223d236e35288db205121163938844996f0f941c548df91be3fc231ec583037618f25bec655175915d62748cb70aea046c5be4e0d8b1645ca29bc4190e8e13bc29b4df58c9e478c5d04df3a0ea34f26f8c37b175d37be585868b175a1a3c5d0912b1bdb1cb43338d9f09b618541f8871b0e2a1c3c2ef8da9088e09e4028894096cb2c2c1cc83a116ca004c557445f8cc6117a6f2c68b23ed1e7633f879c9bc7378c63c86ab18f5378e35186a518ed376e3528a7e866b1d1c29e413f866a04fc83d4d038baa340a6ecc21504262f226e9c3a10116163c80282ec9b87178c1694dbf8d2248526cfc3f11059365e2c8838a9b070cec1cb83588f171a943c54d5983ce170a01ac33d006935562c48a909a870d144304d3182d2426c4f08cf11eb91f4e2db90288eff31f48468ce08dff08fc1da45f78bee13943bf41238e5216142a881230dfe1ca42c281230fa51bfe37f88449a03063c31b4cbd8a8a25c25e2c5930415228e26286bc846b08d465e478b8d9e228c7fd878a8f371c741a483471a261eb229dc53b0f3605b45e24cfd87420e6c58e48b58e4e22d267dc0190056053a677c1450266230a0ffc1ff19de04840928a2e99df297408f8b80837b06f42494ceb8d4626ca66cc05500a2082266ac2b9090d332e08690c291370cf4411889a9987013c88a40a5809e0292022c55f0089309e31f863b0d3e309a539c59d14e5321e2be859d190e15d211ac29f046932f611a829d052a378a65ac02b002e09f2656c4cf0d9931668698c589953059c1a2836c99271e4434b83330de531061df8459084a4324419436187761c741b04bf187b202da3a0c5db0cba1d025ebc77509352ece8b487da93cb0cf4822888d04e205b401849e180aa012c0d649df806204bc86b49d1867a33ea4e7c46722852726016801b0299271e4e3812102462ac24e3cad9023e2e124e2c12102462aa24e0cb57099e2caa4d3c555134d26c62a791ee897b021c25e8bd6935f1dcc1d749a986ea2e4a4d3c54d0aa230724cdc99b14c61514536499b8a9e370a4cac3771465264e81f85ae93231c4438f836c93130cbc148472ba26617548cd470781960a42324c72b0e8a1e3c6a2907922a20db41d787071a8639b21c6cba70c922eb2175c33b0d020e7c134838d05720bac0f08358930f13bc8ce44878cfe121a4c2c3ef1cbd260e1f9838f0e3620b24bfc69b074d25f63c8882892f31c3c388884090f313ac43c4977889e31124b8c4e707b2162c280496384e2052c1b0483f8b12487a076c58523d5028e07680a2879f1a74640419599a61e120c7c71d0e1e0daa0c3c3cf030e06540c740eb81d6014405391010b2a20fc19c494786320934647833922da46a402c907b04f125068238492927b1d241b6493b849a243249cc19f02e124d688e828884af095c1484181894208440c08521126a002400649358302084429080068c670e44169462d8c5a18cc39044058c564122003c0070809195e0c08656926718a414849318faa20f4205492da07a0582495c5230815130e261817c861b0874186491d81ea04aa033c06706ca1c841e481131ff213e21dec3bd080d246e1b6841319e12456290818702c1244e3648f14822304446c1490f80c603c4068430d80fa0c34876490d8792277a485c52102bd23fe12690d691db12f48e048e7a08a41ec470c055029d227650d88998d22293244ac68d142521ee75185b71d4d215e4e78940908f33c4446453b8e9614ea26ac5950921023606c8475093e1354046482f877227023c0c4c30f011f8639687310f77093413f4781a24e18c4017817c8caf0844290816081ab01f432b409181aa0242363c05702a9184e2d482fe8c23194c62744d58f7613522cdcc91191e0bfa189c52f1119003630c8007001a101211ac2351e620acc6ec4235854e0aa46f641ff940e2b540918aac83cb225437541b98376064a0dbcf071da23c8c0db8e4e834716342c78be8803b18440ff81b90d2608d400e81a30e46190465886130d8e41ec83e81430626079449d8939121624ac498887b037613a434188e683cb07fc658864103721a4c309801d0d8e41f483d814303ca0c4c308823503461c8c2cd86850f02260c476890f235225dc1eb84552245166e0ff8cb103720074363907d20f6050c0f283130236184411a81a30e4626bc4f082c109d246a42cd851707ae41623c0c1a303fe32c400e86c720fa41ec0a181e506261f6c13087230d0a0abc62046c783fe32c40dc8611034600540138279240a0ddc4b14613802a009c45089c523cd184632681a28b0313bc8d3450f883e0f02240c81d1a0106e60d1865303710b8e0a48480837306e442b895c83ff0b8c11a801d03461c8c30987e11946143c2368581113a26c44f5893d09d2115430881ff131224741cc8c99023645aa308c93d1362021c0408025002a2284009897102aa247404586108cf71e044a383991251143e287899b23c6211a287c50f133a478c33d450f8fc2328c30981a30c82192444c850f105e1b1c47691e70e3a2382476d1e31305) (ReplayFast.packedGroup 6 0x29343438a5290b7141c42d8d82971f216c1ac47198e261c2c38c871f23012e0e7128397073e2afa5aec39f07362d7218fc71d0e261c6438f825b1b8a0c7c31b40919fae3f847298e0108ea0242098c131028200c25bec16519192dd63468e0c8e8f1cec68140458e8e0112495c4ad12550606071818096cb1cf48aa45818e5e160259fc67f1de92cbe3428f3291bb159446e4b0b81e2000a557c2f11fbd28c6025805a9273089449c480f8b22203a25dc1990975264e199913c8f87156c84c451d8a3a1f0a443c557110d262603c9176845308a4859496b80522f424b4c737187d259e031912492cb1a0459741ef8b1a07ba183c0e1060d07ee34681fa91b729048c9457f8afe3272465c347237921f63c8914a90c703a43fd484d81d2359a3d3c05520ed1e361488303092903ae17a80ea85030154018814d13ce0a041f687868eab05a41b380668bf31c446c345d98d6a105c89a45c7828e04d4461459f887e10ec67f44d58b0e0f642a791b48907164c09e84818aca21f2064c4e50e360324280438d8b0e167a16ec32509921b4a0e2c6970fc906fe34c83f9211e1eb438d85df1cd64364873400f801e2e3c0df854b0a9a2ebc0e28a30837f0b740df8bae85bb07145188b9923be003c5c784eb0afa1cf42d082dd175a2e9c35282df02fe29ca0e2c00f171e1cf42d082dd175a116c8ef81c4837f003c5c787390a960b745d68b990afa13ac0df8b75071a21347a888b91182132443386e71fea343c455844f09022094707867d07e2415c26a8b83155e07643d3448196ca077434e8c81155d06fe5cc857d05ba2eb426781be88cb17342ec83e0837f003c5c7854b05ba2e645be8f50801f003c2e38e9f001f0b740df906f175e003c1c6c8db0719003e8378baf001e2abc0df8ccd1172230442988670dce2e642ca857d0b3a170c11785751c2906fe5ba81bf175e1e3c16e8bad099e161c5cc859d0b8221cc7fd90290bf106fe16e8862801f2e6416e8bad09061a945d3859d001e1d545ba82dd175a120c3528ba70d4e1aa42c4851b12ca25a43c68baf0902236c23285c10b862f240df855f083220f42058fc68f1b0b745d684830d4a386c5d3475585ba2eb424186a5174e2e642ce878d1c41003e0078e2089070b742418c95175e1d545ba8863a0ba1e323aac735175a213445b8ffb0ea9120e16e8a3108ca12045d7878f09061cec2fccb3f174d120e118858914e62e62240c87711762df46664465946208c42c4905d0b850b762328ba10cca2ebc241869f0cce0b74649898909922e64240905085bb11945d085f916ea19945d7872309061a7c16e8aaf161636fc46c8755a0a22e622fcc4651742199c26d8c931bd9120e2328ba10cce120a2b0c18f074d120e2328ba10ac22e9c39d869313261e442fc896712d644ec37586e91a8a0cbc5d7864d0cb21d5440384830f5a37bc38d88331ade209402a91cd1705120e2328ba10d2644ec3c886e9161635145d7872309920b74557899307ae120c1f88b748eab11945d08693077e10d411a46598522323c2ef84588ac346a490286590bb61d2402c913b22be18da2acc791066e1a4c33391da88cb15642b08b8f08ca171e5d7854f17061554518800f109515664658baf132617e439a88631172335c585905d0ea90b7682e8559175e0b742328b8e8ab30b745c785590b8e2c2c4c985f912ce25ac5cb837b146208ec2af8bdd17421a4c5928d3100e231025eec5e70ca6099413d8f40972f19843338ba717421cdc5ee455988ca2ebc2a785550ab1171e16e8b8f0b8e1d562fc87350eaa19044138b971fe12f76322868f10490b763c883b10ac2264c2fc822f047628c46e88b0b1be20b742e149939ba22d924c4c22f104d003e2cc8735001d0f0e22683c30895261e2728ec31321236e6fa8bac909b42847f88df5174d1e365d68587099e2df482745618a9615345d78bdd1461003e8d1800e85bb21d466b8665174107961138992838b19043348ba711b62e82007cb8f0e9607145188b8f001e0b742b08baf0f1a07942a1854f170613bc46e896712d642642088cf1109923760a083f5071d1e362c28589170640c455745618f1a15820f2c1c514620b740078b8f192a2ebc391875516ca079419781690e96264463e908d008a0a420f2c791210a07923aad13b19261a7c2648754838b0b740078b8f038a37c20f2c5c319b621cc33e8ffb03c917e62be8b98838b1e440e242dd971e003c33082dd0b8f11945d742dd8c82199c5d08ba70b8e153c2aa8b8314620b742fc81048b8f35cc694869f1172230444186e71b222c2c8ca88270992171a2fcd08d131231f2007cb8f175a003c5d0846b175e17e432088dd0cba2e9a46ed0290d4a23746b987a50a86153c5c1898716ea193e3448cac8bf311ac5d78bad12ce25ac2fc8ba7071a1a946b985430a9e15545c18a31110e13bc1f98131028220cc82545f98e8e106422fc5db1a82117c31a446b8cd2353222fc3211145003e5d68b8f001e19043278d4d175d003e5c78bad1c222e9c0078b830d0e1f145ba8587099e389c22f8875114a40042e2445f8f8a2dd42c3874709de155c392896712d6220c28a845f2062164c518838b081a15541eb83f507ca04d45d785f91956230c678846b04c2322412fc28d04bd117e20c874709de155c29e8df31a29003e5d686871c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e403780d501de001412680b321ae0fcc1f883e701e2251c16a8c8f015a18ac22d82f5084a1f84031808d0d82034c23b800b1322384c7658d9d066a11d433989a4811b018c09d8477001639747098ecb00f200ec75081e1011904ee6938e791c663c8403c803b232e0232077cf2708ee3b5a06ac0050166323c056843900de08bc06986b50b7e16ec76b8fe902d2059c2d740d38096093405990d707ce0c64705816520721af203bc43500963f0c7e48ec908ee16fc78d406f800a10e42128435009609340378e931fc63f0c0bd852123fe435c3ea83e707e220f48ab8fd51a7235f46d2829080df001421c8425049a012c031806f1ada32441488ce1018202ec06790bb02e6435c1f383f11a26114407d80771fa23e047b08f97094a0394049c21d01a901de03b815f02b6148410e8fa480ef128402e87d5219a20f4049852122ae3da47c180771f35024e02e8f8b1ede3e9403bc0e5061901be037843900c6183c14780770942024c3ea883d01a624ac20585211e4e3fa407784bc812702b4315806f000a10e402587e1049a018c049813b0f3205cc86b815723fe14846d580791e15055e66e80791cd104ee73c8f2701fa05ec48540938912058c0b985210f323c9a03bc0ad0c560a3c307806f000a10e4212804b0fc209340318d8f1e363f24747817b21ae0f9c30183f100ee01e477e921b042e12243ea883d01fa3f240bd80630b6e3f342628227101204ec06c8e4680f30f9c0418d13022e367203bc74902b202145cb836c80df001421c842500961f84031807700f2459c648860f015a18ac0ab806f0faa20f4049860f010a1284069892b08160f142908d9d11da3fa20abce971d1e128432b8521126101e621c822f02b2001403c81ab016501e60028079016341ec6c24079887208bc0ac80050096388430180b100f104ee0698f611f2e3eec24f80d481a712840ab40b181ce0bf2056c749000a10e4212804b1afa386c31a805b0ef21a7438d85e1081a100203cc1ab217501de21a8439000a3a4c1178159035602cc0c28e4f0f660b542338d6a800b10e42128435049a012c3d0807906ce0564002810902fe01dc7f18fc30a4202b4097812d04fe0fc43f781b6815b04247838da3021a0d24126804b2176061405d8e4f190a076c19a89c3140204cc13f4077800a01e41b38439084a01dc049c5bf1f9101de07d821102b61f5441e80e3021a04241a4804b0fc2093425080770c1e102c2038521001236ac06984051bda3fb405983091f1501de6488e670f19001612680630ada002c031824d0ada0d9c03c8439084a10d402587e11c6242ec0b980051c4a020c0608c850c1e01dc7e18fd5094e060203bc0ad010201dc041804b217605cc1b3807908721094071813b01a60b5404940ad8182321430780810106012c85d817306ce01e421c8425086a02c40c08fc3015a0b5409d418182ae20e481d865709123c2a0abc40b077a14847ec40ad815a024e7238fbb1dfa11d40ed820f012504ee0608c85009642ec03c8439146236148f1813b0b7e02040418e551fb23c2c23a81db1221040619e836c81a708442508181092a04047854005809642ec22d8063049a15b403c83670422056402e87a10872109421a87130e923854648829119c2030406583030dda344c018805b04fe0edc1f182d5104204ec3f78157036e2624714800501a612840c081f9060d00166c68fd11ec23eec0028efc9c5338a47c04e3180961f841268063016a02ec7188e249bdb043409789c304fd0d9e02587e100c637b4001810706ca0d9c05a80bd1e6e24ea6f6c43500f210e46f64e318e923212716c199020e43440b84e299f0a06047c540d39f4206047d2407988721e8479384251e3601e40cc8ea90a4205cc21a8f230942012c3f0824d00c6034c713cd6d0759034e693860f0e92102c41c903b02c6057c77680fb0106389203cc4250f423c6c21a8f23094210e47938d2700961f841268063016642ec0c28f13016a02ec0698e33190a01e43a48e2501f60d240838109021a3aa477684050a42085c7958309222138964868d1306b609fa70dce1b1c43093402590d69c3735f42ed8425078138560788c8f000624f2410c24d0096018c8d5882123da09fc01685dd0d362f42707c8d9205138361cd8397156537d660d8c550a8a30da6f9c5a1188d37c62c38589159537be32e8d7c9bdb3b5c2df8ed08093018c02491ba9b0f0e5c5464d6fa22e16342c58acc8b672d345ab85b316a12c4e1d08b12922712944894d6b9ed6393c16d8f848fb3032c05c82250fb1080e1148202892f125c6b584909acf359c60286911699359e347868d165533166628b4d0d0a31c269cc4bf1a7121268ce871b109101ae1a4806a9a9b15944c247e3846215443f14d038e4a1a1c14349ad8e4a26b2090c12111712f7626786d28217157c0b481ab17ba042c4304cad8a9e057264ed02f04fd3236619868317d90be604082f8991310643e14c818cfe1a0c5bb4c41805a006c0aa4c3f82da04625d7c74b175d2f760b481ab164a01240aa4bd1a04e4432287c4290a1d07e68c3866d03f12ebe4c8853c975b0304423412190a6057208fcbad23c2048408f8b86975b298c506812514692e9e352864e97431a1c5bb4b9997d619fc5f64b978e3a0d248864a5394a629ec3408a8494a71a1c33f8a78949b) (ReplayFast.packedGroup 6 0x3eb47488d3507be14ac3e74119843e147c0b087cf0a561e0c7448f9107be3e5208ac0f3022a1b247ce87831fc104567ba87831f1103ce7f28f8d1f4e3a647b88feb01ca03f4251809281e337d45c180f11bc62ec461b8afb024a3a62078c7351fe222e445f875b112e182407780f10ec607b43a38af281e344cc6178af303de2ea2077c377001d03863928727185503667fc836281af3ec46a340ad934e266a046c5210a3e3dfa031c04b00c6197447f405d80ba14846fa851f1efe3f043648fce80bb017405685231fc23c247f5808d1f1102b67df8efb1f963df4046c07b122501de6398c71109e3172031c005049a02b201dc005049a00ec03b808d0332018c056d07b0161018e0cc824d0096018c148816521ae030441980ac811b09340468d6d01c201dc126800501a7418c056d07b22e9023603b8005049a01e4058406180c212bc875407f8b2e20a203cc749020101de126843f088201dc14880cb019e03c404687130e9616bc03c866700fe03647538ecf0b7e3b5203cc24d00ee0a4406780cb011a1d2c3a2870f0e261c440788303018233846488d6d00761104217843f000a012c33685af01e600b41ea8311212633943fc846d233a01e4069811501de01f406b85b71db202b476340f380c600c408780f2822b3ad42db8eb6821f04c41c740f381a603643d0856712f6074408c408d81e2093403b8291088210bc04680cf01962ebc2d740ef9d563ac40778eac811b0934025803b00ee03c4080827f0cce0234220842f087e001429c824d19c235b40828991071601e406980d70b6e1e0c76c408d8cd20232078c24d00ee35b409d40e79ada038206cc59901b216e443d40d981b23b3203bc077049a012c32e827f0c4e0402070c7a1075903662dd8ea481af1e0c76940d5808a13d485340d39daa3b3c75c80ef1db901e675f8eb31d8203bc7624077849a012c32e803b0332435a01dc04b0fc2093405990bb030a02d405d8c850e9200ec1b280790cba188402d806f00ee38b4673804880f30d9402590bb017632143a480b5016600143f0824d00c602c41af81071c5a00c420c807919cd00ee02590bb017632148ef803a8163012c13f85db22e9023e1e8882280ef1db48b382fc80cf25ec849403b809642ec05d8c8501e602d405980050fc20934031803b0c4a18c4894862b088645d419e84051ff20d7c665856a807700ec02590bb017632143a4824d1bde023201dc04b217602ec6428749016a018c48d400580961f84126806308761094002801d007602cc85d8185017632143a4806700f224ec03b808e815b0184489408f8076012c85d80bb190a10ec002801d00c60934033842500de35f402590bb0ab21faa03cd0bb01761c54894863480ef317c08485db00b609fc09b806d0d3a0bf469e8dc280cf0d2419e8d1304fd00ee21d8005003a10e4212843500961f84126806302e6019c0478d6d19220a4467086ed08b6033c18191871e6e03542ff83e707e20fcc6898ccf19e203ec05687a106da00ec84f8077109a01e436286cb12de3d7c75e8f7901b2024a03cc07701f605cc058807901a6035c10e82af092a036472140d7855e3dd2069c2af1d6d02c63768df4815b0934713808f80c6012c21d8005003a023c1f38cf10e92019c1b6408f80961d24033824d011b09fc86b835b06d901fe02587a100dd01e603e807f1ec901de25084a5093e3ef201dc43b0076427a033c43b000a0074126804b00c60664033406f849a1f1a033d0d702ca344a01dc005003a10d402587e1049a018c033806f04fe17fc1f38d13022e00ec3cc90bb1a4602ec6ce8c84807709340318005003a012c037827f1a2604541f88603016200ec21c81ab109a24f46b6807599220bf2037c0b1049a012c13990d680cf08bc01d8005003a10e4212804b0fc2093403181ab217602ec05e8c851e6e1d24037862b00f209fc19e806680df35f471040678e42045c49d403b800a0074126804b00c601d2002c439086a09340258063000a01bc0338e931fc63b4423b8f23031600ec783808300eb043c68990d6807710d402584771e463e841098e930fc209340ec803b1c9e0204073818500ee01d43f4823301c23e1417a894680ef076407f8da30f9207547b5837f063a32446e187548077076407f80d7007604a40ef852c80cf001471080ad049a3384315860f0c5e023406984250872001403780770942012c3f0806307e203c404291671a26333c03c80671cba3b2c75d8ea1077a039441a87b5011e384c1798046811f00ec0f0808e81e309340568ce10c1e02340698425087200140378077094203c40418081027639747658ebb1d5e3a8470983bd01ca00ec16d81e11abe20d209dc04b08ee0eb2078c3e7015a0934670862b011a034c212843900de01dc02587e100c6344c078811300163672078cd1319c218ac30784a100c233dc7658ebb1d5e333c03c807f077a03941828ea121d243b41068edb098a16c2056c08d01a601bc0028439086a012c3f0824d00c61bb40568c910522030405d80cf1e6e42ec86b845b0bfe0fcc6898ccf02ca3b5c7658ebb1dbe3abc33886c918f631442a38c3281df1b246fa40d3800a034c07740d5878a0352077c3c5000a093402580ad0522033c86b80d587e21142069cd3907e23882046c005049a012c64790d7015a0f9c1f8921b0096)) (q (ReplayFast.packedGroup 6 0x1ba434a86ed22760cbc33e80b1076208bc11c86ff009a1d445d987db20f615cc8b6902306d11d463d4884d0aca169c3a8827b05523ce2426cac31099013600e86410abe10540b4908d009a018a426c7230ea243e4308c6110c8b0ddc5c546118e9a191430848238c9a26c231ac005003a19040e1832f0c5a1ad489d884f044a0da48b687db1065070e3c889af0dd503de00280f70e9237448a040f78c6a001442681c30dbe187c07b41c3800a18d40e1884c8faf0aa41598de083871904411828f0e920074316823902ce070a3d4c65302c118d60028635109a007477c84650d6b08e43eb46358c82001442687910d6a0ec43a484170c6a418c0ce87a88dff1e4400e84650dfe0342426c00510661f9e6e887e68d2f08dc1d840f789b2138407b869705a11f9e3a483238fb62ecc8b687e704f90b463c8801d0c8211948ec80d081ef213400e84d90e921904316846501ee0a3c19186370bc60b42427c7d70009213626c8791003a11941d9484793960de40f9483d817202f42d64837868a34f44bd9075139d05ae3a4836b06da0a3c0b58d2e9067194c417c37b06ee28b2415c653158920a639784350a55070e83181c30c69208e3a48d00811b0234223462d89b213840684525a27223620adc5850b421c8c28985172212336c7fd885d0d5a084c5b282bb09ce352427685250a4e056c81e882e8857104c27c862c867f153c329833e838710ac0e1482182ce0da2405cf771aad05de7f58e031db23a640bb89ca88ef006c23b48098896013485d4801923a0da23dac14b0f690fa62c883fb081a0e2c1f4813087f71644278843502620fec1c947fd8b261c6c2e3840c8ff3453c00747f39e5a10323f7c62f06c51fa6253836a8fcf0d1c1b54001a0ca425400047e182d22644022442f868a10bc69e41098212074a002c65300091f562c9871f094e0fd441b47d18aaa152c53547cf826a18ba3e4c13d17891f1e3488dd28f6b04dc01847b38e920c6c680479b869242f2002c655000a1e6c83e837b14f51e9e1468f3e8f3719543c6c37717451e1e2c3858517cd0016002918f0f071d243bdc345210e34f2002c65500091d563a486370ef63cfa002d18f0e920ddc159837b174629ec19e87db176641ec3aa812f000a0daa3bdc4170d79001600e85790e922bb45e98641051e0a34002813f0826316c0e9863503761af42628dd48eef139c0928b8f0a051d562ce8c5a88a30cf483d845120891d1e3bc838a8e2704240a746f9886a0c32365c6a30c9d1b061cc8cd6878f1a8c1e344058b2a1012359c725195d07160e280128caf0f5c08d88848c870ae400745ef910217bc4d9457589de15d218ec31d04110b7616e8cfe8c6301643f340d99aa2036203ecd5100f9018e6a8806281af354406b410f9aa2043a06acd5101a918be6a887a682633544098462b9aa22eb2313cd5116f918666a88bd08bff35445cb45d79aa234c22e3cd510b8d04fe6a8813e837f35440df42819aa20a022dfcd510f3516ee6a889de8b6f35444f245b19aa2332a2bccd51118515d66a888cc8adb3544677453b9aa214ea29fcd51113514e66a8890c8a633544423452b9aa23672290cd511065147e6a8878681ef354407b451d9aa247b226acd5122250b866a882e0897b35446b440359aa200d2257cd5119550d066a88340894f354467844a59aa220aa251cd51171112866a88d76893f354468944899aa2346a23bcd5112d511d66a887fc88cb354482f44519aa214fa21fcd51202d03466a880d08063354401844359aa23fe2217ce6d06d902de2c583d903a21bdc37c8889016d106e5ba8e1c880b02846228209089e15e203dc07b1ab50f7e34e80a105fd0f1e3d286870d661b3a03dc07b11150f16015880a877b08bc8384367915a193a1adc54b20990d0e164859501420cd41e383d10fd90cd66a8916e863b403c105430d87d2365a182cd51028a0d0a16dc28d0fe50a960838170822304440b842338c86200210fcdcf03223aa210bc18302fe375a108c4e71089083e1cd863c841b16142ce857483f31a544be41e18d3214c20efc5970ef5076e21b83a683ab028434e830083a31a3426a417b8b1a05ea0dbc1491bce39aa0c5c67f0d421b320c0c5d708c905ee2a38d4882c70a946f54161a35e2c1c1d08aaa82bf2a741cf8b0c82b30e641cd8a9e82af1684826413b9e960a746fb41198d320fe42c88d5c822b045c8fe40f38cd20fcc2b1841b0ee61dd447d40f18e1e1c442b1884081cf15944c140e58bbe093422c40d38a9e2c02058c7770ee21ba203ec0831cb501ee3a98b2e801b087c291892d1255002601484f8800f0034004800680bb01f403d8ef680770934025808d00ba197401d827e80bb0934073805c811b01743d0824d1c4e00161268005016200ee01d815900f1018e3a5853d1a561c5c38f80d680bb09340318ce11922012c14880bb2176435c0b98303019e032c6b6803b02b20014142907b0ace25ec13c83ad1322034c6e889af020a08bc220838f0c8210fc217866905fa2ebc04487ef0b5e11b4248844f011a37d407880f30366085c6f1805d01de1aac626408d822a02340728fe71f8a3ebc10f851d207a2452072c5b71ee63e3c74d8fa91f9e01f407280fd043a14842508618811b056408c86c90fa202340b087d5107a16dc7bd91591efd046608c8f9f1f82) (q (ReplayFast.packedGroup 6 0x11c34d845f022205c411287d90759044600286410bb600341f983bb003a070c2238413225e1db41468829002e1d244c8850e808f0fcc320831b0aca1132006c07d000a190409f83f7001a011c85d84250985011e002801d027e0fdc1f384a70e92011c1b540498e92437c0889142808f1d2400285db0e5a04fc1fb801d07ce0a3403e81c308be1d34006856b035a0af40188c5f20f6001403e81c308be1d34006856b0c82112c3c087490bb61cb409f83f7003a0f9c14681ad057a14ac01881130b4e317c0bb8377030e42ba006c07d000a070c22f81ad003a04fc1fb83e7094e0f5c8f185db0e921cb4320800d087210942218d4108b246cc3ed828d051e26e433e876d0ef20b3402380310a56012416b811717ca13941c880530caa2e0c64b8b34835b195460d400d800a04fc1fb801d07ce129c854801d000a04fc1fb83e70bb61d24396828d006205940d68005027e0fdc00e83e7051a01f40e1845f0b4e00c40b281730c1e108400680050bb61cb409f83f707ce0074018852b02ca264209fc00500fa070c22f85db0e921d3432083bb027e15ac2268365809642ec01d87eb0c6d04fe002813f063719042ed83bb0e920074038803b1a82104c3f4413f800a19042ed83c100fa1d2409f86370eaa0c6c4d7413f8386190422380050bb60f0434d83bb003a104c146813f100e1db4396807d08be10ac00286410bb60eec1e0869b003a070c2238413051a04fc8b0828f00fa0d9426c81a688bf176c3a4801d0c8210646a0828d011a127c22f8f16811b02341dd450f8e5a007432083c10eda1de43f744d9935e08fc19c44c38fd635f20e1c641000a130c03e91e303861dcc25f44c3896a12e46be44bf990641a427141c38bb61d24320850f1afa350425c828f0d7906fe320908f0e5a00741e0871b0e2a1c3c3f740e5803a19040e1407d800a01f40728693003a19045d9907b0fb609bc31a81bf0387127c29083c0837f041c1b440e5800a1a4c396801d0c8206fc43d80e507e64514847871b0e2a1c3c3e78e6a81cb1d3425f80e50ad601f441181c285a3130c40441c390f6001425f807d0c820b441fb86d50b4e211c14f8f5481cb1d2c3208005003a16fc03e869301ca070a25fc1bf03bf1e4464d41bf837e00141f9807d05a106fe0ef807d0e9a00143498641037e02f426c882b097e15ac4048791081e130a25fc64109b202f420a88090e961a4c3c88c9311261ba4403909b016612fc3fc82ab0a522132415c4d9017a1904002801d0b7e1a4c3a683bf08b220cc1fb83e70e1e42ec3d6856b08961e44261c4c30dd11eb60b6836c837f077c03e874d000a06fc415855910f644643d68dd11cda1d342b5882302a2201c0b88225167a19348be8a068f5b01f443d80050c821fe438787ad07ee1b541b4487b800a1a4c32084590e1e3f6c03e801d0b7e070a427c29119c2471a426c72d003a19048178967093e111a419c693003a19041df8fdb093d20ae00285590e96077c00e87f902de090425147f98c8200742df836c8f53177c148818e8c67157c90041df80fa001416883f30e9a00140df86930f221cb4319870d03bd18ce03e8641000a0b441fb85971c7e1b5400e85bf06d5165e00e906302ca1482168c641003a16fc34983c10e1e177c0e1407d800a00743498ced240a0f9c03e84bd0e9a00140df807d23ca165c2ec869319da3cdc4be407d800a01f434985d90f22156434b82d080fb190400285db0d6e1a4c676874d037e00742df85590ff61ea4349913b19260ccc813807d0c660bf23d4c69319da0fdc902874904f20396072836a8eff152c5dd41a9825a06a235bc7490d6e0a3c31b4443884a00ec6a041ad857a317c0d642498a9e4772006c2490542003416141bf9b3e177438786410c2a00742df81bf087e41ec083836c837f1dfc6cf870f0c820fc426d8615003a16fc1b681bf0f521134221818512811ea63d4856a837f1a4c00e8641023206fc36f47a99b3e177438787150e361cb40b6852f12ce39ca3bfcd9f0bba1c3c38a871b0c820fc426d8615003a1cb43bf844d00761e6c4b3477f9b3e190430a801d20c6157c6cf85df0bba136c8f183f102ca06840188e7300a2124e1e584928dbf041c0a680550dbd1d4688c82fc8dff1f6c83d8137087d043e320908f003a0f0438d85df021d1bb66df80c48dbf007432083bf08b20ffc29041c386d60a44670832f03851b5e1fc88f923391b5634980e519c244ec13c46b5887e177401a465384de04fa31acce1191e070a308c5df0261181e6868047089913862c58ac6895f00ec224433f8b0a161c5f44337873e049442240f787ca12ba058ce6d06d101f63c884b90dbe138403e83b2815f41d41b4404d9886115c6124005800a03dc329837b0c9a29da002c005009a02c407b877f1df237442b986350f22326c34f8723003a184423284bf015e20ac303851511b2194c5b2833e816300140588336867f193462140b18f2237440584337809a00143c880f7003a374464d87a90efe184435a8ef9066e119436b84bf067e125e1bb87f8867f194c19f857b092e2b1235ac6d509b62b0c303833e8c231ad4002433f867e1c8c3208515018a1842026c0050c8244ec3c880b1009a326c41946358ca619345cf839d168d02c63ed907b06460ec48b6874b06160da2026c83301ee001432087910c6a) (ReplayFast.packedGroup 6 0xf3a0a4c81b029218c40db42dd85ba07523d9c58717d51c2e4568aea8d431a146b844718d42193a0c5cbcb08e2062a37fc58d0dfd0c6618c87b2838b1d840e240b78a9e02da18fc70b063d1e0639d8e1083ef19fc0fb46af8cba1aba286c6670f0112d61cc84b4802f143400b42db8bc60b6a078c66901e1117e2ee845e81c31c8c070472b89e2203a2ddc5bb04fd1aae355872a91cf15f4539453f8e6214fa33cc33d11cd196618c865883e3163c0f8448f81d2123a326c6870cf107de32681f68b7f199c2df451da356147225ec4bd06b923b62a7854b159d2386470839b1625238655b83991521233646683a107322af2466cb1907362a6a461cad705762b7a456c0051592106c56b440194a2163c50440578792015c200489b8b122b5a449c57d0b122b923d1c6a30f45222e2bd88c707160e4c27887b491132e141cb8bc090f70e641ce8b66909b1e6490941158ef21db43908c5f022921061cb8379142101f6009807c906704f42c982048fbb1d9c3ee482d8d462352415c435180120262678808905320a455c83a1162920a61cc839b152d01f603e8b6707322c32411c823157e0e6454e482387360e8458d463d8b1228122d2c4eb0b4a18f229bc5570a6d1bfe2c589fc8ca7194c545839915411b5e34c86d68a8f2e042a38b8c89c316142c48ad483471bfc0d184e08fd71fac56b858b15911fae2c6858f17d5136626c87ea90131a8c8fa47f98b0a162456c47ef97ea1a0c62841078362041c0d747eb97da163c56c47d989721af23e7c55711091e061f992028eef0fd402a8392881b15942068565196e04c23aac54f16fd1d462a7854b18311b767048e190dba3b820dec4db0c2a0fc46cf87b9220217740de4747893e20b237fc1a315a91b7e36f8a9907362c5a36fc3a107322aea36ac54f17011ad61bb912a86bb41141ae81450681124e2498b6107322c1a337c341060a0d7a32ad04506be32d4470465387420e6c57e460789ce19ba054c0a90c0d04661fc81188c6b163c52746038ea20bea2cbc13f033115d607482fc8a531cbc2ba44e38f6a0d7a19bc58d066d06fe6b28b9a82bf057c0df83a1156113662c6858b1595130e1cf8776896b0e841ce8aa089270e5c1ce8b1488bf0fac91041c39922070a225c4af1a8110e662f814e8227044c1b644259902003a1e6cb990d1232321b2c05100aa082a1b0c5850b122a9218dc71d06d9056e0ad8c750d0630220dfc34f073a057a08cc5930c821a6408c8e6f026a06fa166c587220a2d9211aca850d0a287a0cccb0907320e845b180131559056e33f8689180d04fe1ce8397073e2c5c0098a98822f16142c38bec821f153c2aa8a6081f32ddc0078455173501f61ce839702be004c58d4017821a3fda006c28d06d50016002800d07e603e41b08277003a09bc21a8d07002e1e64059801d0c821bfc1da8773211d012e0cc85f8801b04fc00280f904e6003403e86550c9a2d3c61780170076012c08b831b189a043c1bd8a80821f1cd4002817320fa2bcc1d0815b0cfa1a4411a83f11811005e03e800d000a1cb400e8641002e150c08b83f312f2425c2268449096a0eec087833d06ca0f32087c64107e60eec08787bd005e0b32087c64107e62c9c27788870ef2164c420810f0dbe418a1ddc3bb077e1c6c3a341178caa19342a78c2e802f045c002801700fa00341f9836104e61904137801d04ee10d468383650786232466482610e46195432682af15e62d3c6e98c0886270c4c1b443658aae221c84b81370d690d8600e864107760d842ee85df0f690b5e34d8618822f0d94002807d001a005c16b811687874884024811885af0fcc00e86410aca0b5c2eb909b0f790d960028641001a005c1f983bb077e1c6c3bc838b06c61d0c2b2804882ef032c05c833880931c3c38e836d020e05c406587a8802f003403e8049002e05dc07c86550c9a30bc39a864d0caa001418d8c4d20f6139c2d0811b0a06214442e8ec306d10c6e13b826f067a00743a5836f02da1ad43b680e4846b190411a431386160ec216bc6410d3609d411ac597078106b62528493088d05de3208235002f003409f824d002e00143a6801d02ee0f9c0d68653001a04fc126874d000a005c0bb81ad07ee180c1f882910176323c64882790ace24620bbc00d027e093414880cf191e005c3a68641089a111c16b833d06360c4c0bb431b800a09dc19e800d10c205f401689af01c90b5e0068005003a1904166817d0e9614bc1b689af0bfd0b36016801b21361a6c07241c385220c6417d41ad803a0fdc1f384a70c820a4424f80cf20fe05de2b583c2827f1f6c07cc07d001a195432680c786ee2ea2024c6550c9a1614617401780fa0034002801707e2011c14885df049a01f4002864108b246cc3b983af063203e419c4017801a01f4002874d0c820124647824d052202ec06784e3244217748318017027e05b4063413f800a177400e843f00fa045e32a811186f6265200bc641000a1a64006922120c6177400e85ff0b2e21843de801712720eb2024c6150776177c14880478176033c271400d80fa001432087490bb6070c00683f30776011c1b2800500fa070c0068047225e1db432085db07e60eec22f87490e5a111c20981110c6e012438f83490a1d044600286410bb600341f9801d0386111c209912f0eda0a34414801700fa)))) (q (q (ReplayFast.packedGroup 6 0x2ff646484b50a292fe663e8169211a2184831829106920e9c060849e833b0eb44bd8c9106d206740b14bd18d261e445e84bf581ea0c6419c4bed874e070c0c74beb9b8a1c64169802b0f2d154e780855317d62652528c3cd0aa6265433f868914a12fae4548bcb1bb52fa65e580ee97cf25fc21b91b297c734545e9c79d17052f463338e3f1fb61c74387884f06d52f2e35188a8978b04f411d91f31783164c8c6442586ee1092599c01300fa1e7439a800f073a2cca5ddc1170f3a193a09fd121027d2eb63b083452282119c38787f488cf0d144bd846707211ad635a8b99896a38aa5cbc3a7077e2e3e8b2818e971308941b4465386f60ddc50744b58ca612d41cf8d868dff3c04715837b0dfd097e1a3825e96fb0d1c1484b2986ee46620e4c4ef0ab61d2c0b481c8827f004c09f807c9633418c22c49c59b8a0daa4c9c37708f9186e780855306ee186a28ec23b164911c6668849e815f25ec69e8c91015d0ffe1bb8b2882f73c0466688b910a6359428389c502f5066634d876103310fb61fb83e7066906663f2880316ce0fb41ff83350592147200fd205003e264a09fc199072e0e7409f8b1908e22c420ccc00f097211c40cc4b678b2625fc09a8c8a96a71a6c2ef8521013643c2599cb3316320e5c6b84b4f87e61faa0dfc1bf170912e657f839916b1007e333913b192612e400f4b2996522c343488b7696970f5c58a4b47800a38aa363c43b086e06c408386c695532c141d08aa8967b2d745534b35954a0a1c5ad4b298d121a2c57f4b23963e154c548cb23073e0e745484b2396020e845524b1f963e0e7c1ce89f6963f283c1d089f8928f003c1cf91c9001d23c653880a501760b4a3f5c65d241113662a68b528347068c26c81f70fd5023e099833d0e6209ac1828539011e311211ac2350cfe251a477c8f111de02dc47a4b1b9c5a112246fc73911bd2c5e252849a84b3096429080c105212c56333920291ff061447f4b138ca22bea004c0250011280e50191d495e701b437c4aed89b61112059c18501660bf2573c55b11092b966028c5d08aa31c22f7c5ef1ab5179681785e495bf2f0c2a28bc695b333648fe4ad78b0e161458f4acf8ca231a2565cc2b0ca230da4b8c97118e129965f0865117a922a639188a8901f1554407496392c641141358340947715542a58a3a942f314c2a28c348e8f09bc3a34a038aaa152c50b47478a421d1a4b8c64718ed05ee5328a5902f6280a1c6c97116561a245ab436786ce0e32563cbfd1fea2fd255fcdbd0d02387a55ec589153d2aee62484571855273e4e78c10863b0c746384ab7989e15146184aa18a9a420a4b8c6910d16304237cc3c91ac5052e0a586f90f6924467f888b910a6220c60f88711896301c4b88c2c872302c41c8461d8c3a15c2248c7390e6e310a051c0a309211b3636684c912210f2e1e584908eff153c3bf4a9d8b1227da54dc2b9150d1e5634a84db07de1e5254cc5891419162e2c59184950b0f943da4a7b950e1a8c54449a7934e2d5c3438b4c863b2f5415c8b4c814f029c18e40b98d4a2a0a053c0a70172424a53cc58514ed246e61a891b178529de7f98ffc94bf297c5398c7289fb144445a8c970c0a13f2223c7d9088d29ce343868d182129c690c82fa91331a3c44c49ff8b0a27fa52fc6890d0e3012526c5a1189d28c652686890d1a29ea50fc7251ca128460be8444941316846294a05862233e41d64a0196620652339c673136a15144de49fd845611124f2cde31fd510e621a8438895f104c1e484af0c75277e614815d18b5273e1ec8c36937f307c4388a7e937326e434586890d0e2c8a4dcc9b916961a4460149b98d1a1a3c59449b38e0a07aa4d3c68b0d1e31ca4cdccd31fdd26263608a3893070e841cc89fa92d7475c6f8879d233d0d761ae826b04e219ba0acc15919fa2b02411c96b1049131e26380d08dbb37c44118824853b354c14e86dc92fb033c05e833892f306ec522496f87161de41d340498bb601224b5c8cd183e20a24b3cc8f075d138e2ed89c30eda0f0224ccd9700d210d21dac93107590d061a084e28537164424c42978f1e0ed20b1c163052e377c14d8f3482c73d3c0b18f2e843f087c14c829d1bf1087e6f582ad1e9d085e10b821e928f2a143458a1c9283297c53c8a7103f629422d2c39b0b4924ee016801b029d238647084de926302ec065824089530e6c508429f85de12a209dc13b12620a7c49d413b85660a7409d8f5b0ce23d4a49dcddd1bd112ce25983d4926337f46fb86711c0d24b606780bd207e337a495c71d0bc2178c271491b85722cda011c0230da52466822835f00aa408248bc5a10f01234627388d11089245629084a70fe9244e2c3857d17f1244644188971a3a43845734583922e160c4df490d95da06ec62d489b8e72152c41247b38b0a226a327c5850f6514162f986fb0a090c262a78f18842b133c344864f071a368436984b10612085485b490b810a020417f4613810a020430948ff9986113247dc54b17c523e62a7854b16f522f68f3834b026109ce1398cf5117a41141f383f7068122b6034921707f646721e5c3cb08890d2e1a582c90621206e24f897e8c2b199c30a480f8a96280230dc54f144d160630d800a836f13243184149836e0522171c5db0b0106de0db82e307da12f209ac147026a1482318ccff05c2) (ReplayFast.packedGroup 6 0x2e32327c6d51b220eea2a9c5471c55056e00b87230fb60014594815b1c56137c3af85550aa518e61bc8a308c6b2a9405b8aa28c332e8c5cf84cf23d117fe5198a2f099e1a9490390548bc709a46ca458f800a33342c788be88432b0c39188b908422cd22c7c9af078e003a261c3cd098516364fb858f142515865b88691160d154e1bb8a2f1b22283a2a3c68f0d1a2bfa299cb0307422a9a1b9c3731a4113c60458e3a89872e8c3448b70893318d450343f98676130a186c3f90931097e2f1825e81e713c418640f181e203ca1e1c3f9078510ae20c842a82d70d240b5444b8d123192119c6870465057e32e844a80fb01f40af44438876110a261c58d09850d0e04283428a030d1c2ff44c78e761aaa075d1fb01d5056e0ad868d0d1e24ba243d0e30c721c6c2e387fd086e39aa212c9f90736288a210c723233222e405b83ec883f095c5bb43ed95460a1c5ac43cd8d1a2e821ddcaff016e2c021d9c3270f8d0dce1cf839715710cfe1cf839713f50ce62a5855514d10a4e60680b71865014e02990f084b332443368e6284af02dc5c242498aca2f120edc4ef0e9605a43e188dd06da06c620884a6833b286c54b84d9167106661938bdc82c7099413380d282b7227444c8894826b13bc2ad816907e60c6c4b741158e721cdc4dd40a7a3ae2b241438bb6814b329c4ce4053809e23c200fc70f0e3a0dac18d816504b1005e3ed80a5003e176c3f5865d0e8239848d980130ef21dcc3b683e707e61d242ed872d19362d2429584a7002e04540538052803f029400f83f3026a1a6c0cc8b67004e02048784135814a007c1f98bfb09061f6c09a813f86ee257a09ac01f07e602945fd87350a1a1f6c002813f1fe222dc7fd91cb122607dc52589e281d31c6c09a8e6a803f03a43ed861b033a007c199869b03b6058c19287db000a333445c88bf10a61e945cb83d70492056c39a88250362141c6a48355001e1e745c84249803e067434d80050fb603a40b18b9707ce0fdc1eb8333199a22e442981db065a1cb43a58e2f00163c0428084e523020bfc04084a704ae0daa0b1c0e9090d007e052819d0d360bec3ed83890602026c3a6801f192203a40c286b9049215ac05681628493092434d80950e5a1d2c149897f08b20f9c8e984230866129c1b9816f0016035c39082c5063314cc26342938e961c748628b5284930b2419a83ed0bba25fa0cec19d064a03a405287db000a1d345e888c90026076c09f88570492154a0cec0a501d21f6c002874d033a15ac056829303b604fa149c6930f22199c7ed884f1f163d5c1498f40833b029407487db000a06740ed861b027d09261cc839d040b0dec511413f91921c8c666813f22b5076e08b864f03ee0cfa0cec6930f22199c71f8b150de60ecc218841f20364242074c0a517a21f6c2b3842101d2306c1bb800f03ee151a074c0e90d3602942b38b971936200c0ce84210e6a00147f888b9117e214c3d28005064a02945e88bbb0e6a1dd411d87db07ae056c41281b10a0e046c10282291c1506c653b86cf1111056e3b283cd02b635243f789690cfe2fca0cec69b12f634f41648c9103960fb40c7819d0c3103a65e880a50fb60014074415583b604ae19c87c081d3004c464856708420c9439a80e918361dfc596839913262fa2074c8c917762ccc41240a581d20fcc28687eb014a150c1dd81b1025605540ce81770ee62f641d8412b81d20fcc0528543025506c61f983bb0fd604ac0ce87730ef212041c59153132106765c783a6814b00143ed819d01d20fcc3f5850d0e9a333445c80a5064a25ac0d8869b02aa0efa0d8cbad0d69029607483f30fd6121c074850d07e61f6c39681b10d360c0417d897f0e361c543879181017624c405283b30eea322a0d8c72316522ff20cec0e907e61fac28687db000a1d342b283bb02560c94057815512d606c20aac69b171e25fa095c105135e347c1c540e981d239843b9865d0bb646cc90283b117ea26ba074c19d02aa26c43a680ad15861f6c0028bd1021e09242438a5101d20c942a981f71a2903a64d783ad126240fc180838905f603a40958719111909263a6810f158609245918857064e154a0aacbd1033a150c56187db000a0c641928155084223b460d877f07362fa42a783cc884331f48468d6c86332f440ce8ac30fb600144d783ad17f208fc4768c1b06320c0417d87fb1922158218cc249165a0e841938be8833b2b0c3ed819d0bb6197473091b30cfa20dc25a8b46833b06743ed800517a2333445f87a5084a1bfc2108319064a2f4c243c34512f632446cd874b07210c6600287db033a2f4418c869b06020bec6488369075a03a411282408843003c1cf8af715e22e9c5644319999a22e444b8ac311921ad437f897b02be251c15b84870b2d076e1d3843b08b106760ce81db0bb648143f5865d1cc22f9c21089af1bde0c644be86bc83b706745618bd10fb600140ed80af03620cb43d48be683b70eb44d7819f1632418c0ed419d95861f6c002819d0bb619747308749236619f48a08b98833b2f4456187db000a1c8c0ce832502aa1cd47f888b9084a2f8c28a41b191922e620aad1ab12f63244410818f06d205940aa82c91035055618b897d19f2243c48e801902aa06c20cecbd115861f6c0028723075a26bc11f819d0e6a3fc445c8bfd0602180c3fd8dc50ac1)) (q (ReplayFast.packedGroup 6 0x954162914306de2c5c71684a501321ebc06840f9814e03d431780f904290b9e04180850102469417f40f98bce029c07a907d0e9a19b43178993000a08ec3a7864f03ae05cc3a482d50ec225ec69e83451b360ec415b81cb0ace0db42d386250c421dc43ba8aaf15e61c8410584f907a22c2c0cd8381199a38ac1738f9911720d4c2f580f9112e2cfc00743819c6e00cc6ef42158bce03d483e8993000a1d3c32781d702e61c9432687e9199a38ac45c88b70e6a08547fd8b75113e2d645b685eb227e139c1c087008fd30d4c715464d8bce264c07a874f0c9e075c0b98d950e6a193460f8355001d19362f3864f0e9e333445c88830bea1bec4298d950a0608563a78ccd11120ddc5b5894d042918be2b287e8814f179c3a6866d014e073e83d812f023615cc83e82610e92001456881cf078a1666340868718a2440c61943c595a2108439a8ccd183e22e444188530bea230c37d85030b31029e05381730bce1d34336874905aa362c38e85a90c9a1d3c41b81d7014208ec3ae859f12c202743aa82bd0c5e0f1413f48378bce362c1308749000a073c30cc3610e9e1a742f3881b0c310d861bb836090370ddc65f442586ee1092326c5a90e3a19b43a485651a9a422c098871f0019029e32680a720fa20263a7907d1007098400287350b1f307c0774203813604e40388203034d029e2f38d810bce1d3433682610c9a0a7c3a4907b025e073c2c780050e4a1cd46668c1f0e1622e40538b750b31163e561800508431dfc476839b069a1d4214fc005084225ec14f874f06ee163c20f44218bce193c3a7837708423332326c5650c9a1fa65e0823b1b5e10ec0fa88328c9b179c2b985a90e9a19b46c587490c9a073e69e8ca9039d19362f3874d0cda15cc594856504c200143f4828d051e24cc01d827f00b2111426480ef0c9a2e0c1a647e98fd2318c46e47e98bce1d3433685730e3a1d243f4472b894e003238cc14d0e550dbe06581670e320dba30ccd950c323452066c0cb019a1afa3fdc54f12a11fbe3158411175d02de05b8b728fd70d841bc858913fd147e1a9851e8fa72e345c08aad0b42356422b4639800a307c007451f90a6220c43885f5223e1bec1cf83550a062b521e6c5e70c720f3217cc08505f103de07b851e8f8710d4206409789ba025a37ec4df0dfa287a304cccd117e182445c88830e6a173443886a521591b3666686350d4622e445f87730f4a1b323e0d0dd21251ebe336841708891ea62ca877d8452081a3aec437087a33fa3aaccc1193d027609c809c8e9f0ddc47c474196b608345af471d805e432a23fc3970a29085646086e7117e1e9445c875d08fe085237fd0091a5119862a78b5a8ae306ec2bf4299853215c231ad01d0f39186639a8ccd104a22fc1e38b828bff1c943478269200d1716343868f161916662cc839b177d166639287b30f5e30ca278caa9073e2aa41ce8a94884b2b445588b9b170a153c656859d0afe07642e143bd877a2c441d08ab4877b0e641cd8a8e850f0f5c57342238992193205bc0b71701056e13d80f48243048466640f5802e03d456287db105e056c0b083731ba20d14430837716e22e8c00788091715056e07a80170fb620bc0028ac506ee2aac0ad864f050e088c5b04287802e1f6c1bb8b710c9e20bc0028723050e226c4528b8b1c561864644875482b7005c3ed80f51ba2056a111c34510c2226c5c5415b86ee2dc45838691105e0014562889b171638ac355875481eb056c3ed800501ea088c1bb837b144a2a8c5bb839b16b20d14430800f16da1a8c877422381ea00143ed815b0ece0ddc1bd83bd12f60adc0078223068a00144ca88611722152c666887917350ef6002815b01ea1f6c1bb837b016e1d945c18425099e0d6c2cc839b0e6a0ef45b184f1114e22ec7f8854b19122d722ccc15b0fb60ddc00280f506f602dc1ad8b83099e10943b28735077a2ab427888a711763fc42a58c89167913c65c186cb1a290ef639a91e90d4a0ef21adcaa507362d6a111cceb216a1b2a07ac0050fb6056c3b387911ba212d469e834507620ebc111822f01ea0ddc39a824110c214cc2d0835a877b1a34453415b82b61f6c0028b290bfe0ddc1bd83bd144a226c5b68e2b0a9e32245b543bd8fb62ca42ff872306ee13c40ad8515114a001444d8599077a32245c886cb001d0ef6002889b016e1c8c20f8b7b099e106408583bd2181166644d80b70e46145446c88a510ea0dec1bb8f01146627e447488e51452133c5ee85370546166450f8a2b220e171439a85a30df6083c18344f186f60ddc2ff87db165200140ad8dd11c5613c43a78a251ae2226c5b58c8916d913c600287db16520ddc0ad85ff11361c8c26f875f06f638ac2a186ff0cc202a431a8c8916062a9c13284f08c6b0ddc00287db0c6a0eec0b184f08dff283c8e7800e8de70d3400745ff8fb61a0407743bd8b320ef20adc01702b61f6c6e882578c9e2ca400285ff06ee001444d87230a2a38ac12b86b50daa154c5c64257800a2ddc12b855317211ad646c88a50fa647a22ffc7351c5615541bb85ff14491a362e6875f0efa42b4438464f86ee130a2a9c1690f8613bc20888dd0c56151e63e908d0521056e0ad87db06ee2ca400285530a9600142a985470e46137c3af864f0d1a1aae3e184ef02d2104446e81c9017e14c2346cb031b22) (q (ReplayFast.packedGroup 6 0x8543b0834512f632a41d8836d155e12243b887750416105c02b819b163504c62b38040818f08ec1738bc10136159c178825f1055029e00187e10bce000c020880900cf08ec3978bc1027a20cc04d82f505e6435c6db861f12f640cc465404180061f840018dd100ce029c02080f4814f019c0018dd1106e0a7a033c003001a37442b2806701ea1a746a6859101e6242c0a0813105620b6c12f82c50fb1019e0018565001a179c38e85a900ce0aac3ba83b10ede1594397823909aa105c053902508920fd42848626814f27844c890630a55019e2d48565020a0aaa001c5e7000605a42af8067014e147403880b78fde151a053c0f50d3a0a0a033c5a9014d000e0018dd1000a179c3a78067049e1cd47f888b91106159c19680b7018e173412a869d0b2a0f7c050890b1922208458b83d7103617ca12ac377083d02de2b38325000a1cd4001874f1fe222fc3d2823b0d0e1b4c26480b70b2a0f7c0508961013a0b741e78207192204b417088210592424a05bc0050e6a1d3c7f888bf0f4a41ac352800506ee02da127c0030e9e374400287351fe222e4460885310ce1b9c1278325084a001439a874f1fe222fc3d2868720d61a9439a874f1fe2230437388b911760c5a127c06701ea1a746e8874d0bce096417d406780061d3c40140038aa600341278255000603d411d8bc11b5e04f46008e0b10660bc4279816700cd000e19885651a9a422c1f780f30f7a000c4c842558aca0e242b380f50d3a16441f783e901e60bec3de82550095093e0068dd10bce098438e85a90e6a09fc12782ef05ea25ec5e0825706ee18e42a58b3c849f00342f3871d0b5209fc2b3824e84ff15942c883ef07d21ef4126804a849f179c38e8565001a093c3de8bcd07ea1eea127c5e700e201cc13f824f135e180a18bc8530e4a138426f851f0fa50c3e253861c85630fbc3e1844d051a012a155c7490e3a1ddc39585ba8097365c02583928507218463e8347038509c6425855b0392089c63e803b164909463cd8030845724641b6421d89aa0eba0f4c63501dd041e2ab84ef067a411402a873106822a1429d8411107a018c85d89fc814f05a438e89e10a6100366e880050e9a179c33680a7001a041c3ed907b04e209ac08681e9004a021c33c821b188a10cc1e7421b86f623ba0f4c5e70e9a19b4053800d020e41ec3ed827104d6043439884190b62074c0df875d026618c4031822b0a75074e3ed826b04e241ec2d8810d04c200142f38735037e04cc29f81d30a86307c1bd894083a716c42c0853a837f1f6c135907b127616da086c4190e92155c2778537026e14f441e816f045642ec2d6844507ca40e2083c0a7020e186c08880050203333445f810100df186c0374107820e1d342f3866d001a10643a487c50aae13bc29b80f50a7a2fec0b7843b021a030c2d6410d97f60f941fa87490aae13bc39787fd0a5615bc1554107814e1d3400685e7000a098439a81070c36163a083c5a90e3a362c33684190e921f142ab84ef0a6e14f40b780370b5601545fd827f0866094414685ad225a121a01bc7cf10d60fd43b784a70a51003600687db014e00dc08841018d3a03e61e380ee80df333445c885311063c04088873508361a1c4c980f90fd201ba030c6cd01dd00de09f8847000a333445b8ffb18c203ba006c0a70bce1d343368749001a1cc419e827104d641ec01b80ad0ad60184099836b051e24cc310803b057a1c8427281010b2a18c4047869d08664352080c74d015a15ac15e811b067a1cc43a480050bce015c22284c90e9a02b466688b910a62f942818f77209d018619e87310e92246433c9143021a188401d82bd0e4100de006907b04d60cf43a68731014e179c336874919920dac14786251266188401d85a7006e1a742c883ef21aa1ed40a58477087a0b3c16182b10936292c3649101050500de19e827104d641ec6648749026e0dac2d3842f03a600dc05f8171020100de19e803b0e62183c3da8a85086a0edc23b83d503d2459c167917f05860a84125910f19ca086c18780bd207e018488c803681fb1f441bd89cb12ca0ce2006c261014e179c3a6866d0e920b540028d8b0e6a04fc66688b91106214c006856b1e02279c5ba80f90d3a10bc30c81d70b2a02842cf896104120af411b8e6d030e1d543e6836905fa0a3c5f540f99e02179c32789931ae217d437d850306aa01be1bd8a24801b179c3a6866d0e9216a4053871d01f201bc2d580550faa003413f406f87de164434e813f130a0d8c216843d108e1c6c38f8c270936027c03740f98e5e029c2f3874d0cda1d242d48005027e333445c88830e3a362c130864f0bea172c07c87d50b260dac146803b108e169c13f82c30eee0d943908939132103e613080a70bce1d343368749000a04fc3278735183e2ca46ca842f1a29029e2f3874d0cda1f8405387db0bce1d3405380f906de1a740b9866d0e920b543a7804103ae165405081d507be1d742cf890b062e1d5411d809d035e041c0b38b170f520d0c1f184a080831d243bd8173000a18641b0874f037e38ac1c0835317062cf4020835b03e6413c39c84e711be41345e484d301fa08740f38128837f1d3c34385f10e6a3fc445c885306ee06fa1c0c3610e9e38ac1a98b3d22060d6a1b7c69d0cda1d242b28d4d0b2203cc1f7908b21aa1c7c1fd88bd04be) (ReplayFast.packedGroup 6 0x2d02069c0290006179c3ed916d13a215cc5d98d7912f641f45688261000a108413080050bce1cd460f87b3104502f62a788fa805302f400185e704f603d401480f30cfa034c07c874f0e9605a408584db047208fc09489910c6504a623280d10d760c8463e40f98d1e000c0028ccd1172219c07c8d4306ee2c145808a8b0ae22bf207ccccd1172219c39a868f06c20ddc5808b031516440c2d0904d160a076468740f3817a00a41b08003000a03cc3a78d43096a0ddc0b186f281e702f40148361000600140798d43173103ce05e802906c2000c00280f30e6a38ac548837716062a2c88181e702ad03ce05e802906c205cc00180050e6a33347158041117222dc54883a10a66220c42e8ce922061684827904d07b613b40718dd9025100a6001803700521a3c07983770a962c0a079c0bd0006179c13d80f50052034c8d6868f0ec600dc0b98005199a03e445c886706ee2c14581914915f900a62f38003006e02f413d80f5028e150c1f480f30b22353484583ef1322318c0b381971c5a0a3414583ad094a00a41e586e30f79051e0018037017a0014666813d1c5612d4278834506ee21e4299413d86ee46c2087c89b172103e654689091526241c07c40d58b0a355205ec003017a179c24b40d386ee171205ec23b0006001405e8543021e1d3c0b48d43035604e407e83770cc2058c02286d50b9a287c1cc80d2808b05a402280d5051a17e2098c7250df9043e09e8985178902f611d8003000a02f466688b910a6219c1bb8101160a2c041dd8595041904060028003199a22e4429873501fa38ac1bb886704760e64009874116b616540e884b881fb0ddc4ab40f9999a230437388b71ff61cd489f85a116ca0e9482685c1096245c205ec00300df235c124406d868a0e5202bc68f18250106347839d0bc500de3e2903104e203d2014c0bd09ba2842006c7490af2104c25780371e7d000e00187db20f60154398800d000a010402b8083010a009405a80bf0182030c85d822d0052053c0308d1708ea0eac2bb40618bce086a014c005001a000c3ed907b00aa010402b80b5217608b405f80291ba209ac130833d0e62179c664824100c21d2c08684ef0bc9018639a80bf01fa0a9460f821711f9015e00180410fb609ac83d8055067a1cc400680050e9a01b402b8061026619bc2ca863101420f8c26e87ed21760f4c823822d08923ec42b540618006010402b81bf0082015c001833d123200346e887db04c241ec08d8005127a1d342b580ad0d721cd47f68c1f14f229dc881837b14d1015e0368003001a374402087db04d6098483d8055067a1cc400285e719920d043e2806100ae0dec529406d800600346e880410fb609ac130907b00aa0cf439880050bce01bc39a806d026619bc6c080f90e96074c0808c1f05260dec37f8a7e820326c430e810e81f30984002874d015a15ac4888dab0e9215e4257406d800a000c020806f0e6a00346e887db04c241ec02a85e70cf21c4c0368d81037e2b0c3a685e7015a15ac60f870b104a23fc78581e31ca901be001800d1ba201043ed826b04c241ec02a833d0e6200142f38cc90682041c0308d8100ad01863a48477006e0daa02bc73501fa3fc445c888306f626fa020c0031ba241ec0a1907d0fb609844478057039e323c410804080af000c83d87db111e37440a1907d04c2187c020c11b000a2b442cc811b000a207c69e83c4806f00ec1164003806e000c03080411ba2000c01b8111064a015c002806f0eda1dcc34e80ef01f2231c35185cf0d0e41ac45488a51106225c650867506a6252c22a895881f3164c3978687000a18d43d18543027e220c3fe886d09de3474667814707ae34ea037c5e70c260104037800d01ee015a020c03700060104030c61b1ba20444192800500c101066e88003006e044402b85e700de01043e280f480830c943a480050b5601042a1806080df3744001803702220c94002813f00c31e74077403780063744002803702221a1c07c861b00de165403040f9935e00dc1c4800d00ae03e407bc5930e9221ac20c8557028e171c31d828d01ed00de0018dd1000a00dc088861b020100de4d78003001a015c1c4800501f200dc07a8301013e0614116824f0bc204c42bc424f89de1cbc66787190a5500de2f38d8b0e3a16ac01b40f980061cd46e88111000a04fc7f880f9117d015e0018dd1000a015c1928111007a1cdc127861b1fe222fc3d286a520d5093e0018057007a17346e88111064a095400286a520d6229445388831176362466681d587ae2fec09f4057935e001402b825503aa00346e8800305f201bc397803d02220f3417d830101360614116824f0e9613bc304825b0a8603da12ac0031ba20014088803d0d0e095430d860884ab3744001811100ae03d401e80050f8a093e352813f042b211c6b940578006374402b8261000a179c088871d0b5200f437f8543027e186c3a584ef0b261fcc18740578006374402b414189ee30fa098c16d0a61029e042808105f9015e13080050bce04442d5803d0dfe150c09f874b0c360106397886d110a13bc3b78059193900f61bd8377145d000e00187e1014e010400180c70e9e04c411d800d03ae1d240b982d5000a015c1ef80a112c200f40cd836d068a0c7a01ecf271e82395401e905b1f49015e19885e7001a031c11d87491ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x164c0da814d16f2133c5a183850f1105361f78cff188a13240a641b588961e7c8088b790992113c1f781b4867f1a1c3928375120624045368a450b421cf41cb8a750afa13ac80890e50b4a1e7c87c82f709560c54198c4d31a6d0c5e00181ff0aae0c5c5878b930b421cf4132832192ca003a18fc57d17390c5e2ab837505f3099c53685a10e7a25945434255868a10bc4bd874919220e42119cbb106ea2a220ffd00d0f1e22cc0ff80c1017e009c8ef829104a907fe80681ff046608f20bfc17f20f507fe80681ff047a41e42c285871a8a158c21e843715a233fc23e8375148d0b9635185ee83ff40340ff421b8d0e086a14cc3151a6d097e170835511a107fe11e81ff046741ec3ed826b02ff0cf43a2878f1a8a22cc331824882f305e40c4817f19e6115a0bcc4e70b8621fc43b81790ed1086e328873b0d4a1a3445386cf05460a620ffcd4f047a1d148ae81ff20f21e3c45991df1a8a086c2a1825f04662ea45c6868709ce1cf42d088d1031205e42e18d3f0a4d08ce32085cd04662e44172875d16ee2fc48558cbc85cb271c558845720e61362119c73b0d0e1a9417c823284bf2e145c0891716f5086e5198a2f20321e020ffd0791a8a1e3c459825f23be1d148ae826706ea086c2a186410bce07fc3ae8a3105ca28fc5278a81072e338a172c5cd04660b9450f41ff867e0c5c343823303fe04c218bca6b14860fe4505421b94c228e452e8a57072e086a187cc970df61aca12fc76104bd0be634682a30a810b9e2d382c285cb0e5c52142e18ffe43e2158d03509fe04c20b8c36b190a0db40658170828b0cf43ed907b028a016c1b5429799f609261b6836b0e0e0a9211ed0790ad2351433586f520f21574124878f0d2e08f4158424984921bd43a28931207e2f6448e817706da0da432f8b7c84930a5c49890791a8a1e3c33188b304910b6e0b7836884931d14124829117120952124c02b068e0922158c78f075e09544be8cba85570ed4148429f9a7a06cc001839d06a62d5c5a888430d4a2d14172888083d72a7c0f58b4485270a4c5a2429ba2821d2c2334293953e2c742d28b3a8517360c52242838b4e09a213fc3492189089e0b7822713222242138ca6304622b6a134ccd31d29097e1a286491a79096e0c881891b9109665438c5314122a8457c42578e76239a12acc571c89093e35c89e4849324e41b6422d8b4e334c7f4421b8e4a1a1c8e842178b0a298a102c725206a137c1ab875f10aa14120f1d1f9170d07661ce835516a22cec5ab86a511a907567068b69073e2b020e9cb87072e2f0a0e8c1d1161e0e645b441d1873a0e5c58e41cf824a360a04ec23b01390726273833683833fec0ca41638a4a2d920adc6a51965053622788ce8293139c457821082031c9445a835709f903e668c8b868147169c4cd40618b22028c14d402997ee2ee4566914917fd000e2f380030052009c00a827d0fb6001408080f90052018400181490d1e179c00a80250106331c0a9861b1a7a056c33d87eb1b2905261bd88e28203179c0018029002a009c13e87db0052179c0018015004e09f407c80250106001432981011a7a1a3c663867b02c6053407a81491b29058e014808301f234f4001867b0bce194c663868f000a040471581d52069056e04080830b2a08220a4c543130904064eb83790afa23ca07cc5e7000600a400a802704fa020c0028d3d0fb603e4080836102921a3c33d815b1c55040607c80030052179c00a802704fa1f6c0a4868f0202056e1bb87fa81f300a405f8081178207242f3800300520054013827d0fb604f40a4868f010634f400280f901e505261bb892881f319ec44d40f386ee254a020c9b310dd00a6001802900821a3c340837b1439010602085e7000600a43a680f301f202b4090c74b064503e6001802900822ecc3ed82610bce35e44bd827d04a603cc19e814901f20dec0908157930612a44fb4121800a1c9450f90350df60f5c090814f8fea1dbc5934121901e290451d89cb041d03e601480f306f6053a079c0410fb6179c0018bb31af225ec8b6826120f6046c01480050e6a333445c80f306f6098400288830bea1bec42980f90a06262450a40f9800a1d9c6b8857d14b103ce002888310e20cf40018725029203e41bd80f281f300142f3882281e72a741b58749242a281a020c003005201043478652808303cc014861b01e601044ab8029000601b6002806d199a38ac45c88c110a61b9c07c839902420d1409487dd1e0103e658080f9160904865ad8b5f01f3265c0c488b080db00145138a2b01f23334274859d00d903e65078a23073238aa020c0f30052000c002837901f2010450a8a191c560d5409040f993da09a439a8c1f1841015e1348057038204c2079c029000603cc07c837712be179c3e2815a828f195c09840f981e600a4001800506ee46c41bd8b1f1c5503ce01480030e9a164c0a3854302ae280c277838b01f20f5c0148003000a0de450c857d175a03ca0abc1470052000c1bb85430b2600144af84ef07160f5c3e286e1175a003c4d683990aaa288a0a7c74d0afa36643e288da828f00a400180050ca6333445c801306ee04a42be86c1040904a61bd8a2a81f3155450740f386f221044d68a1c81a740646d08a248053000c2f380290fb645b44e8907b023615cc00280d30d021a3c5968c6f0242) (ReplayFast.packedGroup 6 0x26340eb8173040601145e38adf11aa21fc40886a70d520c1c69b80e3004502be00181ff0476099c0eb81730e4a40d40988a1f07ae046c37b85cd12c235ec10180450b4e334c28a88d9114a21d42d180af032a44244628bdd0d5213242698bef133e268c5fb8bff18fe34dc455409b84762f04419809b180210d41a580dba00640ca008c1ff0006179c55f81b5000607fc00980111a86099c06d839f06aa078c57d8ae3105a2be206dc83f143e0d3437d8af9142e0cdc61a401183fe000c0da883f03aa00447388267026100460ff8003036a20fc39281d50a2e1b6c28886050a2a23640e38921123e2b6c133901f1972081409886f70ba2174c1ed83d9023a168c00880db08ba3c7c57441c783fe000c41f81d50e4a14443028267197204c437d812517860ac461141b5800607fc00981c5236e06d20e2c5e7157d06d60ff800304ce06d41cf81d515f625ec15b82e515f106d6392911f0262287c81a88a511b2046c37b86fb07ae015c07bcae719a603dc5738cd30a2e1b6c0578bdd1a9a00a2057c325032a1b246fd9070804307fc00185e7134e00840da8bb1015e075c0ff8003170e1614587801302e6086c5d58749038a07441a28d431a7a2e4c07c81f303660db41068b9c838b0994392911f0a2240d40e38222815f07fc00181b51762179c4d381ff0006004c0b9837d102614d410d87f10f6202ba0dac021002607fc00181b5038a1d9c0e8839d053e0d146a18d3d166e1d2459d81b306da2d148988545041b1cf443441c5800607fc11d82670bce269c0b981c501da447c0eb87250262144450f903509be145c0e385cd10aa1b6c1118c37139e13fc2ca820d18d1088e45287f7064e379436982ed0dca1e4c3db8935056907160ff800304ce179c4d3894316ae24fc59b85850436447c0988a1f206a2d4442f88d90086047427f86f70ba2174c1ec85a3096e2cac41a809d080e01143038b3a836b008400181ff03f620fc0da897b056e07120fdcd612385071613385e7134e071439281310a2239c40e38de4838b061c09841b5907e099c2f389a70e4a0744098834d0a22071c0c38e711bca385c48d4187966e049454f4021800607fc0108bb10bce269c009817306fa204c29a821b0fe21ec403780af961e0994193872523422acc6b09215206a231480387f723160a2415a407b9a4a46da010c013004225ec02b8bc1155e159a02bc783015d0086009806f000607fc0e882670bce269c0098725004201ec2b291b71912015c50f911f0a2e334c2c886fb114a1b6c014819901ef2f8457d820f18d101ee0e8802104ce179c4d38565236e287c88f80570b9a22942c88c790332302a010c2670bce269c3928abd026240d408d83d715ce0a4a009c00303fe008451a80130e4a03dc6e882a9055e2c3c347807b170e161414d814d961e07445b48643200d01ee587879100f62acc0e281d11aea0c7c803407ba42a1f1c43a807a81ef004c6e881ff0042000c0098791161e099407b8b871a1205340e88d3d076206cc5ce822f09d2321a0a6c5850de503de00181ff00422c3c13280130f2203dc0e281d1001e0c7c1a640f7800607fc5598d6123422c3c13286f28043004c0ff800301ee00846e88375055e288410b839d0bfe0adc4bd8a9b148903de0ff80130f22000c39280210c8237441ba82670c8e0abc5108a830d1e0e740a68593038a03dc5228a6d150e0cec39e85cf165e17dc402414d9532283428c87c70ea6295417680890f29051e15c839d203a17fa010c0131ba207fc0018375144206d418b4013800607fc0a38bb10bce24dc0108013029a2e1c6848227030e000c0ff8b87173a07ec5bc83530446003a0c3cb871a1228d45598151023e08c473a8e7d126240fc3cc8dc7030e0ab448e8e86844f051c00181ff176205345c385e7126e342400986870546089c16ecb9d0b0a167401184c9099e0d4c5bc41798b0a139c39e85a102f10b665c386870e4a145418788a507ae0b749054227800607fc0a38295054605345c385851a122ec4009821b17561a1c51a85e7126e00845598151023e08c473a8e971d0e3a0481f83ab09aa18a4468822713510ac62ce820e829b000c0ff81471762004c3438725063e2e740a687c512aa003a0a6ca3504aa2e4c5b4854d029901ee26c8b790f8a26a2009c00303fe051c5d88b0f064e09942f389370562004c5b4807b001d0ac658791a105b1051e00181ff04661944343826706ea051c531833f042e0d0452283970561051e00181ff04661944133837500420d04522839705f213bc1a18687028e40da17cc00303fe0dd417c8232868715ec2c3838b07de29520dac57d14e900862a181ff000606d411986870ca20cfc010897b056e003c2e786a3167e17bc44b82a31b2500860ff8003146a2e1c1a18b69173a161432886870a8616743f18ab300422de426781fb0546008a010c4e90a860d4c264843112ee00821a9ccff079e0f5c227896c83131614422818919b50d0e00181ff161e2e1c2c282d985b2003a19fc00303fe08cc32886870e4a0dd4133821714c60cfc5108341148a0e5c27e8a1f0262145c1eb83d90df6046c08f86db14aa101453a434192f60adc5438a7b0bdd0cfe32883178fbe2a1a0dac54303fe000c392855704661a1c18b8255067e0c7c2ab8b9316d2150c5ce814d8e7a168427585a51566)) (q (ReplayFast.packedGroup 6 0x1f6c19e87310ad602b41b5814500760d7415e84ae801b004483d80210266000c0ff8cc903ae2ecc3ed833d0e620d3c006851b0e9602a401480af0c1e15b420c80f705aa09ac1ae85b101ae43f43b589c50d2e2134125821d212a0a84122849d08160e1c1d1883a81ef003400885e7024102be3a5801120f604cc66487db04c20cf40ff87310006179c33680af04d60d7435c8de31b7214e43788fb9188a273c30e8d7a815f004402dc5e7064500a683d811b0fb60984392834d09be215461a8a87132e319a006c01120f600840998cc903fe2ecc3ed833d0e62000c2f3856b015a02a4014805b06ba02bc3a4800d06d6169c669862500763fac7008a7b0306064476a8f25044a0a92057ccc9015a15ac336822c80b7004466481ff015a15ac3ed82611766000c2f381451af21d244bd866d00b63dbc1cc83830b6502a666480ec805341ec664811b0fb6098450f834d0df6211461a402183fe004419e80030bce00848c387490456179c8c387491626190483d8bb3067a04dc3bd8109159e29940dd802906d6169c669828d1a2210d429f4029925641ec08384190f4d0086008907b176607fc00180210e2634f405480290d0e2a245f08afb186e1f8c63440a9802241ec5d980210e2634f419e85e70caa07fc00181bf00cf02b402d839b141a2b6c0bc8ae280b702b45228bc302f22f1a014c5e7067a195483d883f02361f6c130911f143e21d437d81bf107e02b44228a6315b6136460e402183fe004483d87db00060084135810704aa00fc0e291b7005100fe0ff80110fb60984001803f07362bec57185a10e7a259457c403f83fe00443ed826100062f845e3873d0b4225945ef40298fb609ac83d810704c20d3488f887504b1008600881ff0fb609845d9833d0006179c13e805b1af2269c129897b02b246dc88f8a1f206a21d42e683d7029e0dac3a48a8315ea1364627401183fe0044001897506ea24140148cb1128a1a3c4ba80831a7a263c1cb8267003a030c06080bf010200fc0104029800607fc008897506ea24140418d3d131e0e5c13389f500521a1c00e80c3018202fc0408083007f326411d87c9023611d472c8130805307fc008800313ea1a1c4ba80831a7a263c1cb8375120a099c00e8725124616240e3911f0262287c81b88a511b2046c37b86fb07ae03da010ccb1128a1a3c4ba80831a7a263c1cb8267003a248c0578589007e0082009c1770c3d00460ff80290006004c00882af0552191c5d587490bce24dc3928dd1161e1a3c03391410299019e8d08585018e2e1a014c0290022190400981ff0bce08ec0338761068a350c69e897b0762072c2b387710eea1e4455791871782082c3a481391b360db42bc842b033638b437c844880cf00a400181ff0022004c2f380a92062019c6e887910c8e1f844b88b5117b603b40a340a9802600a411d800303fe00442f380a91ba229940808acb072e099c3288c551bea1614273858b1822258408d885b0bda0842080cc0101b620ca054c00303fe004c008802903a219440ef800303fe1c942f389a718aa01bc39e8acb1bea161408085e9029100a602b8011002607fc2f3802900ce374400181ff0026004401485e703aa1c9466286ab107e14643a987570eb2191c3f0897101522d441758bda80cf1f848c34029800607fc0ea8011005237442f38abf16261c942c485170db62c4c2f38a65159e45243288c548053000c0ff81d50022004c2f3827b0052179c66282670e4a20fc28c84df0ea61d5c3ac885500ce2a7c560842715f1019e0338bc3166e0bac61a4067824a41b46c18ade8053000c0ff8029153e2b0457c82af057246dc2ff4029800607fc03385e7198a099c39285890a2e1b6c2f38cc50e4a169c6698293055e1f5c3e390f50f2a00a2054c64715e9019e13386410e4a179c53289a71626162428c85170eae1b6c6c1811b024a2b2c2b28d4d0526169c66980290152022c71c40118022004c0ff800300ce37443c88b0f04ca326c8d08ab31ac21bca033c0110f22004c64d8066818f08ec413806e80cf004400981ff000637440338057015f20fc0fd8267015e1a3c54f8b1d166e061c6c1880d10ca15c45a240af869a04c457c81251869019e02b81db004100fe098903502360a1a010d1b703f6099c1a685e70e4a33145ef8af918a616946334011800607fc0088bb100420b5400981730bce0df440a821b175600fc0eb8067170e1614057837f1a8625ec26080f90ace0bbc16c40af83fe000c00885e7002600845d8821b175600fc0338b87047602bc101804517261cf42d083210d0e0a8c16e40af9a32080c022406780ce031a01fc00303fe00445d8821b17561d243bd8003002207fc8d08bb115662da468188a503aa1a1c01f82a30de500fe36786a3001d0046010801103ae0b54009817303fe000c2f3823b015e1d841a28d4312f60ec42d382c90ace334c3b8877505de0bc41058139066a099c79d8f451e2238e433682130a5a1d2401f83c91e7902be00980210022026c11d81ff000602bc3b2868714e630dc5f080a10b2a2584133833b040e046c1ac81b3101a21942bf8c68815f004c0108011013607fc00180ed00260084008809b000607fc11d80af17c2099c1cb9035026242fc4e740af800607fc009823b015e0d541cb81d304362f6c0ca859d179d06560ff80031316) (q (ReplayFast.packedGroup 6 0x184062814f073a478c39485110f4a08cc1ba8327017223dc54140c587e21a643a581690abe0c6c2eb83a680c300048678ba5169a31cc4d3814d06ea04e41938d430239012e2b2848307e61a644248d4d0b22478c3bb916100c2012c24283ca802708f400980c501b646dc0eb806f1cb203342c2813081b70314009823d000205342df80cd00f63962062c013047a031406d8791193603340738da70d26199c3c88103161e2e4c07c8b790dda2aca081c0e7019a03441658da703f6040a068c5590cce176490291a90bb6201c35b849f01a20a34410410381ce146426f85150e0a1d5c42a88d901d61a7c5988b650f0a2cec60e8bf715c6098c09281f10b7241b2076c51511b22802075c6930cce1e4437586e9065e1964410862c819b1a4c333872d0f22136c8f183f10c2a367c3dc86e910fa1c6c38a870f01d603346d481ac81cf1a4c333914501ce423c30840db802603143c8823d0002433c5d28c4901b630ac2a28cc504bd036e0008c490b42031c66284fb0262000462e805709d6083c5ea40c580261e4411e8001029a088c10d86670b7e1a4c2d0807b1b4e02b406288530a2a053c34880db0f56040c5f78a5523122de206dc56b015a054408f8e9508ae07941388e7480f747942869145100e1c3c0b840138026036c11e807b01d904c60008aef00de30aa08ecb4d23220c74803410784c60fe2009c23d0cb6004a054cb0f0d162ec2009c23d0002041c054823d01b604646d391e30e92004c5d88b9301f22de42d081310895004e11e80db0232369c3a48013023a04c68a081d0823b478c0b985170a32144c28886d90ea63fec3d2811d13e227cc61b8c551bea3044273913f16ca43e47c983370996134414c411da3c6047459d8bf7064e133c36886a318a504768f1865d0bb61d2439e85a116ca1a7c3518def0c6e100c20b828f01a208fc1d68325023a098c17482b712f6246c50b9146823b2cac59b8545089504668f1865d0bb61d241f984830aca2d3c897904b02be1dcc3bc871f082e120425f9161089a12ec8a140a9800208f406d810702e604646d380a9161e2ec45c9837d17562e1c07c83270b42204c32586a523a22354273878b091a34d416f40a9966204c428b85130db23fec0548c79186e31546fa81490b422d9430b9146815314443d280a91676313c32580a68153145459885a123a22d446188ab704c6139c108812508e602a208cc48300ae07440ef8bb117262eac5ce8ab316d21a940dc4107a19e2e945a68c7318920e7439e85a105ee1a8c63840db847a083406d8585020e085c1ba8b86820f08f4000814d041a036c08391e32389041e000823d029a083406d8587044608cc0a7810706ea46845d58b7902320472083c0b915062d943258106841b08cc345814e81b7086c000814d01b602b46d382230b42145410691e30466112c1094223935229b2109cb7917de29542a48bf6841b2cc410682330c96293423940db843600040a683f304262eb411187490bb644bc8f18b4f0ee61de484d8807109a143c66985a70e3e036c1b5828f22c22b6449686bd097e08cc1598e050d8a37fa111c1df0466192c5d5421b88ce0742109c001029a0834897865d23c62d3c3b9909b083a334c2d38fdd1b6228f439e82e105ee153453d420d8466053c193820d17262eac35290a5129d0836394837514da4744541407d801e2c345c2807d0d4108165d18b8b1a162e7a0ffc49103fe1a2c3488df313aa274c6238c6b0a962f246b9904d209e0c543588dd916dd07fe2488723104a145444d8c470d6a310a0f1cde303c6161461b8b37183a30c45e18c3516ca42c466a41e39bc6196c28a851111b2182c59882f716ca29345048c55167633545e341df8cb61ca428a88d903b3378c50041cb86ee15820e3c005199a22e4433800106ee2d845558571172907161bb8b7e837f21ec1bb8b0c836b194c34280ee826b04d42ad85d680a301448b14195823e05441344183824a15c4833815c830304f44ab8b550dc105de1ba8b78829f2c3c1ba8a20829b2e941ba8a7c828f0c942b34037800200dc4174145908e413a09cc1d1073a350c5104131873a076459b41278cd2116a08ec6a5129e041e82991368203047409383511a92060438040f78e524742057c5fb01d101661e0845900b2035a054c5150a32325c3a98222814f0c9c42c40118e521692001c7270e522dfa000c00303fe004400087db04c200742f38027002a09f44f78d5b1106229434080a9003a1a8c36586cf134a0c9434e80a6815332c44fa40a39c5a0da201fc731067a1c845d9843920f500864b3836a800300442f387db0002016c01f802080b737448b6403f867a0dc2010c0010022179c3f3801100021e4483d87db001b259c1894001802207fc00187250bce000483e8573111e07140068b13230e1d243bd8acf19a6040c1078a64801b000c008834f000205cc1be881521fe41ec097907d03fe2ecc00687490af20084228877b007e15cc66985a708260b543a4907d107e1f6c130907b0e4a287c1a686f70ba60bdc884869f062a18fc03c82bf1b8a285c0cd8f6c80431d2402d400d83fe000c2f3866d0d72378c0514001802241ec5d987db067a07fc39880030bce008409981c5001a19048c3856d0052442c20c8f3f159e0a3401d828f01ae228c86f8000805341ec2b687491992) (ReplayFast.packedGroup 6 0x1cc020869b01b6033481386d70522097440080d38aea180a066c0d3045e1904066813f11b6088c6f1854d032625e450640db80e6034c045822f0a86170c4398ffb019a00140ec40d3827a46da066c08b0152170c82688731bc60702054c7350e7a088a045c84719a501ce078804180823744007404180e6033402b80010152031c0b480d101a6150c2a7810b18ba2f545d28aef011608bc020857081a7000406881c7174a31745ea818315dd03460e28c2a8153000464a90790f1e34cc0098543015203445ca40a98ffe02a2068c37514dd0336039800108d21aac063c82f029901ce00080730f1a031c32240c986ee0812063c0010b42001409e805706e602ae44d90ef0a961b0c82740738156433c000805700e502ae0008d4520f2150c21b8441087a158c2b4842d243a0544699801304aa02aa062c4c306ea28c205ccb8b06ea299a055c3730b4e436c61c8e8b1d2237247468503108a11e406f83b910a600e443a825b0b8502a6458907302b9029e3a5827e80fb16f42a28c2a80f7214c39f90cf174a276c4ec8c2b157616142a284e7020101ce6248aef17aa2afc2d28c5c80e3044c390406fa1ee30146248a5f18da133c2d091f080db02b40a8856b023e0a0a030cc4915de29f46398c6d09b220744a7404b8b1a12642008cd5031628da01bc3490281004e5bf837514b5003e00980050002003c3a580610a9e16140258791006e05a46a1806f092638ac33e81cb0156071a01bc00f00c21614009854f006e0ddc0da806c80c300dc00980011e0201bc0e2404b801e00dc009804b00c201be2af80c50bae005a030c0050ca6186c088868b1c560e74036404b80021e340e2854f015100de00987c5006e1d0c443801700c21dbc2c989c900aa201c48a400f802601cc025806f01fa004c039804b00de1d3c3c88173000a00040388ccd1172225c03d80cd01a21cd4075912b001e1a7c41285970baa19dc15b897b193612d203dcccd11821b9c45b885d1ff607144ad8b8b0e6a43bc2d0910309ce44fc258904f209a13b446f831501c6376424a407186ee004a037c791018e1594073827b01ea1a5426d83ef1a9a1e542c890f523722bb422683cb0c461bba025c04b0afa01cc0b9801306ee0602025c01300961d3c037800500e20ffc8f187351fe222dc7fd837700f61a2c03e407b96062c344a78b0880e3004c025874f00e605cc002807106ee333403d80a7170a06fc1a287dd1735029e00283270f3a003a03dcccd116e3fec5818b01124a249c586873921de168489f91030b461aa4827904d03ce0cc2038c74f168d012e009806f00e60014391804b0906046402b83ff096a145444d88a500f60ddc0878071171901ee1bb8b0280df01cc00980010f1a01ec2c2889300de071203dc001002601ec3458073014e1d3c0e280a9800201ec34580051c5633341bb8493068a1f745ca40a78002001403781611136191203dc377160d01ce0098005047a0004417813f199a22e4429807302221e4433385bf0d261564066807b002e3c042b5909b0b0a36ac06489c305a213240a24073827e001466688b71ff622fc3d287350ca60004417868b014e35c44128f0107e602a4039803c815347a42da9028814f194c09f8005199a230437388bf0f4a0004417839d00e200f48f1837b01a501ce676877303d101c634580a680c31d2c09a401380e20184009874b00e605a42af85d701520c6c71f40a9802601c403080730d5608f42af8d4303a205a400090cf174a2d348c88bd51856022c6c1880d0eae219428c8d6702d21e443a58695015202ae11d87090d2e18cc25140a9800230ac6a18bd515de15c462e408b8236049490681aa80e701c403080130e9608f4000814d029e01cc04580a916f202e43488b871a1228d46d38b9d09d216740c440a9829e483c054869106ea2952054c39d0e52145c36d80a914aa29d478f8455150d02a639485170d5a048c2a88d4b04c22d2a045c6930cce1e4426d83f10c2a1eac2298415037901ce396850d09de221c2ab9097100e40bc14040718af6004c11e80010b0a01cc0a680710e862e1a039c5850b12004c11e91b7026201bc0628e5880e305343a1920e80c308f400980610e9601c45878bb101520c9c0398b79099e022c6a181d1015604d46d3408b97622de42678b0f064e02a40458da7015602e614d81d081572314288864b0f4a2eac08186d081172de458783f30e86221c5fd877500ae2e740558109156624b45b481bb011612fc7114073847a2c3c009874b0f8a478c6d38bab0c961a9489b88a50a2a07444bd8c911b3501c611e801300c21ca405c838d01b604740b981691a86157c2eb81390a2e1464288860d0eae1e940a4815b047614740d5807300e204b43f7852102a9056e1318729021608bc0ad815f03e22bec19384cf03321b4432586a30fc231da0afcacd039e2ee20adcc3717de0ecc56d4149847a004c05c80db023a1ca40b98139071a350c28b860d0a321d5c2af816916ae270458e8149047614740d58071023601146c18b510552056a0a4c10b030e08bc0f5411d847a02e41c68729002601840a7839d04660dd419392110a2223143d2864b0da22a0c081c69f0d5d036e11e80b9071a1ca4009806107e6221c5fd8057023607ec0ed8519029e1d5c1318375051502e611e801300c20314106823d0026)))) (q (q (ReplayFast.packedGroup 6 0x31c011804e80bf1e3463940238b421a2426781470045013e602837716e1011e3228c48808708ec4b0812d023602742c2873d0b42115c42888531936217443a876b0ee2261c2e088cb036d010617387e48027001c0078001006e004c063823b104e461c064804118e611b40374041a30e03246248c6d18e6168403d8e0e80270004001874522ba351483c878f0a861d742b487870172004c062825f05c205e45164037801e00046a7809b018d00b634d83c10bba044a00fc69b21e1006e6488310800f003c6e8800680332a0c12b8a74800f003c020869b0032006c00c80070fc2010400c85db000e013c007869b0e5a05447308ced04ea0f9c01b4019805a001c3a5800f00821a6c00f801904da0d1c5388c9106d5007e01680070e96013c00780410d36007c16d804302d2042c2fc80730c660872021c041000e003c34d802d003e1d2c6cd82db08d6013c0238275008602cc85d80bb17d5010e00780410d3600b4003801f05b61d2c6cd808908d6013c023800f0d72001c020846b00ba013c021805f05ea0eb202fc04f02a2001c053874b1b360b6c0e6806c8087054402f8042811324c45ec82d301a5017602e8de280db0a744fc83771419017e1bd811e80bb0444352803c808f054434d801f002e047c6f186b91cfe0a5474140439b96064473d402d800e013c020872d001e478c1f880df011200b40b4855f10c200be0d88062805b1a6c1f891e301be022401c83a70e5a054401b84f507fa10442318057008600b4031802f0a7500b634d83f123c6037c0448039078210f45eb802c80870bd404c82ab075a0b6c1204037894e00c406b8dbb006d00e62ee80ea805f05bc2d6402d813e1a6c07e82db014e00c429083eb005a3ecc2978368805b118c10e401b84da3982003c04f0082001c82081030bb61d24007869b0cba33b428082d707ae03d40b2836c800f003c020869b000e0f9c2ee83a7008e006c17783ac803701b400780410d36001c017805d003e2084016897b039a013c62083e70bba0f04023810f074e006c07283b7024e040c6d381730002318c1d684d505ea1ae420785a701ce0f54227910f00861cd43a78ff11172230442988670dce10946d08039209e068402f8fea80731cd47f888b910ce169c563904f09a6017c7db80391c09017e3618bb508fe0fb2021c5a71bc6024c0214047801e001c02083e70d3600bc02e801f00da08fc2ee805f00ae0e9c1779119076e049c0b9804f05aa00041b4819f204a1ae416980cf008e169c0738ce501221d3c6f180cb01273edc7f3847b1cad017e41080d306d2318c26a819f204a103c259844480bb003c020869b000e0f9c2ee83a70782013c620806d00ba043c0b383b1075a1dd419682f5162d0176236800f00821a6c00383e70bba0e9c1e0802d005e006c072804f076e01b40938173000208bc11c80e300ba0bbc1798369020a067c812849b0b4e032c26487350e9e024a02ec041001e1a6c027806d02e6049c003802f005a006c1db83e70bba0f041d3822f0472038c1b4804f0002003c0368041024e001c1db83e7188211b434d85dd074e08e40b9802f005a006c1e0822f01c625ec0e680430e9e1cd42d380e5033e409404980dd09921dd4222840f01b5010e2d386b91bc6334c02e8fb71d363c3c7b98f59008603fc02f824707c1038e23680e502060004148803b22ca033c2d780cb0e6a1d3c071904c81bb0f2c264809281971ae46f18cd31f1e3edc70280dd0071001e027806d0082049c081800f000e03ec06541138d360f041df870f04ea0942087c7cb034d03ee0938da70d360064136902701be005c53886410d8e0b2443181d51bc6303c1808515064a22943678c11059a3152065c69b003e0da40b28031093e022613a8100803f324414880bb065a180a003c00f00820fc406f804f00da049c0818da70d36040413a84a70062007c0b283c106da0da4320873312ce32446428c8f19c200ec3ba897b0196033c18182fd075a05f42d78089045e001c22284c901261d3c6fa8a171bc6075433f8cb28127040c0358ff111821b9c2e4406b99a6093a003c22f02ca0da464882850c82264407d812702e6150c21e81a503c201ac22781b3000e2e0c0818093021e3fc445c85a10eb607b4570410f8b423152049d04d1bc62ec47388e9a800f040c049800714ee378c7f888c10dce0c22003cfa31fce3b4c7e28f870442148c2568329000d040e1b0883e8127134c2668093020641346f18fa88127024c081c5a1020619fc2638c17171a07bc56e410381de314a049d04d1bc63b740498f728203037c34d8bec81fb259c0e1409f8d36006413a809f21e103d6056856b0b4e0654002817a80db0104029804f015a01b40028111007a1a9410a40538cd23512027c00f0082014c44383f300ae037c02781db139203aa027c0df0d3609d402790f081d71d2c25387ad006103360b680a70c560a42039c3ab06d232440694053801e01048a6800f00ae01cc02080cd07e6037c02940e799a6038e1bb81f281bf1a6c2ef826d074d014e1f988ad0d36037c206838f0eea003402940df8e363a7421a40db84720872066c56500e7003c020914d001e01cc020869b07e603341e0871b00920d8c3ba83b0819b0fcc34d83b1075a1dd48b28369031e318c74e904306c501ce0078041229a24c481f800f04aa) (q (ReplayFast.packedGroup 6 0x1164648ff10dba00ac45c88bf112e1e941bd804a8037006c502819706d100be0178031801e008c006c791001900be01680190062000c0038023001e09bc139833d005e056400d804506d100be139838d1ade00ba022c30b140900c6001800704e600640078143006e05640184037867a006c1c840318006001c011800f003200b413b919f026e1d1c139838d005f169c66986b9006100b600780030046001c13b811b003209cc016802f006e04bc3a3800515a2015c0208df50efe2cb43a8868b00870c9c1cc8bca80832b4439a87231fe222e445d8853007a0aec281815d187625cc0fb8c3c807b35fc470403784ee09cc02487131b3e1cd40028d3d015a3fc445f802b0f4a1d8c3fc8a79226e0352017c02d000e003c001802304ee0064139802f025e1d1c41f85a719a6015c0ac86b90cb600c66f18db501d900be13b80490e26367c1398d3d0ad602b403386b91bc636b40f1402d800e0fc434c800f0006008c13b826f04e6050c18683c30b2210f424d805123720eb2015c37b046a055c41240238fb6000a00cc0070006003c3a280f1067a049c14b400fa0f6000a003c003000e15cc806907b023600040078dd1230e006424885bd1fe222e445b88531ff6013442985bd003f436c81489de803331b455d8c4918e6234c428400f80024034449907b0ae61f6c5d9916d1af225ec00c882901c2461c00784910b7a2c84412400f98da312463989a723a1001e001907b02361f6c000800f04d605fc00380ad0ad6007c02d882706661e8410f401fa30e4874030801322060dec533401386f6296a003c003001e374400080030fb641ec007825504d605fc19e82490e1a258c0098ac5230e19b400f80231b02001a011c0610e06169c08490db1e1a2f2479481dd070a2ae200fc93106160a441b44013876e09ac54284fb08da052c2c8854303f2169c08486b9230e19b403090db1f6a3fbc7868bc907ba316410c8315106205d41d4890d03762524575400f8fb641ec5d9833d0002195465a916d1af2353c0b8897b0e221c34414800f002600663c8831280272b144dc8006801f20a42c8908b03f2150c8c38061199a2304373819d001e1d8c0ff400f800e0dec31e4007a30e01843818e2a8007003c001801f0026001c3f08018800f007c00981690e96003c001869b0e5a001c2af831b0046037c1d3886104ea00ba011c55f08761472009c01f001e000c34d872d0026409c28080190bb610643578ced05ae016478b84c507ce36ca00cd0270d3600641df83c104ea00e200cc3f707ce033424f4013801e001c001801f0026008c32e8101005617f413a80df17f6199c320874b17ca00b416d80a71b3600c484984f507fa113c00c90b90a7500662a180370eea0194117805d0032172443b88bb199a00f200cc01900823c0478e83790251010611984cf02ed006600c8f011e3a0ddc0944037876208bc02e8037007b00640bb8367046500de088803d102e03ba016c00f000e000c00f801300461974080802b0bfa09d406f86670e5a0a44670803b00ba033c1678ce5199e0ff4018402b84ea037c5fd869b0e5a02842ca875d218e31147ff84d7085208dc0318b1709aa05b468b8153058e1f0410440238006199c32e800f0026007c3a5869b0e5a001c2fd860107ee108c21d83f107ce10cc04a84a7004601748e986b9059e1c840158c91058a0b6c18c85f88057003c0038003003e1974300802300560fdc1f383f30d3625ec17d802d0eea0eac03282290a6100b60018601001e1a6c00382ff0026199c32e805d08761ae4167848f0761008e34d81c3014e127a00fc00f00061a6c003801f0476008c2ed8ced0cba00dc16b4023800e007c001800f004600b201bc12d02ca382a016d0270d36159c32c84710059008e003801f001e000c011843b01be08ec64d856702021dd46b682f50146082a019ca771015008e3208013001e001c00f823b104e000c2418da70d36326c2b38775064a008c0d481af006e040401983f1093e1d3c6fa80f91cb201040fa8d3d15be378c6078d048083396410382ff03660adc1648c0f10322b7a01bc2ef05ea25ec3be40338006003c08083f1002e1ae46f18e03054e3d0a011c69b086e04048b282f506d2066c105401f8026003c001869b0e5a007c3a485db1cc233b432e914d05ae110c280856b015a0af4038401f801e004c001869b000e007c0198023006d00ce007801f0026000c0038033006f02b46d388270152095434d83ad006e028417a80170202088c72c8de3181e0f5c2d082f702c6074a01bc3b10eea0eb4103859b016100ce00f800f0006001c2c983f316ce1a6c1d6916505ea0da47368206803f003c12a801300061a6c003801f204e008c01981850f3243c2011c3f301d20f0200fc00f04aa000c01181850f3210ec06f801e8047003c00380030026008c019c56b015a0af434d872d03ae0b5401b83ab0402260404585a71c023a54729818d006500de056856b0116169c70082ad1f11008e0038237001e004c001869b0b2602bc1f98e9d01be022c06c804103fa0a941d5807506d1004e0298003800e000c007800120de031c11d81691a86157c1018045016d000e0098007001e000401b91df1ba2000c06380d10b0a011c03e873d0b42010c02f8023000a24dc2398a5f10a614541aa8aba8047000402380d10b0a) (ReplayFast.packedGroup 5 0x33b2009c003067a00143a5800d0fb60d7c02a80130ec2001c307851b08320a84090826b138a092c00c876b02661a5c1829095076e0914204883922f6122c121401980060014003833d06be1f6c02a812104d6043448c888c801b001c0028003001a176c01a87da801b00340018007000a0cf43ed873119ce09ac2db400d8006048400240078006001400680068027428c85d400d8fb60cf43a5876b0041001e0018007000a1f6c5d9826f007200d2003c0050e96000c19e87db20f6223c1b58c9112ce323c126916d075a1dcc15581fd05f90016003874900061f6c5d9907b001a04bc0028dd10e8e0c8a002c0031766001c83d800d025e15e43ed8749000a09bc32e849f087e104c6a08def051e1f640464005800641ec006857320fa046c00391df0002004c90e85bd000a015c00c8ee91872140a00cd21d182a2b4c6148bbd1eee0e6c0554013989230ac39e84e7157601f42d088511dca01e2006c00317661f6c003833d2152003402d87470ab217640b5400d800e000c19e907b21520a343ed803b051e003409983050826004c32e849f088e37ba009c0070e92000c19e907b21521cc4006856d23be332405687db0076046c000916d0ad600a44d082bd0c82023c39084e5003240b4009401995ca01da006c00700060cf483d90a9051a1d2400680490cba478c01f871709c6003e8e9800a801b000c0038749067a08ac00187db067a001c854828d00761d24000892b007e169c86d82c2800f00c4001800720fa1f6c19e907b026605c400680050e8a1ccc38787110236015466480ad1fe222fc3d2800f097a09cc137803700323734464801b15ae045c53c9136803723247f888bf0f4a22e442988250ad6006c15d837b14d629a43658a4880371ae453b909d1ee20e0c1bd8a38803304cc24f8ff1116e3fec45c889710a6046c2ca845f0d32025c2b590bb079610a41ea844f006605743df858502ba0aec61d91331879003e0068003000e41f43ed833d20f604cc0b88733000a33243a280ad1fe222dc7fd88b910a6046c000801f00990036003800320fa33243ed833d20f604cc0b88745015a00343c889670d2e1e5a006c003000e41f43ed833d20f604cc0b88745199215ac2d3806a800f003c011800d0086000c00c802f0e6a0014391802d001e008c003826f04c2046c139802b1586006c01e8c1b017a2cb41d988ec80370cf400d403d919238ac7f888bf0f4a22e444b885311761c8c01e86dd0dbe0ef4466846f0a0d00ae39a800504e600dc0d180ad0055010e0178005005a003c0018023000e09bc00c827302860fcc01b8735119201142a187d11476280c19c888b0085))) (q (ReplayFast.packedGroup 4 0x1a8c68a4011931e25d44de892300222732007c0050006030c06080bf016a34b463e8005001e001c00180c3017e02d40608d2d002a009c65882790a1a19940418d3d0d7e006464c8e3f047611d4387831b0cce005c7168012803319cc33d801d020600647158377194900664c78975137a248c4da81071289003e0018005000e1cb40418d3d0102003c00d80190043326411d8207234a1dd44c04019803a19cc0818019001a1184264801f01e61684827401f8a1627d200cc01d003203cc08a88251a2a0ddc6e090ee803300644f4401b818602fc2d7801d010e020404280691782231c006899901ce159400c80f3022a152c4128fd71ae63db43388d14803307544ba89bd01ee27d2007c00500a6001e001800112ba0ddc80689dc800b000c002872d0186030401280070bb64104007833d20f6197400c910b05c61af433c86930f22260200cc003000a001c820800f067a270c0018009000a000c820800f19ea030405f80b5199244bc8f282410255001e00380030186009405f80b5018234b419e87968027021c042813b13dd001e0018007001f003c1bd837711d5003e482837512e9003665380a50d0627aa003c053000b000400188f5004e00140bf837b13b90016000800311ea0dd44ae400380060014003800d111e004c3b691e3001e) (q (ReplayFast.packedGroup 3 0x46c0028573201a41f4001833d0002003400489c2801f001c83d811b000a15cc806907d00062284000888f001a33d400787910d260b0403f400f8ce6007465180410ce626f44da883f02b20842006c01d136e26ac4ee85832205001e0028007001e003400180110186030435e86ae801b000c0028007001e0034008c015004e32c4195400d800a001c001872d0102020c0108005000e003c8208003002219cc6d380831a7a00740818013199a22e48f1800d17fa38ac1c48b831a2a0c943ce401392ea26f4491801f039226d2008c003010634f4003801d010201a45e088c7001a004407987390b42152c4128d731706) (ReplayFast.packedGroup 0 0x18001010e002a000c007000a223c007800720f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36064 : (runProg 6 (evenMask 217) (s36064,get4 s36064 0) p36064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h63 h64 h84 h91 h94 h95 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36064 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z693,Z4742,Z693,Z693⟩,⟨Z1763,(R Z5739 u117 117),Z1763,Z1763⟩,⟨Z2602,Z6878,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,Z4895,Z915,Z915⟩,⟨Z1949,Z5910,Z1949,Z1949⟩,⟨(R u62 Z2777 62),Z7103,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4041,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),Z5198,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2157,Z6248,Z2157,Z2157⟩,⟨(R (R u57 Z2948 57) u61 61),Z7384,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z553,Z4403,Z553,Z553⟩,⟨Z1448,Z5377,Z1448,Z1448⟩,⟨(R u62 Z2356 62),Z6608,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u63 Z3230 63),Z7716,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z4782,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1846 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2643,Z6926,Z2643,Z2643⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨(R u20 Z980 20),Z4938,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1984 7),Z6016,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z7186,Z2826,Z2826⟩⟩,⟨⟨Z453,Z4115,Z453,Z453⟩,⟨(R u71 Z1174 71),(R Z5260 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6328,Z2198,Z2198⟩,⟨(R u121 Z2964 121),Z7477,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z581,Z4546,Z581,Z581⟩,⟨(R u62 Z1520 62),(R Z5404 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6680,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3328,(R Z7789 u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z806 u112 112),(R Z4822 u117 117),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u100 Z1864 100),(R Z5794 u109 109),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2666,Z6979,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z325 71),Z3863,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1047,Z4977,Z1047,Z1047⟩,⟨(R u71 Z2021 71),Z6086,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z7261 u95 95),Z2878,Z2878⟩⟩,⟨⟨Z481,Z4246,Z481,Z481⟩,⟨(R u121 Z1270 121),(R (R Z5288 u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6424,Z2241,Z2241⟩,⟨(R u121 Z3046 121),Z7562,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R Z4630 u109 109),Z620,Z620⟩,⟨(R u1 Z1678 1),Z5548,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6731,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3385,Z7824,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z4865,Z864,Z864⟩,⟨Z1897,(R Z5829 u109 109),Z1897,Z1897⟩,⟨(R u100 Z2698 100),Z7056,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z342 7),Z3976,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5026,Z1082,Z1082⟩,⟨(R u100 Z2075 100),Z6172,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2916,Z7294,Z2916,Z2916⟩⟩,⟨⟨(R Z518 u27 27),Z4295,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1339 u94 94),Z5334,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2278,Z6492,Z2278,Z2278⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7671,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z657,(R Z4696 u117 117),Z657,Z657⟩,⟨(R Z1735 u36 36),Z5584,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2547 121),Z6803,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3452,Z7843,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z703 u94 94),(R Z4747 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1789 u36 36),Z5744,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2610,Z6888,Z2610,Z2610⟩⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,⟨(R Z943 u27 27),Z4901,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,Z5942,Z1954,Z1954⟩,⟨(R u62 Z2786 62),(R Z7140 u95 95),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4055,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5203,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2167,Z6268,Z2167,Z2167⟩,⟨(R u121 Z2952 121),Z7392,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4412,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1461,(R Z5382 u109 109),Z1461,Z1461⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6636,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7727,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z742 71),Z4790,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1850 100),Z5776,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2649,Z6934,Z2649,Z2649⟩⟩,⟨⟨Z297,Z3829,Z297,Z297⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z4944 u109 109),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1992 7),Z6032,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2834 63),Z7200,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z461,Z4192,Z461,Z461⟩,⟨(R u20 Z1201 20),Z5265,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2219,Z6348,Z2219,Z2219⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7486,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z594,(R Z4560 u109 109),Z594,Z594⟩,⟨(R (R Z1574 u27 27) u32 32),Z5409,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6692,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3341,(R Z7795 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z828 1),Z4850,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1868 100),Z5805,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2671,Z7022,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z329 71),Z3874,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1054,(R Z5008 u117 117),Z1054,Z1054⟩,⟨Z2030,Z6108,Z2030,Z2030⟩,⟨Z2888,Z7276,Z2888,Z2888⟩⟩,⟨⟨Z485,Z4270,Z485,Z485⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5299 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2246,Z6440,Z2246,Z2246⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7571,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z628,(R Z4640 u109 109),Z628,Z628⟩,⟨(R u65 Z1695 65),(R Z5561 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6745,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3412,Z7828,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z4872 u117 117),Z882,Z882⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5835 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u100 Z2706 100),Z7066,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z362 71),Z3987,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1098,(R Z5034 u109 109),Z1098,Z1098⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2925,Z7303,Z2925,Z2925⟩⟩,⟨⟨(R u91 Z529 91),(R Z4299 u117 117),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),Z5338,(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R (R u91 Z1388 91) u92 92) u95 95)⟩,⟨(R u100 Z2288 100),Z6516,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7676,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z674,Z4704,Z674,Z674⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨Z2563,Z6812,Z2563,Z2563⟩,⟨Z3469,Z7849,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z4770,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1793 100),Z5750,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2619,Z6897,Z2619,Z2619⟩⟩,⟨⟨Z270,Z3789,Z270,Z270⟩,⟨(R Z966 u84 84),Z4927,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,Z5976,Z1971,Z1971⟩,⟨(R u62 Z2792 62),Z7164,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4080,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z5224,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6284,Z2183,Z2183⟩,⟨(R u121 Z2956 121),Z7408,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4516,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5387,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u126 Z2391 126),Z6652,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7771 u95 95),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u48 Z771 48),(R Z4795 u117 117),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u100 Z1855 100),Z5781,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2658,Z6943,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z3835,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z989 20),Z4949,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1997 7),Z6048,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2842 63),Z7237,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z470,Z4216,Z470,Z470⟩,⟨(R u96 Z1222 96),Z5271,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2226,Z6376,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7499,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z598 u92 92),Z4580,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),Z5415,(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6701,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3355,Z7812,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R Z4855 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z5811 u117 117),Z1873,Z1873⟩,⟨(R u20 Z2679 20),Z7030,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z333 71),Z3878,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1074 u117 117),(R Z5013 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u48 Z2045 48),Z6128,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2902 u64 64),Z7285,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z489,Z4276,Z489,Z489⟩,⟨(R u28 Z1291 28),Z5305,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u48 Z2255 48),(R Z6460 u95 95),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u28 Z3091 28),Z7586,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4680 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1703 65),(R Z5573 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z6764,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3425,Z7832,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3756,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z907,(R (R Z4879 u109 109) u117 117),Z907,Z907⟩,⟨Z1926,(R Z5858 u117 117),Z1926,Z1926⟩,⟨Z2735,Z7076,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),Z4012,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,(R Z5047 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2929,Z7309,Z2929,Z2929⟩⟩,⟨⟨Z541,Z4304,Z541,Z541⟩,⟨(R (R (R u91 Z1392 91) u92 92) u95 95),Z5367,(R (R (R u91 Z1392 91) u92 92) u95 95),(R (R (R u91 Z1392 91) u92 92) u95 95)⟩,⟨Z2313,(R Z6572 u95 95),Z2313,Z2313⟩,⟨(R u126 Z3200 126),Z7684,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z678,Z4721,Z678,Z678⟩,⟨(R u100 Z1750 100),(R Z5717 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2579,Z6818,Z2579,Z2579⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),(R Z4776 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1799 100),(R Z5757 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2630,Z6919,Z2630,Z2630⟩⟩,⟨⟨Z289,Z3805,Z289,Z289⟩,⟨(R u28 (R u20 Z975 20) 28),Z4932,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1975,Z6004,Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z7169,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z436,Z4103,Z436,Z436⟩,⟨(R u71 Z1161 71),(R Z5231 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,Z6304,Z2188,Z2188⟩,⟨(R u121 Z2960 121),Z7465,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z574,Z4536,Z574,Z574⟩,⟨(R u62 Z1509 62),(R (R Z5393 u109 109) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3322,(R Z7783 u95 95),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z790 96),Z4816,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1859 100),(R Z5790 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2662,Z6956,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z320 71),Z3859,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z4973,Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z6068 u95 95),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7245,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z477,Z4236,Z477,Z477⟩,⟨(R Z1231 u84 84),Z5279,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2237,Z6404,Z2237,Z2237⟩,⟨(R u57 Z3021 57),(R Z7535 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z606,Z4603,Z606,Z606⟩,⟨(R u1 Z1663 1),Z5540,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2461 48),Z6712,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3376,Z7817,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R Z4860 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R (R Z5824 u109 109) u117 117),Z1888,Z1888⟩,⟨Z2693,Z7036,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z338 7),Z3882,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1078,Z5018,Z1078,Z1078⟩,⟨(R u100 Z2062 100),Z6152,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2910,Z7289,Z2910,Z2910⟩⟩,⟨⟨Z493,(R Z4284 u109 109),Z493,Z493⟩,⟨Z1313,Z5329,Z1313,Z1313⟩,⟨Z2271,Z6476,Z2271,Z2271⟩,⟨(R Z3119 u92 92),Z7631,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z653,Z4685,Z653,Z653⟩,⟨Z1729,Z5578,Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z6793,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3443,Z7838,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3761,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z911 u84 84),(R Z4890 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1936,Z5866,Z1936,Z1936⟩,⟨(R Z2743 u61 61),Z7080,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4034 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),(R Z5052 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2131 u109 109),Z6232,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2940 57),(R Z7367 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4384,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1410 28),Z5371,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2320 u61 61),(R Z6588 u95 95),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3207 126),(R Z7704 u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,Z4735,Z683,Z683⟩,⟨Z1755,(R Z5727 u109 109),Z1755,Z1755⟩,⟨Z2586,Z6835,Z2586,Z2586⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z699 u94 94),(R Z4743 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨Z2605,Z6880,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z916 u84 84),Z4896,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1950,(R Z5918 u95 95),Z1950,Z1950⟩,⟨(R u62 Z2780 62),Z7106,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4043,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1129,Z5199,Z1129,Z1129⟩,⟨Z2159,Z6252,Z2159,Z2159⟩,⟨(R u121 Z2949 121),Z7385,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4404,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1449,(R Z5378 u117 117),Z1449,Z1449⟩,⟨(R u62 Z2358 62),Z6620,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u63 Z3231 63),Z7721,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),Z4785,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1847 100),(R Z5766 u109 109),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2645,Z6927,Z2645,Z2645⟩⟩,⟨⟨Z294,Z3826,Z294,Z294⟩,⟨(R u28 (R u20 Z981 20) 28),Z4941,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u7 Z1986 7),Z6020,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2827 63),Z7197,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z456,Z4116,Z456,Z456⟩,⟨(R Z1177 u95 95),Z5262,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2207,Z6332,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7481,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z583,Z4547,Z583,Z583⟩,⟨(R Z1521 u32 32),Z5405,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6684,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3333,(R Z7790 u95 95),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z4823,Z811,Z811⟩,⟨(R u100 Z1865 100),Z5802,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2667,Z6988,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z326 71),Z3866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1049,Z5002,Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6092,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2881,(R Z7262 u95 95),Z2881,Z2881⟩⟩,⟨⟨Z482,Z4247,Z482,Z482⟩,⟨(R u121 Z1271 121),(R Z5289 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨(R u121 Z3047 121),Z7563,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,(R Z4631 u109 109),Z621,Z621⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6732,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3386,Z7825,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z875 20),Z4866,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1898,(R Z5830 u109 109),Z1898,Z1898⟩,⟨(R u100 Z2700 100),Z7061,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z343 7),Z3984,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1084,Z5027,Z1084,Z1084⟩,⟨(R Z2080 u112 112),Z6176,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2917,Z7295,Z2917,Z2917⟩⟩,⟨⟨(R Z519 u27 27),Z4296,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5335,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2282 100),(R Z6500 u95 95),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 Z3191 62),Z7672,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z660,Z4699,Z660,Z660⟩,⟨(R u100 Z1739 100),Z5708,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2548 121),Z6804,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,Z7844,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z704 u94 94),Z4748,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1790 u36 36),Z5745,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2611,Z6889,Z2611,Z2611⟩⟩,⟨⟨Z267,Z3783,Z267,Z267⟩,⟨(R u91 Z954 91),Z4921,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z7149,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4056,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R Z5204 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2169,Z6272,Z2169,Z2169⟩,⟨(R u121 Z2953 121),Z7393,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z559,Z4413,Z559,Z559⟩,⟨Z1464,Z5384,Z1464,Z1464⟩,⟨(R u62 Z2365 62),Z6644,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7728,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),(R Z4791 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1851 100),Z5777,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2652,Z6939,Z2652,Z2652⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨(R u20 Z986 20),Z4946,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1993 7),Z6036,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2836 63),Z7233,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z462,Z4200,Z462,Z462⟩,⟨(R Z1206 u32 32),Z5266,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2220,Z6352,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7488,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),Z4568,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1652 96),Z5410,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6696,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3351,Z7805,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z830 1),(R Z4851 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1869 100),(R Z5807 u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u20 Z2673 20),Z7024,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,Z5009,Z1060,Z1060⟩,⟨(R u48 Z2032 48),Z6112,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2897,Z7281,Z2897,Z2897⟩⟩,⟨⟨Z486,Z4272,Z486,Z486⟩,⟨(R u121 Z1279 121),Z5300,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2248 48),Z6444,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7576,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z631,(R Z4642 u109 109),Z631,Z631⟩,⟨(R u65 Z1698 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6747,Z2507,Z2507⟩,⟨Z3413,Z7829,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨Z895,Z4873,Z895,Z895⟩,⟨(R (R Z1923 u109 109) u117 117),Z5854,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u100 Z2709 100),Z7069,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z363 71),Z3988,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1101,(R Z5043 u117 117),Z1101,Z1101⟩,⟨(R u57 Z2095 57),Z6192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2926,Z7304,Z2926,Z2926⟩⟩,⟨⟨(R u91 Z531 91),(R Z4300 u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u95 95),Z5363,(R (R (R u91 Z1389 91) u92 92) u95 95),(R (R (R u91 Z1389 91) u92 92) u95 95)⟩,⟨(R Z2291 u112 112),Z6524,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨(R u126 Z3195 126),Z7680,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z675,(R Z4712 u117 117),Z675,Z675⟩,⟨Z1744,(R Z5713 u117 117),Z1744,Z1744⟩,⟨Z2570,Z6814,Z2570,Z2570⟩,⟨Z3470,Z7850,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),Z4773,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1794 100),(R Z5753 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2620,Z6915,Z2620,Z2620⟩⟩,⟨⟨Z271,Z3797,Z271,Z271⟩,⟨(R u20 Z971 20),Z4928,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1972,Z5984,Z1972,Z1972⟩,⟨(R u126 Z2809 126),Z7165,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4084,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z5225,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z6288,Z2185,Z2185⟩,⟨(R u121 Z2957 121),Z7442,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4524 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5388,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u126 Z2393 126),Z6656,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,(R Z7772 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z779 u32 32),Z4796,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1856 100),(R Z5783 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2659,Z6944,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),Z3837,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4950,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u71 Z2007 71),Z6052,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2848,(R Z7239 u95 95),Z2848,Z2848⟩⟩,⟨⟨Z472,(R Z4224 u109 109),Z472,Z472⟩,⟨(R u96 Z1223 96),(R Z5273 u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2228,Z6380,Z2228,Z2228⟩,⟨Z3018,Z7508,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),(R Z5534 u109 109),(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨(R u48 Z2455 48),Z6704,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3372,Z7814,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),Z4856,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,(R Z5812 u117 117),Z1876,Z1876⟩,⟨(R u20 Z2681 20),Z7031,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨(R Z1075 u117 117),Z5015,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u48 Z2050 48),(R Z6136 u95 95),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2904 u64 64),Z7286,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z490,Z4280,Z490,Z490⟩,⟨(R u28 Z1299 28),(R Z5307 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2258,Z6464,Z2258,Z2258⟩,⟨(R Z3092 u64 64),Z7621,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z650 u109 109),Z4681,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1704 65),Z5574,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),Z6765,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3427,Z7834,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3758,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z908,(R Z4880 u109 109),Z908,Z908⟩,⟨Z1927,Z5860,Z1927,Z1927⟩,⟨Z2738,Z7077,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),(R Z4020 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1108,Z5048,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6216,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2930,Z7340,Z2930,Z2930⟩⟩,⟨⟨Z546,Z4306,Z546,Z546⟩,⟨(R (R u91 Z1393 91) u95 95),Z5368,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2316 u61 61),(R Z6576 u95 95),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3201 126),Z7686,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z679,Z4723,Z679,Z679⟩,⟨(R u100 Z1752 100),(R Z5721 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2581,Z6822,Z2581,Z2581⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4778,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1802,Z5758,Z1802,Z1802⟩,⟨Z2632,Z6920,Z2632,Z2632⟩⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨(R u20 Z976 20),(R Z4933 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1976,Z6008,Z1976,Z1976⟩,⟨(R u126 Z2816 126),Z7171,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,(R Z4108 u117 117),Z440,Z440⟩,⟨(R u71 Z1165 71),Z5232,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6308,Z2189,Z2189⟩,⟨(R u121 Z2961 121),Z7472,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z576,(R Z4540 u117 117),Z576,Z576⟩,⟨(R u62 Z1510 62),(R Z5394 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u48 Z2402 48),Z6668,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R Z7785 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z796 96),Z4817,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1860 100),(R Z5791 u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2663,Z6957,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z321 71),Z3860,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1038,Z4974,Z1038,Z1038⟩,⟨(R u71 Z2016 71),Z6076,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7246,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z478,(R Z4240 u117 117),Z478,Z478⟩,⟨(R u57 Z1242 57),Z5283,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6408,Z2238,Z2238⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7536 u95 95),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z609,Z4604,Z609,Z609⟩,⟨(R u1 Z1666 1),Z5542,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 Z2463 48),Z6713,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3380,Z7821,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z4862,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5825 u109 109),Z1893,Z1893⟩,⟨Z2694,Z7049,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z339 7),Z3883,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨(R u100 Z2068 100),Z6160,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2911,Z7290,Z2911,Z2911⟩⟩,⟨⟨(R Z514 u27 27),Z4291,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1322,Z5330,Z1322,Z1322⟩,⟨Z2272,Z6480,Z2272,Z2272⟩,⟨(R Z3120 u92 92),Z7632,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z654,Z4687,Z654,Z654⟩,⟨Z1732,Z5579,Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6794,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3445,Z7839,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z912 u84 84),Z4891,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1937,(R Z5869 u117 117),Z1937,Z1937⟩,⟨(R Z2744 u61 61),Z7081,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z387,(R Z4035 u117 117),Z387,Z387⟩,⟨(R Z1124 u94 94),Z5054,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z6236,Z2136,Z2136⟩,⟨(R u57 Z2945 57),Z7379,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z550,(R Z4390 u109 109),Z550,Z550⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5373,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2348,(R Z6592 u95 95),Z2348,Z2348⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7709,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z685,Z4737,Z685,Z685⟩,⟨Z1756,(R (R Z5728 u109 109) u117 117),Z1756,Z1756⟩,⟨Z2589,Z6837,Z2589,Z2589⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3530,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z701 u94 94),Z4745,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1787 u36 36),Z5741,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2607,Z6882,Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,(R Z4898 u117 117),Z917,Z917⟩,⟨Z1951,Z5926,Z1951,Z1951⟩,⟨(R u62 Z2781 62),Z7115,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4044,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),(R Z5200 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,(R Z6260 u95 95),Z2161,Z2161⟩,⟨(R u121 Z2950 121),Z7389,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z555,(R Z4406 u117 117),Z555,Z555⟩,⟨Z1450,Z5379,Z1450,Z1450⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6628,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7725,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),Z4788,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1848 100),Z5774,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2646,Z6928,Z2646,Z2646⟩⟩,⟨⟨Z295,Z3827,Z295,Z295⟩,⟨(R u20 Z982 20),Z4942,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1987 7),Z6024,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2830 63),Z7198,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z459,Z4189,Z459,Z459⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨Z2210,Z6340,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7483,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z585,Z4548,Z585,Z585⟩,⟨(R u63 Z1568 63),Z5406,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2413 63),Z6688,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3335,(R Z7792 u95 95),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z4824,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1866 100),(R Z5803 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2668,Z6991,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1050,Z5006,Z1050,Z1050⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2884,(R Z7264 u95 95),Z2884,Z2884⟩⟩,⟨⟨Z483,Z4248,Z483,Z483⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5290 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u48 Z2243 48),Z6432,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7564,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z623,(R Z4632 u109 109),Z623,Z623⟩,⟨(R u65 Z1692 65),(R Z5551 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6733,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3388,Z7826,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z877 20),(R Z4868 u109 109),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1920 u117 117),(R (R Z5832 u109 109) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2703,Z7062,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z344 7),Z3985,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1087,(R Z5030 u109 109),Z1087,Z1087⟩,⟨Z2083,Z6180,Z2083,Z2083⟩,⟨Z2921,Z7300,Z2921,Z2921⟩⟩,⟨⟨(R u91 Z522 91),(R Z4297 u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1381 91),(R Z5336 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u100 Z2283 100),Z6508,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u62 Z3192 62),Z7674,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z663,Z4700,Z663,Z663⟩,⟨(R u100 Z1740 100),(R Z5709 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2556 u117 117),Z6806,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3456,Z7845,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z705,Z4749,Z705,Z705⟩,⟨Z1791,(R Z5747 u117 117),Z1791,Z1791⟩,⟨Z2612,Z6894,Z2612,Z2612⟩⟩,⟨⟨Z268,Z3784,Z268,Z268⟩,⟨(R u91 Z958 91),Z4923,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,Z5964,Z1963,Z1963⟩,⟨(R u62 Z2789 62),Z7155,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4060,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5205,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z6276,Z2171,Z2171⟩,⟨(R u121 Z2954 121),Z7395,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4415,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1472 u61 61),Z5385,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2367 62),Z6645,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3301 126),Z7729,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z754 u95 95),Z4793,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u100 Z1852 100),(R Z5779 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2655,Z6940,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z3831,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z4947,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u7 Z1995 7),Z6040,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2839 63),Z7234,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z467,Z4210,Z467,Z467⟩,⟨(R u96 Z1210 96),Z5268,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2222,Z6356,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7490,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4571,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),(R Z5412 u117 117),(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6697,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3352,Z7809,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),Z4853,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1870 100),Z5808,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u20 Z2675 20),Z7028,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z331 71),Z3876,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u117 117),Z5010,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2038 48),Z6120,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2899 u64 64),Z7283,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z487,Z4273,Z487,Z487⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2249 48),Z6448,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3071,Z7577,Z3071,Z3071⟩⟩,⟨⟨Z646,(R Z4644 u109 109),Z646,Z646⟩,⟨(R u65 Z1700 65),(R Z5563 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6760,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3422,Z7830,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3739,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z897,Z4874,Z897,Z897⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨(R Z2714 u84 84),Z7070,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z364 71),Z3996,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1102,Z5044,Z1102,Z1102⟩,⟨(R u57 Z2099 57),(R Z6200 u95 95),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2927,Z7305,Z2927,Z2927⟩⟩,⟨⟨(R u91 Z535 91),Z4301,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u95 95),Z5364,(R (R (R u91 Z1390 91) u92 92) u95 95),(R (R (R u91 Z1390 91) u92 92) u95 95)⟩,⟨Z2304,Z6528,Z2304,Z2304⟩,⟨(R u126 Z3197 126),Z7682,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z676,(R Z4714 u117 117),Z676,Z676⟩,⟨Z1746,Z5714,Z1746,Z1746⟩,⟨Z2572,Z6816,Z2572,Z2572⟩,⟨Z3471,Z7851,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),Z4774,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1796 100),Z5755,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2623,Z6917,Z2623,Z2623⟩⟩,⟨⟨Z287,Z3801,Z287,Z287⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4929 u109 109),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨(R u126 Z2812 126),Z7167,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4092 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),Z5229,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,Z6292,Z2186,Z2186⟩,⟨(R u121 Z2958 121),Z7463,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4532,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1498 u94 94),(R Z5391 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),Z6660,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R Z7777 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z785,Z4797,Z785,Z785⟩,⟨(R u100 Z1857 100),(R Z5784 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2660,Z6947,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),Z3854,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z993 20),Z4968,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u71 Z2010 71),Z6056,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2857,Z7243,Z2857,Z2857⟩⟩,⟨⟨Z473,Z4232,Z473,Z473⟩,⟨Z1224,Z5274,Z1224,Z1224⟩,⟨Z2233,Z6392,Z2233,Z2233⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7518,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z602,Z4584,Z602,Z602⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5537,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u48 Z2456 48),Z6705,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3373,Z7815,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),Z4857,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z5814,Z1879,Z1879⟩,⟨(R u20 Z2684 20),Z7032,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z335 7),Z3880,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨(R Z2053 u36 36),Z6144,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2907,Z7287,Z2907,Z2907⟩⟩,⟨⟨Z491,(R Z4282 u109 109),Z491,Z491⟩,⟨(R u28 Z1300 28),(R Z5308 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u48 Z2261 48),Z6468,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3114,Z7627,Z3114,Z3114⟩⟩,⟨⟨(R Z651 u109 109),Z4683,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1706,Z5575,Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6776,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3430,Z7835,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3759,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z909,(R Z4881 u109 109),Z909,Z909⟩,⟨Z1928,(R Z5863 u117 117),Z1928,Z1928⟩,⟨(R Z2740 u61 61),Z7078,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4028,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z5049,Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z6224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2935 57),Z7341,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z547,Z4308,Z547,Z547⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5369 u117 117),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R Z2318 u61 61),(R Z6580 u95 95),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3202 126),(R Z7701 u95 95),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z680,Z4724,Z680,Z680⟩,⟨(R u100 Z1753 100),Z5722,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2582,Z6823,Z2582,Z2582⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3599,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),(R Z4780 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1817,Z5759,Z1817,Z1817⟩,⟨Z2634,Z6921,Z2634,Z2634⟩⟩,⟨⟨Z291,Z3808,Z291,Z291⟩,⟨(R u28 (R u20 Z978 20) 28),Z4934,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1977,Z6012,Z1977,Z1977⟩,⟨(R u126 Z2818 126),(R Z7179 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z450,Z4112,Z450,Z450⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z6316 u95 95),Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z7475,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z577,Z4544,Z577,Z577⟩,⟨(R u62 Z1518 62),(R Z5395 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6672,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3326,(R Z7787 u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z798 96),(R Z4818 u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1861 100),(R (R Z5792 u109 109) u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2664,Z6976,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z322 71),Z3861,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,(R Z4975 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z6080,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7247,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z479,Z4244,Z479,Z479⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5286 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2239,(R Z6416 u95 95),Z2239,Z2239⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7543,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z615,Z4616,Z615,Z615⟩,⟨(R u1 Z1672 1),Z5545,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2465 48),Z6715,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3382,Z7822,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),Z4863,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5826 u109 109),Z1894,Z1894⟩,⟨(R u100 Z2695 100),Z7051,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z340 7),Z3884,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1080,Z5024,Z1080,Z1080⟩,⟨(R u100 Z2069 100),Z6164,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2913,Z7291,Z2913,Z2913⟩⟩,⟨⟨Z515,Z4292,Z515,Z515⟩,⟨(R (R Z1336 u92 92) u94 94),Z5331,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2276 100),Z6484,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3121 u92 92),Z7639,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z655,Z4688,Z655,Z655⟩,⟨(R Z1733 u36 36),(R Z5581 u117 117),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2541 121),(R Z6797 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3447,Z7840,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z913 u84 84),Z4892,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1945,Z5878,Z1945,Z1945⟩,⟨Z2772,Z7091,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),(R Z4036 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),Z5194,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,Z6240,Z2145,Z2145⟩,⟨(R u57 Z2946 57),Z7381,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,(R Z4392 u109 109),Z551,Z551⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R Z5374 u109 109),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6596 u95 95),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨(R u63 Z3228 63),Z7714,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z689,Z4740,Z689,Z689⟩,⟨Z1757,(R Z5729 u109 109),Z1757,Z1757⟩,⟨Z2590,Z6872,Z2590,Z2590⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z702 u94 94),Z4746,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1788 u36 36),(R Z5743 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2608,Z6883,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z921 20),(R Z4899 u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1952,Z5934,Z1952,Z1952⟩,⟨(R u62 Z2783 62),Z7124,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4053,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5202,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,Z6264,Z2162,Z2162⟩,⟨(R u121 Z2951 121),Z7390,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4408 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1455,Z5380,Z1455,Z1455⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6632,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7726,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z740 71),Z4789,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1849 100),(R Z5775 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2648,Z6933,Z2648,Z2648⟩⟩,⟨⟨Z296,Z3828,Z296,Z296⟩,⟨(R u28 (R u20 Z984 20) 28),Z4943,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1990 7),Z6028,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2833 63),Z7199,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z460,Z4191,Z460,Z460⟩,⟨(R u20 Z1195 20),(R Z5264 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2212,Z6344,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7484,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z593 u92 92),Z4556,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u63 Z1569 63),(R Z5408 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6690,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3337,(R Z7793 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z4849,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1867 100),Z5804,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u20 Z2670 20),Z7020,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z328 71),Z3873,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,Z5007,Z1051,Z1051⟩,⟨Z2024,Z6104,Z2024,Z2024⟩,⟨Z2885,Z7274,Z2885,Z2885⟩⟩,⟨⟨Z484,Z4260,Z484,Z484⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5298,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2245,Z6436,Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z7565,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z625,(R (R Z4636 u109 109) u117 117),Z625,Z625⟩,⟨(R u65 Z1694 65),Z5557,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6744,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3390,Z7827,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z879 20),Z4870,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5833 u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u100 Z2704 100),Z7064,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z361 71),Z3986,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,(R (R Z5032 u109 109) u117 117),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6184,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2923,Z7301,Z2923,Z2923⟩⟩,⟨⟨(R u91 Z525 91),(R Z4298 u117 117),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1387 91),Z5337,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2284,Z6512,Z2284,Z2284⟩,⟨(R u62 Z3193 62),Z7675,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z664,Z4703,Z664,Z664⟩,⟨(R u100 Z1741 100),Z5711,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,Z6807,Z2560,Z2560⟩,⟨Z3458,Z7847,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),Z4768,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1792 100),(R Z5748 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2613,Z6895,Z2613,Z2613⟩⟩,⟨⟨Z269,Z3787,Z269,Z269⟩,⟨(R u91 Z961 91),Z4926,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1969,Z5968,Z1969,Z1969⟩,⟨(R u62 Z2790 62),Z7156,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4068,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z5206,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z6280,Z2180,Z2180⟩,⟨(R u121 Z2955 121),Z7396,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4416,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5386 u117 117),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u62 Z2368 62),Z6648,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7731,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z758,Z4794,Z758,Z758⟩,⟨(R u100 Z1854 100),Z5780,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2657,Z6942,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z3833,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z4948 u117 117),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u7 Z1996 7),Z6044,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2840 63),Z7236,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z469,Z4212,Z469,Z469⟩,⟨(R u96 Z1217 96),(R Z5269 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2224,(R Z6368 u95 95),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7497,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4576 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R Z5413 u117 117),(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6700,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3353,Z7811,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),Z4854,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨Z2677,Z7029,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),Z3877,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u117 117),Z5012,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u48 Z2044 48),Z6124,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2900 u64 64),Z7284,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z488,Z4274,Z488,Z488⟩,⟨Z1288,Z5304,Z1288,Z1288⟩,⟨(R u48 Z2254 48),Z6452,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u28 Z3081 28),Z7584,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z647 u109 109),Z4675,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1701 65),(R Z5564 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z6762,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3424,Z7831,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3741,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z899,(R Z4877 u109 109),Z899,Z899⟩,⟨Z1925,(R Z5857 u117 117),Z1925,Z1925⟩,⟨Z2729,Z7075,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z365 71),Z4008,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,Z5045,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6208,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2928,Z7308,Z2928,Z2928⟩⟩,⟨⟨(R u91 Z538 91),Z4303,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5365 u109 109),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2310,Z6532,Z2310,Z2310⟩,⟨(R u126 Z3198 126),Z7683,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z677,(R Z4716 u117 117),Z677,Z677⟩,⟨(R u100 Z1749 100),Z5715,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2576,Z6817,Z2576,Z2576⟩,⟨Z3472,Z7852,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z4775,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1797 100),Z5756,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2625,Z6918,Z2625,Z2625⟩⟩,⟨⟨Z288,Z3803,Z288,Z288⟩,⟨(R u20 Z973 20),Z4931,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1974,(R Z5996 u95 95),Z1974,Z1974⟩,⟨(R u126 Z2813 126),Z7168,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4100,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5230,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,Z6300,Z2187,Z2187⟩,⟨(R u121 Z2959 121),Z7464,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z573,Z4535,Z573,Z573⟩,⟨(R u62 Z1507 62),(R Z5392 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6661,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3321,(R Z7780 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z787 96),Z4815,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1858 100),Z5786,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2661,Z6955,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z319 71),Z3858,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,Z4969,Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6060,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2858,Z7244,Z2858,Z2858⟩⟩,⟨⟨Z476,Z4235,Z476,Z476⟩,⟨(R u96 Z1228 96),Z5275,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2236,Z6400,Z2236,Z2236⟩,⟨(R u57 Z3020 57),Z7520,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z605,Z4600,Z605,Z605⟩,⟨Z1659,(R Z5538 u117 117),Z1659,Z1659⟩,⟨(R u48 Z2459 48),Z6708,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3375,Z7816,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z4859,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z5823 u109 109),Z1885,Z1885⟩,⟨(R Z2687 u36 36),Z7035,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨(R u100 Z2057 100),Z6148,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2908,Z7288,Z2908,Z2908⟩⟩,⟨⟨Z492,(R Z4283 u109 109),Z492,Z492⟩,⟨(R u28 Z1302 28),Z5310,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2270 100),Z6472,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3118,Z7628,Z3118,Z3118⟩⟩,⟨⟨Z652,Z4684,Z652,Z652⟩,⟨Z1712,(R Z5577 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z6791,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3441,Z7837,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z194,Z3760,Z194,Z194⟩,⟨Z910,Z4889,Z910,Z910⟩,⟨Z1931,(R Z5864 u117 117),Z1931,Z1931⟩,⟨(R Z2741 u61 61),Z7079,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4031,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,(R Z5051 u117 117),Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z6228,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z7342,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4380,Z548,Z548⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5370,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2319 u61 61),(R Z6584 u95 95),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3204 126),(R Z7702 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z682,Z4734,Z682,Z682⟩,⟨(R u100 Z1754 100),Z5723,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2585,Z6827,Z2585,Z2585⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),Z4781,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1845 100),(R Z5762 u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2635,Z6925,Z2635,Z2635⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R u28 (R u20 Z979 20) 28),Z4935,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u7 Z1981 7),Z6014,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z7185,Z2825,Z2825⟩⟩,⟨⟨Z452,Z4113,Z452,Z452⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6324,Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z7476,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z579,Z4545,Z579,Z579⟩,⟨(R u62 Z1519 62),Z5403,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u48 Z2405 48),Z6677,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,(R Z7788 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z801 96),Z4821,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1863 100),(R Z5793 u109 109),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2665,Z6978,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),Z3862,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,Z4976,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6084,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7260 u95 95),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z480,Z4245,Z480,Z480⟩,⟨(R u121 Z1268 121),(R Z5287 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,Z6420,Z2240,Z2240⟩,⟨(R u57 Z3032 57),Z7561,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z618,(R Z4628 u109 109),Z618,Z618⟩,⟨(R u1 Z1677 1),(R Z5547 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2472 48),Z6716,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3384,Z7823,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z4864 u117 117),Z859,Z859⟩,⟨Z1895,(R (R Z5828 u109 109) u117 117),Z1895,Z1895⟩,⟨Z2697,Z7055,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z341 7),Z3885,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1081,(R Z5025 u117 117),Z1081,Z1081⟩,⟨Z2072,Z6168,Z2072,Z2072⟩,⟨Z2914,Z7292,Z2914,Z2914⟩⟩,⟨⟨(R Z517 u27 27),Z4294,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5332 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2277 100),Z6488,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3123 u92 92),Z7642,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z656,(R Z4695 u117 117),Z656,Z656⟩,⟨(R Z1734 u36 36),(R Z5582 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2542 121),Z6802,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3451,Z7841,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z914 u84 84),(R Z4894 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1948,Z5898,Z1948,Z1948⟩,⟨(R u62 Z2774 62),Z7094,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),Z5197,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z6244,Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z7383,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4400,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1447,Z5376,Z1447,Z1447⟩,⟨(R u62 Z2354 62),(R Z6600 u95 95),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u63 Z3229 63),Z7715,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z691,Z4741,Z691,Z691⟩,⟨Z1758,(R Z5730 u109 109),Z1758,Z1758⟩,⟨Z2596,Z6875,Z2596,Z2596⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36064 ok36064)
