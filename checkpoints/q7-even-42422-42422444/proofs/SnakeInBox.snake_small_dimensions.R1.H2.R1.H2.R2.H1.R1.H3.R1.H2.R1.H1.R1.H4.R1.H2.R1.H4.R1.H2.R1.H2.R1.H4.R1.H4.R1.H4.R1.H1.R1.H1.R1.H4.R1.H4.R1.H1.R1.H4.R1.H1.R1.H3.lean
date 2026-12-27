import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s30050 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918833285130780683) (lf 90117) (lf 90117)) (node (lf 7449485359) (lf 8486484153190006341676) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 8855464095949909688410) (lf 14027448525) (lf 14027448525)) (node (lf 206716307161192) (lf 84669375430682) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1155085) (lf 981901276059746388) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 8412697181293080428596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224209946) (lf 1103489670777962516) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 130854232637544) (lf 3326223) (lf 3326223))) (node (node (lf 153933305790484) (lf 918828887084204056) (lf 153933305790484) (lf 153933305790484)) (node (lf 140750240546992) (lf 9150666024534118629430) (lf 140750240546992) (lf 140750240546992)) (node (lf 131407143526599) (lf 134703731245130) (lf 131407143526599) (lf 131407143526599)) (lf 3260747)) (node (node (lf 10847144907794593103878) (lf 139646433230872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027366537) (lf 1080976068271931468) (lf 14027366537) (lf 14027366537)) (node (lf 9372026984762097385646) (lf 675621314274443284) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408249))) (node (node (node (lf 1335431) (lf 1116991672695062580) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 9150666019036560490540) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1117024657037197408) (lf 14430134467) (lf 14430134467)) (node (lf 140753864851676) (lf 891803991993270310) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297269) (lf 9371981916323250487348) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 1103475378200330276) (lf 69825498701911) (lf 69825498701911)) (lf 3326235)) (node (node (lf 1220749) (lf 1080962874132037656) (lf 1220749) (lf 1220749)) (node (lf 15235375299) (lf 8855392020763685584954) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 7674584199774221926408) (lf 66528037642341) (lf 66528037642341)) (lf 3359063)) (node (node (lf 11879637129) (lf 810742497369554988) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 9150548947436481200212) (lf 120410416439491) (lf 120410416439491)) (node (lf 9445818464107209818288) (lf 1071938082557378580) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 126452897726475))) (node (node (node (lf 4630814725) (lf 1035927978913873974) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 7896044232040197341236) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1103472077786349576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2105593) (lf 118759067729968) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 1144034161180262490) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 9371864823832450269238) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 1103478677137915946) (lf 15369789603) (lf 15369789603)) (lf 3309873)) (node (node (lf 11208532131) (lf 1026922976333217816) (lf 11208532131) (lf 11208532131)) (node (lf 15369609413) (lf 1035930175722487866) (lf 15369609413) (lf 15369609413)) (node (lf 1974509) (lf 6493920523659648335884) (lf 1974509) (lf 1974509)) (lf 3514795)) (node (node (lf 102816082665643) (lf 7896044227642150830124) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 9371972926716181774420) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 792716004097916950) (lf 2023603) (lf 2023603)) (lf 126452897726488))) (node (node (node (lf 581639) (lf 1035930177937129530) (lf 581639) (lf 581639)) (node (lf 3557072917) (lf 9371864822732938641460) (lf 3557072917) (lf 3557072917)) (node (lf 1108004270019068102) (lf 1103472078054785036) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211529) (lf 108863999950918) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1144039658134208523) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 8412697182392592056374) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 134703731900490) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326271)) (node (node (lf 125905692565667) (lf 981902372551442456) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 8486457149184428113996) (lf 13893165251) (lf 13893165251)) (node (lf 13503521126143398363182) (lf 828755799320117260) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3260783)) (node (node (lf 97318390292645) (lf 9371864818334892130348) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1144031961552781398) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 891795196571336726) (lf 8523800631) (lf 8523800631)) (lf 954857684640038923)))) (node (node (node (node (lf 155655) (lf 963869282075574283) (lf 155655) (lf 155655)) (node (lf 4228243495) (lf 1026915279752134700) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 1071957877390688292) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11610988677) (lf 116554675683339) (lf 11610988677) (lf 11610988677)) (node (lf 105015642841255) (lf 9371927873127721943092) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960977617050) (lf 134700107284500) (lf 120960977617050) (lf 120960977617050)) (node (lf 3162391) (lf 936857580453101638) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1080958476085461016) (lf 1269787) (lf 1269787)) (node (lf 6644342851) (lf 8043699252721969889338) (lf 6644342851) (lf 6644342851)) (node (lf 135805726941351) (lf 16443441246) (lf 135805726941351) (lf 135805726941351)) (lf 3440973)) (node (node (lf 12282290339) (lf 1144039658134208536) (lf 12282290339) (lf 12282290339)) (node (lf 972891882010476680) (lf 8855464088253328293964) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 62129856716849) (lf 828753600833699860) (lf 62129856716849) (lf 62129856716849)) (lf 3506553))) (node (node (node (lf 1597603) (lf 837769595309211702) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795126800) (lf 7527091336166825705524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 91266445197350) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5436219409) (lf 1144031962157006934) (lf 5436219409) (lf 5436219409)) (node (lf 1515701) (lf 7527109351664846848054) (lf 1515701) (lf 1515701)) (node (lf 105784551419033653416149022) (lf 134704671260708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559)) (node (node (lf 2080595991) (lf 918834384642424856) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128261) (lf 963872581281824826) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040960171) (lf 936849886690279432) (lf 16040960171) (lf 16040960171)) (lf 3359067)) (node (node (lf 12416491657) (lf 9150395803058917769260) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300482) (lf 8486484175180238897236) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974931) (lf 7674584207470803320854) (lf 974931) (lf 974931)) (lf 100059182202891))) (node (node (node (lf 13221568645) (lf 1144014369970962486) (lf 13221568645) (lf 13221568645)) (node (lf 3959873587) (lf 8486340042399976734772) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 134702523547656) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 909831590682116158) (lf 3195139) (lf 3195139))) (node (node (lf 46730922074131) (lf 126450683084811) (lf 46730922074131) (lf 46730922074131)) (node (lf 434221) (lf 8486457137089800208438) (lf 434221) (lf 434221)) (node (lf 1859779) (lf 1103486374122078256) (lf 1859779) (lf 1859779)) (lf 3506485)) (node (node (lf 11476983971) (lf 1144016568389681176) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 8486529196882861523002) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957)) (lf 3457381)) (node (node (lf 12550774955) (lf 8486340038001930223660) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 9150666041026793046100) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 118759605059606) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 136348502523928))) (node (node (node (lf 1630343) (lf 1116994970222804999) (lf 1630343) (lf 1630343)) (node (lf 1098979476296319140) (lf 8486457135990288580660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108004270018969750) (lf 134702523580428) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326217) (lf 111063023206474) (lf 3326217) (lf 3326217))) (node (node (lf 47832446984211) (lf 1117019159478976523) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911309487) (lf 9371927874227233570870) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 16443179112) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 15369347237) (lf 1080981565829988376) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 8043744298613848326220) (lf 15503843527) (lf 15503843527)) (node (lf 16175194343) (lf 882806691430170636) (lf 16175194343) (lf 16175194343)) (lf 3375473)) (node (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 9371972927815693402198) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 118757322899478) (lf 17114800375) (lf 17114800375)) (lf 94564442800139)))) (node (node (node (node (lf 548883) (lf 98965106982964) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 1144008871808598060) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 9372063002007264231514) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521802424) (lf 882806693175001126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 253969) (lf 1117009264881107028) (lf 253969) (lf 253969)) (node (lf 7010591510958326464662) (lf 1116991671688233012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 134702523662358) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1071965570348073030) (lf 3326231) (lf 3326231))) (node (node (lf 12550627475) (lf 837768490630152216) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 8855355991966666555450) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 134706147213416) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244369)) (node (node (lf 15503646887) (lf 1144046255204073496) (lf 15503646887) (lf 15503646887)) (node (lf 118761216049288) (lf 9150621000632472748108) (lf 118761216049288) (lf 118761216049288)) (node (lf 1657386792259289136) (lf 855785094202769428) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 954863182198259723) (lf 1409359877) (lf 1409359877)) (node (lf 132503030849709) (lf 819754094670823476) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531270608053633044) (lf 9372063007504822370404) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708850118846) (lf 101166479114282) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1812127763) (lf 1026940570868416602) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 23623114832) (lf 134702523793446) (lf 23623114832) (lf 23623114832)) (lf 3326247)) (node (node (lf 6375596055) (lf 1035927976698888216) (lf 6375596055) (lf 6375596055)) (node (lf 11953940565910645915652) (lf 9150548933142830039098) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040878251) (lf 1071957875511640072) (lf 16040878251) (lf 16040878251)) (lf 3490139)) (node (node (lf 96768164659336) (lf 7822239236948668891180) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 1026937269984690260) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 972868789043773462) (lf 679987) (lf 679987)) (lf 117656804573208))) (node (node (node (lf 11074183301) (lf 954865384644313146) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 1103492968507588616) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 104465953521726) (lf 3318163) (lf 3318163))) (node (node (lf 10182981044251920580612) (lf 139647037456480) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705567) (lf 8043744286519220420662) (lf 69823216705567) (lf 69823216705567)) (node (lf 55531981545509) (lf 1103496269726875696) (lf 55531981545509) (lf 55531981545509)) (lf 3424567)) (node (node (lf 1351717) (lf 1035940071326973976) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 8855473085556978401338) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 666609716973174796) (lf 15906676909) (lf 15906676909)) (lf 3424615)) (node (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8486484176279750525014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007221) (lf 972881983183503382) (lf 2007221) (lf 2007221)) (lf 810742499986800684))) (node (node (node (lf 1188959098322862084) (lf 1144016568389681163) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 134704671064076) (lf 16711885015) (lf 16711885015)) (node (lf 3260685) (lf 114361558089808) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 1117024658043895920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564857) (lf 1116992771199860790) (lf 1564857) (lf 1564857)) (node (lf 61029942616103) (lf 134704671522884) (lf 61029942616103) (lf 61029942616103)) (lf 3211591)) (node (node (lf 125906229502117) (lf 1026940568519524376) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 9150548943038434689100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735783) (lf 101164465766412) (lf 140203907735783) (lf 140203907735783)) (lf 3482023)) (node (node (lf 1062946280693907620) (lf 963864884700430380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 9372026971011221946454) (lf 16040714439) (lf 16040714439)) (node (lf 17114783975) (lf 1071939182069088278) (lf 17114783975) (lf 17114783975)) (lf 1116987274648551468)))) (node (node (node (node (lf 1204357) (lf 1035926879402246196) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 9371972904725949218860) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1144039658134208608) (lf 14698586323) (lf 14698586323)) (node (lf 2105565) (lf 118759605190694) (lf 2105565) (lf 2105565))) (node (node (lf 1695879) (lf 981902372551442443) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 9150611980239078457396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 134700241584150) (lf 1810637) (lf 1810637)) (node (lf 3162395) (lf 130856380121182) (lf 3162395) (lf 3162395))) (node (node (lf 1269909) (lf 981883680853491736) (lf 1269909) (lf 1269909)) (node (lf 13624729795) (lf 8043735281518988918842) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 972859992011096072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)) (node (node (lf 11879637157) (lf 7527082324569524437036) (lf 11879637157) (lf 11879637157)) (node (lf 12175256455500754599946) (lf 8043744303011894837332) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507191877809) (lf 101165002719252) (lf 132507191877809) (lf 132507191877809)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 100064618610742) (lf 2483134469) (lf 2483134469)) (node (lf 1450157) (lf 9150404814656219037748) (lf 1450157) (lf 1450157)) (node (lf 121510599237781) (lf 9372063014101892137072) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249067257) (lf 118759605272624) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161191059) (lf 1080983766396960858) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 918834385984782390) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024035) (lf 1103496269055787046) (lf 6913024035) (lf 6913024035)) (lf 3309867)) (node (node (lf 2885984291) (lf 954865381221548056) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 8855419042361449857082) (lf 15369543875) (lf 15369543875)) (node (lf 130857723248810) (lf 5682263784414951669772) (lf 130857723248810) (lf 130857723248810)) (lf 3408225)) (node (node (lf 32438613270563) (lf 9150404810258172526636) (lf 32438613270563) (lf 32438613270563)) (node (lf 1495237412451287052) (lf 1144030862041153620) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 7305676347593705472022) (lf 2007251) (lf 2007251)) (lf 9060483096))) (node (node (node (lf 1105927) (lf 981886982408585274) (lf 1105927) (lf 1105927)) (node (lf 12550824099) (lf 8412634130898297126964) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 134699302060040) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 107764488405060) (lf 3514795) (lf 3514795))) (node (node (lf 12147925125) (lf 1080989263955099748) (lf 12147925125) (lf 12147925125)) (node (lf 11732696719070832476190) (lf 8855401025763917086774) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13134550210374361710628) (lf 1103512762401538096) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3211583)) (node (node (lf 11611185315) (lf 981901273039798296) (lf 11611185315) (lf 11611185315)) (node (lf 12027664488512300269574) (lf 9372026955618059157562) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856897071) (lf 7305586270103599759372) (lf 62129856897071) (lf 62129856897071)) (lf 3309929)) (node (node (lf 24741897609229) (lf 8412634126500250615852) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1026938369496318038) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 882787997316579350) (lf 8121147479) (lf 8121147479)) (lf 837764092583575563))) (node (node (node (lf 106507) (lf 1117004866834595916) (lf 106507) (lf 106507)) (node (lf 11437260579116744491030) (lf 8855401024664405458996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 1103473178103300116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 14497022056) (lf 3211535) (lf 3211535))) (node (node (lf 963870385950048390) (lf 1144050653250650123) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2105535) (lf 9150611981338590085174) (lf 2105535) (lf 2105535)) (node (lf 56631493189671) (lf 134703462727750) (lf 56631493189671) (lf 56631493189671)) (lf 3342663)) (node (node (lf 1368103) (lf 1144034160575987736) (lf 1368103) (lf 1368103)) (node (lf 14564335815) (lf 8855419052257054507084) (lf 14564335815) (lf 14564335815)) (node (lf 16040911055) (lf 6124994653782087483412) (lf 16040911055) (lf 16040911055)) (lf 3424627)) (node (node (lf 1433647) (lf 9150548925446248644652) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1080983764853325914) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 118759605092378) (lf 16577781943) (lf 16577781943)) (lf 819754091852234763))))) (node (node (node (node (node (lf 155653) (lf 954862086109429812) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 8855419034664868462636) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 9150612001129799385178) (lf 16174948559) (lf 16174948559)) (node (lf 206716307161192) (lf 828753601907441700) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9887652990688889487364) (lf 981901273039798283) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 8486484157588052852788) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1103490770289606676) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 891817186803892286) (lf 3178773) (lf 3178773))) (node (node (lf 1261021641035644936) (lf 981879282806915096) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1597507) (lf 9372026953419035902006) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 134704671621200) (lf 131407143526567) (lf 131407143526567)) (lf 3342667)) (node (node (lf 10847144912193109417990) (lf 1035953265466703896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564237449) (lf 1117004865827766348) (lf 14564237449) (lf 14564237449)) (node (lf 1974385) (lf 828752501322055700) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 1597575) (lf 1116991671687872523) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 9372026947921477763116) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1144046255204073568) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 936839988267057190) (lf 2089087) (lf 2089087))) (node (node (lf 5435957261) (lf 1035945568885194763) (lf 5435957261) (lf 5435957261)) (node (lf 1515703) (lf 9150666023434607001652) (lf 1515703) (lf 1515703)) (node (lf 69825498701903) (lf 1103478676735262756) (lf 69825498701903) (lf 69825498701903)) (lf 3178789)) (node (node (lf 1810581) (lf 1116991671687872536) (lf 1810581) (lf 1810581)) (node (lf 8338874188302428700867) (lf 9150539925943575281722) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1621357445551800420) (lf 828753600028393480) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408215)) (node (node (lf 12416508041) (lf 8412526040109193527340) (lf 12416508041) (lf 12416508041)) (node (lf 13893198019) (lf 9371909876321398472788) (lf 13893198019) (lf 13893198019)) (node (lf 1153054011731607728) (lf 828747003898052630) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 94567060045848))) (node (node (node (lf 9463472261) (lf 1080963975187660854) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 8043618184630142189620) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1103473177297993736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105585) (lf 96764003336240) (lf 2105585) (lf 2105585))) (node (node (lf 14161240211) (lf 125353386082400) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 8043735279319965663286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892579) (lf 1103496269324222506) (lf 1892579) (lf 1892579)) (lf 3326257)) (node (node (lf 11476967587) (lf 1035930175722176536) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 1080966172667281466) (lf 13758931077) (lf 13758931077)) (node (lf 1941733) (lf 828743704692031500) (lf 1941733) (lf 1941733)) (lf 3375461)) (node (node (lf 11745468587) (lf 8043618180232095678508) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 8855473099850629562452) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795)) (lf 131950455947288))) (node (node (node (lf 1122439) (lf 1035930175722176523) (lf 1122439) (lf 1122439)) (node (lf 1387137825643986964) (lf 7896161325630509187124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 972895731106496662) (lf 1103473177566429196) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227913) (lf 108864000032838) (lf 3227913) (lf 3227913))) (node (node (lf 30238247673875) (lf 1080990363466727526) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819292335) (lf 8486484158687564480566) (lf 12819292335) (lf 12819292335)) (node (lf 1099004218327990436) (lf 134704134553680) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3350935)) (node (node (lf 125906229436579) (lf 117654187327512) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430036163) (lf 8855392030659290234956) (lf 14430036163) (lf 14430036163)) (node (lf 13503584177088541343790) (lf 765688908775505932) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3285391)) (node (node (lf 97318390292621) (lf 8043735273822407524396) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8486529212276024311894) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 8781541974282720559126) (lf 7986798679) (lf 7986798679)) (lf 981879285827190828)))) (node (node (node (node (lf 548871) (lf 981883683873701940) (lf 548871) (lf 548871)) (node (lf 7449468967) (lf 1035922479141093420) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 9371981937213971415130) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315284696) (lf 828755801064947750) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13758472325) (lf 1026937269984591883) (lf 13758472325) (lf 13758472325)) (node (lf 105015642742935) (lf 1026919677798645812) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960977551514) (lf 134700107366420) (lf 120960977551514) (lf 120960977551514)) (node (lf 3227927) (lf 8781587036667273412678) (lf 3227927) (lf 3227927))) (node (node (lf 10404224882845061103626) (lf 1116987273641295896) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 918836585008037946) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 16443441256) (lf 131407143297191) (lf 131407143297191)) (lf 3457357)) (node (node (lf 15503515811) (lf 1080990361923141656) (lf 15503515811) (lf 15503515811)) (node (lf 114362498449544) (lf 9150611993433217990732) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129454063665) (lf 972868788909555732) (lf 62129454063665) (lf 62129454063665)) (lf 3539321))) (node (node (node (lf 873787397950718084) (lf 837769590141796363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1369155862660497424) (lf 7822239241346715402292) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 46734814781461) (lf 9371981942711529554020) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563509310) (lf 1071947978162028582) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1204243) (lf 1144031961552699403) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 8043618185729653817398) (lf 16711622837) (lf 16711622837)) (node (lf 193520556818512) (lf 134701181108260) (lf 193520556818512) (lf 193520556818512)) (lf 3227943)) (node (node (lf 4228112411) (lf 981884780365135896) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 8412679170193105797178) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906660523) (lf 118759604944904) (lf 15906660523) (lf 15906660523)) (lf 3391835)) (node (node (lf 12416589961) (lf 9371756731943835041836) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 8855419056655101018196) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 828753600967917590) (lf 974899) (lf 974899)) (lf 102263641554968))) (node (node (node (lf 10000375941) (lf 1144014369366392843) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 8855274923874838855732) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 1103486371437723656) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 936853188446388286) (lf 3219847) (lf 3219847))) (node (node (lf 29138736029701) (lf 131950455947360) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1103489672657010736) (lf 1859747) (lf 1859747)) (lf 3522869)) (node (node (lf 12013887651) (lf 963882476215304216) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 8855464078357723643962) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 7453151215494289850380) (lf 16175177933) (lf 16175177933)) (lf 3506533)) (node (node (lf 12550791339) (lf 8855274919476792344620) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 9372026969911710318676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040053) (lf 101165136855062) (lf 2040053) (lf 2040053)) (lf 136347495104523))) (node (node (node (lf 1122313) (lf 1116994971229945914) (lf 1122313) (lf 1122313)) (node (lf 1098979476296319124) (lf 8855392017465150701620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108003719927611542) (lf 1103486371706159116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 111063023288394) (lf 3178765) (lf 3178765))) (node (node (lf 47832447049751) (lf 1144040758250029158) (lf 47832447049751) (lf 47832447049751)) (node (lf 140200551866551) (lf 1026920777310273590) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731273482311) (lf 134706147819630) (lf 57731273482311) (lf 57731273482311)) (lf 3227973)) (node (node (lf 12148056197) (lf 1117010363385823256) (lf 12148056197) (lf 12148056197)) (node (lf 15503909063) (lf 963882476886474828) (lf 15503909063) (lf 15503909063)) (node (lf 17114734831) (lf 909828289194442764) (lf 17114734831) (lf 17114734831)) (lf 3408241)) (node (node (lf 130304007577741) (lf 9150539918246993887276) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8855473100950141190230) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 118757322981398) (lf 16712130791) (lf 16712130791)) (lf 1026915279751708683)))) (node (node (node (node (lf 548899) (lf 98962489376779) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1035953265466703968) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410180837560) (lf 891813892429758502) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 647185) (lf 1117009263874179083) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 1144013269855109172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 1103489670912180246) (lf 1810651) (lf 1810651)) (node (lf 3408153) (lf 118761215213648) (lf 3408153) (lf 3408153))) (node (node (lf 14698111123) (lf 918833285130780696) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 9150503897146556252218) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 5460866824533992112136) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342673)) (node (node (lf 127005875298467) (lf 1144050653250650136) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 9371981929517390020684) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 936849887495585812) (lf 132507192107185) (lf 132507192107185)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 963870384875814966) (lf 2483101701) (lf 2483101701)) (node (lf 1450159) (lf 8412535051706494795828) (lf 1450159) (lf 1450159)) (node (lf 1531270608053633044) (lf 9150666050922397696102) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140754603131070) (lf 118758665158698) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 9150422830154240180278) (lf 4228341787) (lf 4228341787)) (node (lf 1859683) (lf 1103486373450989606) (lf 1859683) (lf 1859683)) (lf 3162411)) (node (node (lf 6375858207) (lf 1116992771199516696) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565911115702276) (lf 9371909862027747311674) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16040681643) (lf 118756383375368) (lf 16040681643) (lf 16040681643)) (lf 3211615)) (node (node (lf 101166211170440) (lf 8043600165833586163756) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 1035944469373648980) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 747680007824130070) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117653515730955))) (node (node (node (lf 13221666949) (lf 954865381221548043) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 7896125296833490157620) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 1103496267042521096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326211) (lf 909834889216999492) (lf 3326211) (lf 3326211))) (node (node (lf 12147925139) (lf 139646433230859) (lf 12147925139) (lf 12147925139)) (node (lf 69823216672815) (lf 963870382258569270) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 134704671359024) (lf 57731139018789) (lf 57731139018789)) (lf 3506487)) (node (node (lf 55528894275619) (lf 1080976068271767576) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 9150620990736868098106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906480301) (lf 666609717644263436) (lf 15906480301) (lf 15906480301)) (lf 3457383)) (node (node (lf 26941055131685) (lf 7896125292435443646508) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8855419057754612645974) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 855766399552307222) (lf 2023543) (lf 2023543)) (lf 810742494416699403))) (node (node (node (lf 1188963496369373188) (lf 981896878013235276) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 34638307680295) (lf 963869282746941492) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 134699570495500) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 114361558171728) (lf 3293453) (lf 3293453))) (node (node (lf 118209782145171) (lf 1117024657037197323) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248542905) (lf 1144014369366736950) (lf 17248542905) (lf 17248542905)) (node (lf 57731273252903) (lf 134703328591940) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 125905692565637) (lf 1035947767908483096) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382981) (lf 9371909871923351961676) (lf 14027382981) (lf 14027382981)) (node (lf 132507192058031) (lf 101164465848332) (lf 132507192058031) (lf 132507192058031)) (lf 3506545)) (node (node (lf 1062946280693907596) (lf 8412679162496524402732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071971074416656582) (lf 9372062999808240975958) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114783959) (lf 828753601236353050) (lf 17114783959) (lf 17114783959)) (lf 1116987273641295883)))) (node (node (node (node (lf 1335429) (lf 1035926877187244043) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 8855473077860397006892) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1080990361923141728) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 101166210596902) (lf 2007277) (lf 2007277))) (node (node (lf 1695919) (lf 117656804655190) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 9371972909123995729972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 1103475377529241626) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 130849266532446) (lf 3195163) (lf 3195163))) (node (node (lf 1269901) (lf 98962489376792) (lf 1269901) (lf 1269901)) (node (lf 14161600707) (lf 954865382027067450) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 675614717204676616) (lf 62129454243941) (lf 62129454243941)) (lf 3473749)) (node (node (lf 12416508069) (lf 7822230229749414133804) (lf 12416508069) (lf 12416508069)) (node (lf 13893214411) (lf 963886874932985940) (lf 13893214411) (lf 13893214411)) (node (lf 1153054011731837136) (lf 972881983049285652) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3473791))) (node (node (node (lf 4630618117) (lf 100062001020939) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 9371765743541136310324) (lf 16174686381) (lf 16174686381)) (node (lf 119311307415701) (lf 1103458883646619656) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249067249) (lf 101166881685552) (lf 17249067249) (lf 17249067249))) (node (node (lf 10403111059) (lf 1117012562409111559) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454634) (lf 8412634131997808754742) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 134704671277094) (lf 15504023779) (lf 15504023779)) (lf 3178801)) (node (node (lf 2886000675) (lf 963872580610506776) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 9150566947541339553850) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857723052202) (lf 6051198665889813790732) (lf 130857723052202) (lf 130857723052202)) (lf 3440993)) (node (node (lf 90067113590792198824411146) (lf 9371765739143089799212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 8486529211176512684116) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 765694406333644822) (lf 2007219) (lf 2007219)) (lf 6442647563))) (node (node (node (lf 73735) (lf 981886979388424203) (lf 73735) (lf 73735)) (node (lf 12550824083) (lf 8486421107193269551156) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1103512759717183496) (lf 119311441649815) (lf 119311441649815)) (node (lf 3547567) (lf 1071964475802632260) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 1080989262411497483) (lf 14295408773) (lf 14295408773)) (node (lf 96114251522628260181950494) (lf 9150548930943806783542) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603336999258325028) (lf 134702926594110) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244351)) (node (node (lf 12148056227) (lf 116554675683352) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 9372062984415078187066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826572574799) (lf 972859992279531532) (lf 69826572574799) (lf 69826572574799)) (lf 3342697)) (node (node (lf 3288703013) (lf 8486421102795223040044) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1035945568885276758) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7674737329858134196246) (lf 8121147447) (lf 8121147447)) (lf 918828891043889196))) (node (node (node (lf 221195) (lf 1117004865827602443) (lf 221195) (lf 221195)) (node (lf 11437512784544503578662) (lf 9150548929844295155764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 1103478675661520916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 130856380727406) (lf 3244303) (lf 3244303))) (node (node (lf 117659959222406) (lf 810742494416699416) (lf 117659959222406) (lf 117659959222406)) (node (lf 1515697) (lf 9371972910223507357750) (lf 1515697) (lf 1515697)) (node (lf 61029808136231) (lf 134703462809670) (lf 61029808136231) (lf 61029808136231)) (lf 3162443)) (node (node (lf 56628540137507) (lf 125351037239320) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027382921) (lf 9150566957436944203852) (lf 14027382921) (lf 14027382921)) (node (lf 16040911023) (lf 828744804740546580) (lf 16040911023) (lf 16040911023)) (lf 3506547)) (node (node (lf 3288719403) (lf 9371909854331165917228) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 1117012562409160794) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 101165405290522) (lf 16577650871) (lf 16577650871)) (lf 837768495797583924))))) (node (node (node (node (node (lf 286725) (lf 954862082686615563) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 9150566939844758159404) (lf 4228243499) (lf 4228243499)) (node (lf 16174948557) (lf 9371972930014716657754) (lf 16174948557) (lf 16174948557)) (node (lf 25233924214) (lf 118759605174308) (lf 25233924214) (lf 25233924214))) (node (node (lf 9887797105876965343236) (lf 116554675683335) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091735) (lf 8855419039062914973748) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 1103496267847827476) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195157) (lf 118760007335998) (lf 3195157) (lf 3195157))) (node (node (lf 153933305790472) (lf 94564442800152) (lf 153933305790472) (lf 153933305790472)) (node (lf 4765294659) (lf 7822338323837052616762) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 134704133898320) (lf 127008828350631) (lf 127008828350631)) (lf 3375437)) (node (node (lf 88859811120685952352403462) (lf 1080989262411497496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335753) (lf 1144026463994642508) (lf 14564335753) (lf 14564335753)) (node (lf 62129856913489) (lf 7674584206371291693076) (lf 62129856913489) (lf 62129856913489)) (lf 3449251))) (node (node (node (lf 1335443) (lf 1144013270459334708) (lf 1335443) (lf 1335443)) (node (lf 1369121227842879504) (lf 9372062976718496792620) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 1144050653250650208) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 118758396641318) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473609) (lf 1080981567373705302) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 9372026952319524274228) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701855) (lf 1103490771363348516) (lf 69825498701855) (lf 69825498701855)) (lf 3227941)) (node (node (lf 1810573) (lf 1144013269854748696) (lf 1810573) (lf 1810573)) (node (lf 1613893) (lf 9371900854828492554298) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098150) (lf 747672311242735624) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3424599)) (node (node (lf 12416589989) (lf 8486313016404165951532) (lf 12416589989) (lf 12416589989)) (node (lf 14698537163) (lf 981901273442500692) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011597390000) (lf 828752501456273430) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 98965106622488))) (node (node (node (lf 10000343173) (lf 1080963973643681803) (lf 10000343173) (lf 10000343173)) (node (lf 3959857203) (lf 837768493180338228) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 1103475376321282056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 882809992917844030) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 125351037239307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483381) (lf 954863183003811894) (lf 483381) (lf 483381)) (node (lf 15504007363) (lf 134701583761450) (lf 15504007363) (lf 15504007363)) (lf 3391797)) (node (node (lf 12013838499) (lf 1080966172666970136) (lf 12013838499) (lf 12013838499)) (node (lf 15369674949) (lf 1116994970223116346) (lf 15369674949) (lf 15369674949)) (node (lf 1941709) (lf 7010429357724455305228) (lf 1941709) (lf 1941709)) (lf 3391845)) (node (node (lf 102815948431523) (lf 837764095133827116) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 891813891356016662) (lf 1859763) (lf 1859763)) (lf 131948911722507))) (node (node (node (lf 1237127) (lf 1080966174210916410) (lf 1237127) (lf 1237127)) (node (lf 99517816152213) (lf 8043735278220454035508) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068054) (lf 1103475376589717516) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681))) (node (node (lf 30238650343447) (lf 1080990361923141643) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325175) (lf 8855419040162426601526) (lf 17114325175) (lf 17114325175)) (node (lf 9003074083391570215076) (lf 16443441336) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 12148121765) (lf 1026938369496236056) (lf 12148121765) (lf 12148121765)) (node (lf 15503777987) (lf 9150539935839179931724) (lf 15503777987) (lf 15503777987)) (node (lf 110621361578709332299202606) (lf 828759097855049740) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3309935)) (node (node (lf 95119232770189) (lf 954857685445673004) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 8855464093750886432854) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 909809594409762838) (lf 7986798647) (lf 7986798647)) (lf 981879282806915083)))) (node (node (node (node (lf 286731) (lf 981883680853491723) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 1080958476085887020) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 9150666044325327929434) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 828759099599880230) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13758734477) (lf 1035944471588290644) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322663) (lf 1035926877187604532) (lf 135802505322663) (lf 135802505322663)) (node (lf 990912328639266970) (lf 1103512760522489876) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 118760544124998) (lf 3277079) (lf 3277079))) (node (node (lf 10404368998033136959498) (lf 1144008871808172056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5570617411) (lf 8412634134196832010298) (lf 5570617411) (lf 5570617411)) (node (lf 135805189808295) (lf 134706148081774) (lf 135805189808295) (lf 135805189808295)) (lf 3178833)) (node (node (lf 12282355879) (lf 1144040757645852696) (lf 12282355879) (lf 12282355879)) (node (lf 118760544960648) (lf 9371972922318135263308) (lf 118760544960648) (lf 118760544960648)) (node (lf 1657386792662138960) (lf 747678908312502292) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3187075))) (node (node (node (lf 1089541) (lf 918834388602028086) (lf 1089541) (lf 1089541)) (node (lf 1369155862660481040) (lf 7896026217641687826484) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 186922681647172) (lf 9150666049822886068324) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204310388927) (lf 118759605223466) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1543675923) (lf 119855827910746) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 837769592691966006) (lf 16711622837) (lf 16711622837)) (node (lf 23623114846) (lf 1103512761596231716) (lf 23623114846) (lf 23623114846)) (lf 3260711)) (node (node (lf 6375596059) (lf 100062001020952) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 8486466146488078221370) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906463915) (lf 101164197330952) (lf 15906463915) (lf 15906463915)) (lf 3440987)) (node (node (lf 828759099600830600) (lf 6863008545114027376684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 9150566961834990714964) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 7010510428015306260502) (lf 811091) (lf 811091)) (lf 112155286503435))) (node (node (node (lf 11074117765) (lf 918836587625283642) (lf 11074117765) (lf 11074117765)) (node (lf 12550840499) (lf 9150422829054728552500) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 1103489669972656136) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 118760007991358) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 136348502524000) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705591) (lf 9150539923744552026166) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 1103490772168654896) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 15235113123) (lf 981896874993221656) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 9150611983537613340730) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 7674512144379207122956) (lf 16175177901) (lf 16175177901)) (lf 3539301)) (node (node (lf 12550758563) (lf 9150422824656682041388) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 981902372954128470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 101165136936982) (lf 2007269) (lf 2007269)) (lf 139647037456408))) (node (node (node (lf 9739988966106397196292) (lf 1116994970222805003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1098977826827436180) (lf 9150539922645040398388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384981) (lf 1103490769752735756) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 1071967774337515594) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 1144040757645852683) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019321196298414) (lf 1035927976699232310) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273482279) (lf 134702925938750) (lf 57731273482279) (lf 57731273482279)) (lf 3342661)) (node (node (lf 15369412773) (lf 1144031961552699416) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044291) (lf 8486466156383682871372) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194319) (lf 936849886958714892) (lf 16175194319) (lf 16175194319)) (lf 3441009)) (node (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 9371981935014948159574) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 82470352175126) (lf 16712130775) (lf 16712130775)) (lf 1035922479140667403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919680147488820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468655) (lf 8855464070661142249516) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 1080989262411497568) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 909828290939273254) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 1144030862645379156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925142) (lf 8486529193584326639668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 1103490770423824406) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 114356189380688) (lf 3490073) (lf 3490073))) (node (node (lf 14698373275) (lf 954862082686615576) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 9371864826031473524794) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 828744803935240200) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375445)) (node (node (lf 127005875364007) (lf 6715425585324827770924) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 9150666036628746534988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303419363537) (lf 118759605043220) (lf 141303419363537) (lf 141303419363537)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 981884783385329718) (lf 4630585349) (lf 4630585349)) (node (lf 16174686383) (lf 8486322028001467220020) (lf 16174686383) (lf 16174686383)) (node (lf 186922681532436) (lf 9372026979807314968678) (lf 186922681532436) (lf 186922681532436)) (node (lf 140754603065534) (lf 93465468452906) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10403094675) (lf 1035947770123173978) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 9371783759039157452854) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (lf 3195179)) (node (node (lf 1335331) (lf 1144014369366392856) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 981886979791339578) (lf 13758931139) (lf 13758931139)) (node (lf 15235375275) (lf 1071931485487611912) (lf 15235375275) (lf 15235375275)) (lf 3318163)) (node (node (lf 101166882275464) (lf 819749696624312364) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104516) (lf 1080980466318442580) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023669) (lf 747680008495218710) (lf 2023669) (lf 2023669)) (lf 119855827861528))) (node (node (node (lf 13221798021) (lf 963872583899070522) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 8043699249423435006004) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 134704671031304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))) (node (node (lf 14295408787) (lf 1035953267681312868) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672799) (lf 8412679167994082541622) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603338648727339076) (lf 134701986332720) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522871)) (node (node (lf 55528894341157) (lf 1117004865827602456) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 9371981919621785370682) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999)) (lf 3178857)) (node (node (lf 3288703019) (lf 8043699245025388494892) (lf 3288703019) (lf 3288703019)) (node (lf 5436465227) (lf 9150566962934502342742) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 8781505945485701529622) (lf 8523817079) (lf 8523817079)) (lf 819749699241558060))) (node (node (node (lf 1188963496839159814) (lf 1026932871938015243) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 30239992635415) (lf 8412679166894570913844) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006221012) (lf 1103464382010146836) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326221) (lf 1071971072872398928) (lf 3326221) (lf 3326221))) (node (node (lf 100065692762246) (lf 1144046255808168048) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564849) (lf 8486529194683838267446) (lf 1564849) (lf 1564849)) (node (lf 61029808365639) (lf 1103496271203270726) (lf 61029808365639) (lf 61029808365639)) (lf 3260743)) (node (node (lf 125906229436549) (lf 1080983764853276696) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564253893) (lf 8412697194487219961932) (lf 14564253893) (lf 14564253893)) (node (lf 140203907735759) (lf 1071957875780075532) (lf 140203907735759) (lf 140203907735759)) (lf 3359091)) (node (node (lf 1062944631225090188) (lf 8486466138791496826924) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1026940568519573594) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 828755800259641370) (lf 17114783927) (lf 17114783927)) (lf 1144008871808172043)))) (node (node (node (node (lf 1597573) (lf 1080962875676033076) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 9150620983040286703660) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1117019159478976608) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 101166210678822) (lf 2007261) (lf 2007261))) (node (node (lf 13825851526) (lf 117654187327499) (lf 13825851526) (lf 13825851526)) (node (lf 12416639157) (lf 8855473082258443518004) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 134702523695130) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 1810587) (lf 1026919677798285336) (lf 1810587) (lf 1810587)) (node (lf 15235342531) (lf 8412670162993851039802) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 675614717875765256) (lf 66527500755045) (lf 66527500755045)) (lf 3490133)) (node (node (lf 11208532105) (lf 7896017206044386557996) (lf 11208532105) (lf 11208532105)) (node (lf 13758980291) (lf 8412679184486756958292) (lf 13758980291) (lf 13758980291)) (node (lf 1153054011731837104) (lf 891794096388620308) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 1026920779659116598) (lf 2483200005) (lf 2483200005)) (node (lf 16174686381) (lf 7527109350565335220276) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 1103463281693196296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105599) (lf 101166881767472) (lf 2105599) (lf 2105599))) (node (node (lf 12013723795) (lf 1117012563415990362) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 8486421108292781178934) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876195) (lf 134701315325990) (lf 1876195) (lf 1876195)) (lf 3211569)) (node (node (lf 3422871587) (lf 981886979388424216) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 9371927876426256826426) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757540335786) (lf 6124985642184786214924) (lf 129757540335786) (lf 129757540335786)) (lf 3473761)) (node (node (lf 10994466657705893576714) (lf 7527109346167288709164) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323595) (lf 8855464092651374805076) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 828759098526138390) (lf 2023651) (lf 2023651)) (lf 125353386082328))) (node (node (node (lf 188423) (lf 102263641866298) (lf 188423) (lf 188423)) (node (lf 6863008549520194945170) (lf 8855355988668131672116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 1103463281961631756) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 936857586492899398) (lf 3383707) (lf 3383707))) (node (node (lf 14295670933) (lf 1117018060974129252) (lf 14295670933) (lf 14295670933)) (node (lf 12819325111) (lf 9371909859828724056118) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727093284) (lf 134703329247300) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3277119)) (node (node (lf 15369281699) (lf 1080980466318344216) (lf 15369281699) (lf 15369281699)) (node (lf 12027736550504854511622) (lf 8043735291414593568844) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826572574767) (lf 6272586616372495335436) (lf 69826572574767) (lf 69826572574767)) (lf 3162479)) (node (node (lf 26941055082509) (lf 8855355984270085161004) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1080981565830070358) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 972886381230080022) (lf 8523800679) (lf 8523800679)) (lf 918828887084204043))) (node (node (node (lf 352267) (lf 963886877550231636) (lf 352267) (lf 352267)) (node (lf 11437512784544503578646) (lf 9371909858729212428340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 134702523645972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 12348883038) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 819749693805658136) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105529) (lf 8855473083357955145782) (lf 2105529) (lf 2105529)) (node (lf 108203214782563847118798918) (lf 1103512763877933126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211)) (node (node (lf 56628540203047) (lf 126450683084824) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564253833) (lf 9371927886321861476428) (lf 14564253833) (lf 14564253833)) (node (lf 17114718415) (lf 7305586274501646270484) (lf 17114718415) (lf 17114718415)) (lf 3252619)) (node (node (lf 3288719399) (lf 981879283209945132) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 1144034160576036954) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372063017957162926262) (lf 101165405372442) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 837768490630152203))))) (node (node (node (node (node (lf 548869) (lf 963869285364187188) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 9371927868729675431980) (lf 7449468971) (lf 7449468971)) (node (lf 131955422773452) (lf 8855473103149164445786) (lf 131955422773452) (lf 131955422773452)) (node (lf 25233924200) (lf 101166076461092) (lf 25233924200) (lf 25233924200))) (node (node (lf 9887797121270329483274) (lf 116557293027412) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101717107859607) (lf 9150566944242804670516) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960977617098) (lf 134704671129620) (lf 120960977617098) (lf 120960977617098)) (node (lf 3227925) (lf 104460584730686) (lf 3227925) (lf 3227925))) (node (node (lf 153933305774088) (lf 1026915279751708696) (lf 153933305774088) (lf 153933305774088)) (node (lf 5033730115) (lf 7896125300132025040954) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 1103512764549021776) (lf 135805726941383) (lf 135805726941383)) (lf 3391821)) (node (node (lf 11745419427) (lf 1117018059967332376) (lf 11745419427) (lf 11745419427)) (node (lf 118761216065732) (lf 8486529206778466173004) (lf 118761216065732) (lf 118761216065732)) (node (lf 62129856913457) (lf 972867689397911572) (lf 62129856913457) (lf 62129856913457)) (lf 3473785))) (node (node (node (lf 1597587) (lf 1144013269854748683) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795126800) (lf 6863008549512073887796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 8855473108646722584676) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 118758396723238) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5435957257) (lf 1117010364392734806) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 9372062981116543303732) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 1103496268921569316) (lf 69825364451415) (lf 69825364451415)) (lf 3162407)) (node (node (lf 120956615032972) (lf 837769590141796376) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042086981) (lf 8043744288718243676218) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040960203) (lf 891813890416492552) (lf 16040960203) (lf 16040960203)) (lf 3490135)) (node (node (lf 11879620745) (lf 8855247897879028072492) (lf 11879620745) (lf 11879620745)) (node (lf 14698504387) (lf 8412697198885266473044) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 7305649325995941199894) (lf 974947) (lf 974947)) (lf 100064618266648))) (node (node (node (lf 11074084997) (lf 1116992772206690358) (lf 11074084997) (lf 11074084997)) (node (lf 3557187619) (lf 8412553066105004310580) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1103478674856214536) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 891817192172601406) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 126452897726560) (lf 1220629) (lf 1220629)) (node (lf 483373) (lf 8412670160794827784246) (lf 483373) (lf 483373)) (node (lf 15504007331) (lf 134702523875376) (lf 15504007331) (lf 15504007331)) (lf 3473717)) (node (node (lf 15235063971) (lf 1116994970222805016) (lf 15235063971) (lf 15235063971)) (node (lf 14295801989) (lf 1144016568389992506) (lf 14295801989) (lf 14295801989)) (node (lf 1941677) (lf 7231790286609372577804) (lf 1941677) (lf 1941677)) (lf 3424613)) (node (node (lf 11611234467) (lf 8412553061706957799468) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 9371981933915436531796) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 936849887629803542) (lf 1728691) (lf 1728691)) (lf 136347495104519))) (node (node (node (lf 1368199) (lf 1080966172666970123) (lf 1368199) (lf 1368199)) (node (lf 101716973625493) (lf 954862083492184116) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1103478675124649996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 936859785516154954) (lf 3293449) (lf 3293449))) (node (node (lf 47832447000599) (lf 1117019160485757030) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 9150566945342316298294) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820014244) (lf 16443179102) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178821)) (node (node (lf 11611185285) (lf 1035945568885194776) (lf 11611185285) (lf 11611185285)) (node (lf 14430101703) (lf 9371900864724097204300) (lf 14430101703) (lf 14430101703)) (node (lf 13503584176538181550126) (lf 855785093665898508) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342703)) (node (node (lf 130303739125901) (lf 8412670155297269645356) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 9150611998930776129622) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 936831192845123606) (lf 7986667575) (lf 7986667575)) (lf 94567060471852)))) (node (node (node (node (lf 548875) (lf 98962489376775) (lf 548875) (lf 548875)) (node (lf 11879702699) (lf 1116987273641721900) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 9372026973210245202010) (lf 5704933443) (lf 5704933443)) (node (lf 9445854497302812229816) (lf 855785095410728998) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 112161729912964) (lf 1035944469373550603) (lf 112161729912964) (lf 112161729912964)) (node (lf 135801968320663) (lf 1080962874132398132) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 1103478675795738646) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 108858631241798) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 819754091852234776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 8486421110491804434490) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720846534) (lf 16442523742) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211601)) (node (node (lf 15503581351) (lf 1117024657037197336) (lf 15503581351) (lf 15503581351)) (node (lf 118761216065672) (lf 8855473095452583051340) (lf 118761216065672) (lf 118761216065672)) (node (lf 1657386792662138928) (lf 828755799856988180) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3219847))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 8043600170231632674868) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647124) (lf 9372026978707803340900) (lf 186922681647124) (lf 186922681647124)) (node (lf 140754603131118) (lf 101166479032362) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1812111379) (lf 119853210615819) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 8412553067204515938358) (lf 2039993) (lf 2039993)) (node (lf 193520556818512) (lf 1103478676869480486) (lf 193520556818512) (lf 193520556818512)) (lf 3309863)) (node (node (lf 4228112407) (lf 1026920777309929496) (lf 4228112407) (lf 4228112407)) (node (lf 11953940561512599404548) (lf 8855401027962940342330) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040878283) (lf 101164197412872) (lf 16040878283) (lf 16040878283)) (lf 3473755)) (node (node (lf 101166882275492) (lf 7527091331768779194412) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 9371927890719907987540) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059)) (lf 116553869885451))) (node (node (node (lf 13221601413) (lf 918836583665713163) (lf 13221601413) (lf 13221601413)) (node (lf 12148170915) (lf 9371783757939645825076) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1103490769484300296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 104465953439806) (lf 3285391) (lf 3285391))) (node (node (lf 10182836929063844724740) (lf 136347495694347) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705583) (lf 9371900852629469298742) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139264581) (lf 1103492971191943216) (lf 57731139264581) (lf 57731139264581)) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 1026932871938015256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 9371972912422530613306) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 972858892767887372) (lf 15906676941) (lf 15906676941)) (lf 3359079)) (node (node (lf 837765199746654370) (lf 9371783753541599313964) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8707854107422429315212) (lf 8412697199984778100822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 7305766419586253045782) (lf 2007253) (lf 2007253)) (lf 810742494416699399))) (node (node (node (lf 9739988966106397196292) (lf 1144016568994218042) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1098979476296204436) (lf 9371900851529957670964) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136903762043093) (lf 1103496267310956556) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244301) (lf 118761215950928) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 1117024657037197319) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308721) (lf 1080963973644025910) (lf 12819308721) (lf 12819308721)) (node (lf 61029942616135) (lf 1103490773510832196) (lf 61029942616135) (lf 61029942616135)) (lf 3162439)) (node (node (lf 15369281669) (lf 119853210615832) (lf 15369281669) (lf 15369281669)) (node (lf 127008023109831) (lf 8855401037858544992332) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 118759604977676) (lf 16175194287) (lf 16175194287)) (lf 3457393)) (node (node (lf 792728653582860428) (lf 8043744281021662281772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 9150666042126304673878) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 1071939182069006358) (lf 16712130743) (lf 16712130743)) (lf 1080958476085461003)))) (node (node (node (node (lf 1106053) (lf 1026919677798285323) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1117018059967332448) (lf 14430150867) (lf 14430150867)) (node (lf 2105581) (lf 936849888703545382) (lf 2105581) (lf 2105581))) (node (node (lf 1433735) (lf 981902375571374166) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 8855464075059188760628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 134704671146006) (lf 1810645) (lf 1810645)) (node (lf 3522841) (lf 14496366686) (lf 3522841) (lf 3522841))) (node (node (lf 119859250946194) (lf 963869282075574296) (lf 119859250946194) (lf 119859250946194)) (node (lf 15235326147) (lf 7896161328929044070458) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 7305586267904576503816) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391829)) (node (node (lf 8486322024707295297670) (lf 6862999537914772619308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 9372062994310682837068) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303419363505) (lf 101165002637332) (lf 141303419363505) (lf 141303419363505)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 981884780365135883) (lf 1409392645) (lf 1409392645)) (node (lf 16174686383) (lf 8855256909476329340980) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 9372063008604333998182) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204243271870) (lf 936849889374634032) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 8043699250522946633782) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6778806307) (lf 1103490771497566246) (lf 6778806307) (lf 6778806307)) (lf 3244331)) (node (node (lf 2617548835) (lf 918836583665713176) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 8412697184591615311930) (lf 14295802051) (lf 14295802051)) (node (lf 130857723248842) (lf 5534689831825006821388) (lf 130857723248842) (lf 130857723248842)) (lf 3375457)) (node (node (lf 101166882259080) (lf 8855256905078282829868) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495239061920104460) (lf 1117009263874277460) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007267) (lf 828755799991205910) (lf 2007267) (lf 2007267)) (lf 119852807421963))) (node (node (node (lf 7231862348606289805445) (lf 963872580610506763) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 918833286473154612) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 134699301978120) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 107764488323140) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283283) (lf 1035953265466703883) (lf 117110136283283) (lf 117110136283283)) (node (lf 11732412989545260630046) (lf 8486466144289054965814) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603338648727339044) (lf 134701986414640) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391803)) (node (node (lf 10773348923200854310916) (lf 1144026463994478616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 9150666026733141884986) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574823) (lf 828744804203675660) (lf 69826572574823) (lf 69826572574823)) (lf 3228009)) (node (node (lf 26941055131661) (lf 918828888426643500) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9371927891819419615318) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 882787996645490710) (lf 8121147495) (lf 8121147495)) (lf 837764092583575559))) (node (node (node (lf 1122437) (lf 1035940071326973963) (lf 1122437) (lf 1122437)) (node (lf 34638307581975) (lf 8486466143189543338036) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1103472078591655956) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 14497022046) (lf 3162383) (lf 3162383))) (node (node (lf 117657878806662) (lf 1144050653854679160) (lf 117657878806662) (lf 117657878806662)) (node (lf 17248542897) (lf 8855464076158700388406) (lf 17248542897) (lf 17248542897)) (node (lf 61029808365607) (lf 134704671539270) (lf 61029808365607) (lf 61029808365607)) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 1117012562409111576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277897) (lf 8486484170782192386124) (lf 13356277897) (lf 13356277897)) (node (lf 17114718439) (lf 118756651810828) (lf 17114718439) (lf 17114718439)) (lf 3391859)) (node (node (lf 1062946280693858444) (lf 8855401020266358947884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192783) (lf 1035947767908532314) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 909828290133966874) (lf 16577781975) (lf 16577781975)) (lf 819754097288069172)))) (node (node (node (node (lf 1204359) (lf 1080962874132037643) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 9371981911925203976236) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1144040757645852768) (lf 14698602707) (lf 14698602707)) (node (lf 1941725) (lf 1071957877524906022) (lf 1941725) (lf 1941725))) (node (node (lf 1140957193) (lf 1026938371845161046) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 9150620987438333214772) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001999) (lf 134700510019610) (lf 53332690001999) (lf 53332690001999)) (lf 3293467)) (node (node (lf 10403094669) (lf 1035926877187244056) (lf 10403094669) (lf 10403094669)) (node (lf 14161633475) (lf 8486457139288823463994) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 8781325793804024987656) (lf 66528037642343) (lf 66528037642343)) (lf 3539285)) (node (node (lf 12416589991) (lf 8043591158634331406380) (lf 12416589991) (lf 12416589991)) (node (lf 14698520779) (lf 8855401042256591503444) (lf 14698520779) (lf 14698520779)) (node (lf 1085498367919390896) (lf 118757188681748) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 9060483083))) (node (node (node (lf 4630683653) (lf 1026920777309929483) (lf 4630683653) (lf 4630683653)) (node (lf 1974449) (lf 7822257255745224917044) (lf 1974449) (lf 1974449)) (node (lf 9003002018649834406036) (lf 1103464381204840456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249018097) (lf 936845485825196080) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 1117012562409111563) (lf 14161207443) (lf 14161207443)) (node (lf 104466155389082) (lf 9150503894947532996662) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 1103512761730449446) (lf 15369789635) (lf 15369789635)) (lf 3244337)) (node (node (lf 6644097059) (lf 102261024309272) (lf 6644097059) (lf 6644097059)) (node (lf 14295867589) (lf 1026922976333529146) (lf 14295867589) (lf 14295867589)) (node (lf 130857051963562) (lf 6272559594774731063308) (lf 130857051963562) (lf 130857051963562)) (lf 3490145)) (node (node (lf 10994520702000933650442) (lf 7822257251347178405932) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 9150611997831264501844) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 972874286601994262) (lf 2023635) (lf 2023635)) (lf 125351036649483))) (node (node (node (lf 319495) (lf 1026922976333217803) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1103464381473275916) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 118760544862278) (lf 3178761) (lf 3178761))) (node (node (lf 954862087049461892) (lf 1144039658738401380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325103) (lf 981884780768084022) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260036) (lf 134703463465030) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309887)) (node (node (lf 99517413499043) (lf 1144030862041055256) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 8412670172889455689804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584177088541540430) (lf 828753600296828940) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3244399)) (node (node (lf 3288702989) (lf 9150503889449974857772) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 1117010363385905238) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 891795195900248086) (lf 8523800663) (lf 8523800663)) (lf 954857688062918700))) (node (node (node (lf 614411) (lf 963886874261880843) (lf 614411) (lf 614411)) (node (lf 11437512780695877238806) (lf 981883681256456244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 1103486372243030036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 130854232637534) (lf 3293455) (lf 3293455))) (node (node (lf 1261021641035644936) (lf 837764092583575576) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2105521) (lf 9371981917422762115126) (lf 2105521) (lf 2105521)) (node (lf 108203214782563847118798886) (lf 1103496271471706186) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363)) (node (node (lf 10846928735012479320070) (lf 136347495694360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564335813) (lf 1035940071327137868) (lf 14564335813) (lf 14564335813)) (node (lf 17114718383) (lf 972859992816402452) (lf 17114718383) (lf 17114718383)) (lf 3375481)) (node (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 8486529214475047567450) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2039929) (lf 118757591416858) (lf 2039929) (lf 2039929)) (lf 918833289090400308))))))
set_option maxRecDepth 524288 in
private def p30050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b463c286d08e8f1e143a347078f221c1a3abc77d0ead1a963be86a48d0f1df434347418f1a3db2322c78d0c891bee3c6875c8dcb1e3437d46cb8dca1b2a34bc6e50d2d1cfe3a0873e8e631d0439847278e821c9a38ec7410e391d4e3b887528e171dc438547498ee21d22329c7950ca51d3e3ca874e8dc71b8c3b3475b8dc61d6a389c6e30e251bb637186ec8e6b1cd43b247598e6a1d62324c78f0c911ba63c786e88b671dec2d946538eea16ca00ac6530029192632480148c8b191400a4f7d80be3df2788c5eb1e213e6631f8ee68c27172c30944e18b9a1382136c5d104d9065e0338196887f173c21f40fb80ca03ea07cc06501f103de03280f689bf173426f44e78b9a139a271c5cd09c513962e684e4888b173c22244418b9e110221ec5cf0879110e2e7844284d71744135426f8ba209ba134c5d104d118362e5860c8c23172c308460f8b96183a762c5d11d893a7e0338e9e9ecf08847a746ad80ca1ab2799c4c9005503d603280f48c1711c42f6860a8d6b3ccc35a46d980f604ac15a8209027609dc0df86b50f1e1b647b3437180d20dc27cbc54703e53c6e104805f02563d9c3558f1a8db7186418046ab8d561df436d4f95894227ba381c6e30e051a663c686989f2701e405081dd0072020a7c8c02706a53e3e05a802a9f1b00a41a94f4b9e9606fa7c5cae315ca146c570467d89a6309a0c0c05f0301025633e80949f130fa404e4f878b120ff27c2c6ef0cbd3e0e119809c9f0316241154f7f86160e623b1c76301293df61018f1a8dfb1e3c37e4f7b841e027233bc05b012a19dc3c6865f00e2001478e4f7985160bb27bbc067042202727bac0a507ba193279cc3d500b63ce27b9c05b06b53dc604a86770f1a1c341fe4f6f80b6001c03746818d0202527b4c05b1ed10b6e31282da8c9b016c32646f9812a113c37c4f6d8cee02527b5c6bf04553da604a86770f1a197c0384f1d9e3a06023bbc7910eee16ca7b3c2b505ad3d9633186be80eb016c03a4f2980b600d403747639e52060a36ec7630db9192e00a80950c96192234fc12b00f61a7a375c77d0dd51be6340835d0dbf1b8c37c469f85ae042c36f87350d3d1abe35780948cf319e404a464f856a0254327810a9ec7016c04f808300de3d86331866e9ebf104c24d847e9ebb126c60c41bb80fa06ea36bc7910dad1ae638986e30ce919ce35c87350ce53c3e2068f0e8cb3196438e4f5b9da612b27acc5d50c053d5e3cb872b8f221caa3c1c7850f0519fe33f80949eab1c9c3a0879c8e2f1e4438b4f5383320a4a7a8c5df094218aa758c51d1d611e4e3ca87931e113d3e1f5809c9e9b019414280f49e97025432586b48d671e343594f498efa1aaa331c77d0cc53cbe02e80951e5e03c27a3c6b51e66089a7a2c587045519b63c7866c9e873a9c3a14f4189ae3c862d98f210e853cee03e805f02763cec0de86a91e5b1e3c35a4f299e5a1aaa379c05f1e751abe33b878d0cd51a9e027808e8ca3010c02281268c8f1a9c35786470ca2197c37b8f288cf719ec04a464d812a19dc33d86470c9a197c3798f299e5201c279fc77d0de53cf635787350ded3cee09d81809e730c2c1ad4f378616113c1af4f2b81623caa114c22901293cd604182250cda3cce3c786bc9e630f9c04e4f2b9e560252345c77d0d153cbe3458f2d8efa19ea795c67d1d8e03b2114c67f04521b0632886c09e53001c1ad46898f1a1a22036c06d0edf02543b7865e8d3b1d8c34e4f239e461a9a793c78d0d4d1a6e3c7869a8ddf1e343774701812a193e34d864b8f1e19e2005c10d0d361a74325864f0cf21c0404a800b07291ab605980f48d1b1a343b186ac9e4b1a24791c78d0cbd1a163c786849e431e543ba4f1f8ca21aba78ec6af012a194433f4f1b827605fa78cc225012a1aec3b7c78d0ced195e32b876e9d533aa43004f1782da2e42756c5d51d593c5631d85710c611b562e7833f092a10f232dc65b0da93c4e0bc827a9e23172c239860a9e1f10bc786c71d0c0a196632c87889e173be432ec65d0f253c262ea862a9e0f1e04362c7910d893c162e88f048cbb19743bf86049e0b092c1354f038bde172c32082a50c1d3c062ea86049dff05140154efd895a102c39d8efb8e3210ba77cc5e10c551b363ca86cc9def12ac77ac7170f221ce2779c41308fd3bc62058ee09ddf039c13e4eed8bda11c43208ee68ef31de42d947198f0a1c62775c1070d2b196434a4ee98e2a1ca63ca87289dcf172c30546558caa1b4413e4ee588a23b8e38a87218f2a1c82770c5e71dbf039c2294edd8b6e3ad276dc219039d3b662a28491073e0f2a3b4c6270b1a1e4c3ca87689daf180476ac4ab1da71e0c3c2873a9da3173426f861f08793b3e205842c9d9b0b8415e4469863211a25c8c5d1055209a25c4cb89171f2e3c28d852117212e3e5ca851d171d2e265c58b890a3e2e1a765c63d0c413b2637a8ec78ec61a32762c24d04d1051e04c802a828b05140a385c88c2719043094ec38b96184a760c5cb0bd2183a75fc2150b0111a61f683a888c711a42df84629d7b0c4c1dd8ebb87ce0ea275cc17502c600aa75bc5b91d6b12643104eb38292073a758c60309ae3abe3c087458f221d12756c6031d5718a4754c77f1d4f1e543c94ea58bb21812751c5db0c093a8620d841d00553a7e0a48217032d3a7624d841308f9) (ReplayFast.packedGroup 6 0x326e2a3907b0fd9239624e84ac91af123c20c843e90ef406447688770f023c02451c495111f0cfc2214877919221dc2a0888f0e56228c80c88ed00f601fc82988b720f61fb4821807b00fa174440d82c510c6072408a8c9a911f1cac80c88ed00f601fc44748778e564064476807b00fe21dc464888f8926415243bc8e50e561c1c451807f1192235c447903708860c943b2833f10ed235e82388d70a421cac38388a3203223b42ea807b00fe40348128601116e41ec43b87890fda151439f9079064a40f283cc7170e8a13542d6842c87730c9c1dc4485894e1212835c40b0e2e10b2825c4190885411e46490470f021cac38388a320f2223c835907d10ee01fc03c904b076d41f6835832500fe411c3c0872b00f6228c83c888f201a22dc2a187890e7e124483d87ed207b023481e507b85920b1c40d8863049a045413582f1057941ae03f90470f021cac03d88a320f2223c80688b70e2e10b4204906b208e1e04383807f00f20ee283cd01911da01ec03f903720a622dc2478345088541de2fd846aa0eb17ec14a50738c8608fc2ce507182da09ba837c417087d228e45188c8a0db1744310505b83920b02826c4bd0a6d228e063904d20b6223c4519051116e01fc03c90470f021c1c1db906b90ee41a6248902ea0cf124c83148a3a0a222dc80c88ed0812107c21788a30e2e1284832c7390955418e08a8488a0c312c476986049da30d14768504da09a223c82dd05b116e417e247841920bb0464244505ba03223b42ea807b00fe127480a8480a0b3125c21e50578a82190c2cd5055916e414e24e8480a06f01ec03f8409083240da826c0c720a2413445b505180f601fc806904f881a3bee77d872ca09b031c80c88ed0baa41141fa8717086a0c948258ed910ed412e19283f9064e239446b90498a923f6a823d0191e0223b2822c7810c09410e3218620a03318f480c5041898212fc015503f87ea12aa81ec3d107ea12c281dc419090d406680c88c8a07316d43105037890622da81ac0dd04d940ce2098484a06305b4134502f873e121a293c5270c4140b60e48538a0471554317501f897a138280cd019203e408c31085d10b76206c16282c910c61fb4814c1c90575408e31085d110360b148115019a03240a443182e10c6215ac472807b00fe125c2498499111e22dc43b900d204a40ae385872ea053407c03d807f00f20b1c3f684970926126444788b710ee4034397870b204a0edc47283f50ad608f42d0502788e63e6280fd019203d409603f80792035408e1708862a03f151c3f682c70592218c40d824d05c218c429482baa03b0b843195019a03217a447485d300fe01e480f88630c0a1e043838541058e4074472502184720c0280fc5f3114617a447485d30b8201ec7669017022a22da80ec7ed0aa621dc80dc3f9076d40662f988a30bd223a42e985b500f6404c45b90179ebe4056808872ca027124c31050118f061812807c249059a0ada806c40d09050ae610c82b905d9402e2f98636a013017c37b8f3f1e3e19ec0068180a00f19b437850058616400e1ad90019f0a01c23bdc05d089e1dec76480f09fff00d47fec0a500e13fee26185369ff302ec07a4ff7883e121a7fac553079d3e7e101813b1f3d3f2e2a18fca9e8f074c09c8f469e67132c7994ff3804e02dc05c83710a03140428385c89fe3125c3104fef8de60ad47f6c1bf0d510c6e18e831b0b91193e03e82050c9d3d2e03e8205056a3d2a0dfcf2d037d3fae79181809fd33cd40c04f7d84ee02b47be868d01d93f9e17f86209f4f07ac7d3475d8eba1cb423e4fe5881a11f27f1c24b04d13f8601783b300de3d867b080849fbf151429e4fdd8afa18ba7edc4bd09bd3f66032809c9faf027c017806e840f081c33d4fd5892a18827e9c581098614f27e8c46d082e1b527e7c30506b13f362b6809c9f9712f429e4fc98986145201cc1d900713f1e1d980849f8b197c0384fc38d1a06127e0c1ed0c413efe22780f09f7b08842c04fbb804a05da7dcc0d302b600aa7dbc44709d20dc27dac2b102153ece0a281769f6301c47918f7c9f5f00cc0384fad804a03da7d5c30506b53ea61f483709f4f0f1c0474f4783f63d1c0de4fa58a8a18827d1c025017a09ac0bb4fa18682153c76e84de8e4f1c9c2d940758cc601d201cc03902723e7e041867303793e7618b83150b913e6e02681ed0792023a7c3c12d0e813b0631c8ec08d6f02940fd803303a604e40de8f1d0d6d3dfe212848c9eeb18fc7614f7385f218827b6c73f09553d8e0fe8f3d814200e40ee87949e770a6407b4f3781063c7433742998bf60a4a148c2910b820a6279acf3d06b53c763318070801701fc005479580f23cd23c8c05f1e391d8e02f87628f1f02a47c3478d80fe3dd2323c0610c8d1e160ff822a8efb01fc7bf477b87be3cda3bcc0791ec51dd60348f888ee30f5c7b9476784063cea038c05b00e101ce02d807280df016c037410b80f6042a0bfc05f02fd06f603e81bc821b01ec086410f80f6043a1adc06106b5020e03c8082872f01fc1cb435980c20d621afc06106bd0d76030835c830b017c0c2418380be060a078c05d01e103be02e80ee81db0174076439580fe0e52042c0790109021e03c80868ecb0fe41da41bf80fa06fa1ccc07f0731182e2e5860a8ebb1e143bc47518f0a1d42392c7850e49)) (q (ReplayFast.packedGroup 6 0x189a8d3c307075a0e528d2c2c105d9468e02084d3065d3d3605d8f4ca3431514264839d0a6d42660189098a33f05040cb519d839207c280cc4b520f6155c80c510d8bae12d488686029e3b13ec78e519b8b7216d42355199881a10b232ec65d0c4d465e354817ea32b15a428951938a9e3ad28c8c2771065463e098844f01dd463603e813b0c91462e24b906ea313137c2e18442a30f01a403385f70a29461675b91838932110a8c0c7870c0d45fe09b817ea2fb155c27e517b80d201942e185bd08d545e62e385c108d545de09d87908de7080c37951758f263d628b9c01f002e17442e780dea24f04548935171858a21aa8b7c2c505c2215209ec13f027a194a8b6c6010ca61dfa8b5c4bb09c1145e2e88eb48a27145c2de8512a2d300bc0365167801e0d7a8b2c5d50c4d458e1cf8536a2c3154c04683d0a25304dc894513f8be244fa8afc30b072945762478620a0071fc4410815511b9388e00980052005182615786090c8218342f587c12296019c7118e1aa2b70cbc8a9c6e90cc144e625a84d4a00f197c37783589a4b401c04246098c82454c30483f500d2018c8ac847108e60e2c19282af0c1a174c2f5914b1a4a388c420888d1142102c0739138a2b317bc15290e0a2af15443105155819a10d28a9c60907ea45460348063071d44de2f782a1226d3d967b28226a29b0b2c14d514780d2019420b84668c130abc3044e2b8bd238aa74dc0631a6538ae31c8ee68c13182473b4e2389e639f2304c2af1c56182423984711a4a01a40338063228e453474d8e231d1e16640da4e9b80ca3a6a715c609228a11c40328e2b055e451c8a68e9b9082438c4504d2580ce0194031801f002e34946d980fd1c36363415580de9c57026404b806900ce13a42c08e8f1c5238842778e2a9d1f3a6c74784f11d213a6e27984fb1d35388e03480671d2a3a242798e22a29f420c39b514d80d2019c2f58fc8a29701a473051499eda18aa304d1450f721f3430491470f4e43842e085ed0f62452c1659148a2971ee472782cd0f560af408484af022a1ce43da872b1ebd452677c8f6d9eda1e728a3c5ef21c1182630490fea28b17a487f5143802e00842a7855302ed45068988ee0a27f01a403385710a2d44f63d282c50f5544ee42887fb019a1eaa89cc4531dc73b8c216513780ce01941258296a26b01a4033913389761452898c7210e6d44be033806505ca0a42896c40b22563b8c770512b819a41527b7c6650dea3dbc1ac512983fa1e42323c6470301449e12982bca24b116c07b5123826e3c7610581808dff027c1ef8479060e0ec41ca8f1d0dfd416682c80dea2431bac37f511f8af2130c2874f79843a3de288ec3c522370c4c1d451198bea18c2087c479021d0b6e099820d05b506ee0fd81baa22f04a405880f0a22b0bc415d511386421722888c2030309168e029835308760e3a2cfc59f0c2e168a887c12f01e124c6498851d125d44363c0874509a9442e2b885f10c5d44262eb8600a20f105c882c5fb0b913ea61c68fa90721440e2d782629e0f17d417290cc8b5714842d5874909ae169c2d786030d8f3c1c13145ab8d8e1e1c13185ab0c0544062d6842b09b543fe15790e0a1fb0e7c1e750fb8976137a87cc5fb08c10f3630c861707360f3206bc25101ae09b287bc49d08f943d62a9808d03e543ce19c834900553e4600c8f90a1e30c043b6c2230b1d1d1e3a3876ca1df17ac87050ed8d8a098a7f5cfeb00e143ae38a90e98e42114a78ac5f11e29439e0918fe6a18711c486150e58c8217a430650e381ce372a870c6410c19437e2aa8634a1bb16cc38e842ca1b712641e650d9847e169286bc5550c51435630f81f2a1a70b3475650d1881a10ba777c5e71ddd433e20c848ca19b18f4319500587ba4012865c5db2195195632a8798a18f431c13e50cb84fa432630290c78cb61e2a862c49d08fd430e2f6860e9e4b3c9407650c18b4e16b4228414b829605342e450bf80be04dc32250bd841204cc33d41e383c6023a85dc5dd0c5142e610781e1216f050c0e750b59ae600dc6cc47938f261dfa859c40d08fd3abe29084dd1d5e180a852c0652149418e20f9062a1630ebc1d68d46a15f163c856c6570f0d42ae3c08717085d42a67ab847ea14f14fc2a283a8a14b01a4231428187ae40041ae427984f216ac14050a38bda3b9a850c02f075e02120ddc1d7037519ce02880de8377020c33981baa13f142c0cb509d8432027284dc5450a714266052806ea12f030408b50958c921982849c03100dd424602a802aa11f13142fc85c88d6b07ec11286b5037542361f184ef06b507ae0f5808ea117048c310508985ba094c15d4f0b859a3c2a843c21305d9421638a90839d4e189a840ca4f0592273a83fca45059227125bec3f916f941f62508efca0f712d426b5055881610ba80cc4ff0e9e1d0a7a0c4b51e813dfe2568c9b8e7e1e72476c7190f31184e157861291d3059413448c98c7e183245bc41f091121de2e5905490c710f42e184de8f431e8445b901911da01ec03f88c9093a414c40dc72b0e7212b23d0c87711d2172c24987a120a91fb620c86d48f43151c64d849310ee23a43d087ed05920b1c40d88630556034c06c8115049a3b1416081430a5a3dfc0154c9b892621dc47485cb193641563208620a08f1504310503d8c7e188281bc5490b49) (ReplayFast.packedGroup 6 0xc948cc530b83361452984c2cb217542b695990ad24314c1e3c3875309fd4c162f8901ca607033486852f58bee4bd2980c18b0a294bfe28a819d07194bf6106869ea5f70dac92352f98bf24bd297bc54909cd4bd61b58514a5e7127483290f6a5e31c2c38d4ed59daa1812977c61f25db023c09350c5881a4312975c16f09cd1aae2f0862885af1aac16b52e98486176c13d52e7a59a0aea972c4a122594b8e2ea85db0bae2bfa486c2c912194b8607b8290a5bf17a480e52dd9ebe126c83252db82da09b296cc4131dc147de25591f709014b5e96a8a89093629f296ac4a1093a29c2969c06300d20264968c40707154b3e15e92cd84b2096c01552cb864600aa964c5f320394b1e15d85310b91407631e901ca58b152426f51c1882e125c8e052c38592283a960c49b20ca3a72795c05d1e554afe2398612a57b105c8e04e699cd2395c1d88d70a5770b2450152b985ba094c07b829a8d8f1b1c30252b7894e459295ad0af1eb14ace2ab851f0b19485e2a792169d53128475452b1833a144a241c10909050bae12982eb05794abe25084aaa55b44643a4878724314aae39687251dc1420e2ee85570942420a954c7250e59497e31c925ea54f03d423552a58f163a8a951c109090940f62a5903ca46b127491a52a1823e0afa94fc1a10a254a762fc84c70b914a6e253849d17bd064e2e185bf0326146294cc4a717b14a5e2e282baa52b3d6c30252938982057427052918bee1722947c0c708854a36247841900aa4a2e0288442a5131274396879920a6482e9058f08a50f190c86c5285859227aa941c2c913614a062058bd4a4ff0b244f8527d864e3ba291ed23d0c0149ee066842ea4bb189c92e84aaa4f30bd415e52778592281293ac2430eee4112939c2c913f949c61939078a4df05e428a49ff859227fa927c191249d281e1648a0693f726ec4fd80e7121949b62da85b70a1d49ae2278d50a49b49343a552698942189a933c1a50b491d3e3a7877e9d6312d42eb8eb0a4cb090c2f28652a4c708fc18042a78c7e0a9a930c4050b350a9e2f782a70c19497e2f4862ea4bb0fd42aa859aa4b70fd42aa85a0a397124c8e55113863e444a92cc55520e5279e16489e6a4af124c08a86210b72122292ac3ef0139494e129925185ba0af2927c5f90e79442628e9108a49b1c7421a524ba1e6137a11dc23b0b4949261938ecea48f17dc28752458b8e0af2921c38700920e3a8f6c31323d947568ea8632a48320141628852a47f00ec3ca51c5a38a118a91ec7810e563a7291dce9d12e148e625090e2a46f129c23e4ed3895a3b4c3004f8f887a10fc1898f8ea46b12845e752338baa404247ac8f51196128445250658e56419200ec027003a037a918c2c5167948be0128116a45b090c131522b86824582914c15123e5489e210802aa44b0334787522382124032910c5b50c5d487e31e862ea43b1c743a5521b86420c4c26f414d829a050c27050158baa405490151f18a3e481c8f88798a433147c8845217868243ea90ac32509bd484e25d850ea423155c28f8eaca41f16c4217520d8f02181a905c2cb02120af2827d04f2405482612082bca40f17742ab862683c306d40f081b2973312742508b98a40b12746035203881a43da900c02b04b647fe21185c8a3fb08ec2cf4ee9881a4034774842c97b7129c5ed5077884603cc83b51fba0f21e028fcc0a91ee147de3948736a07b172c81e4f0d9e1a10d23c9c7930c0947d625084aca3e708e40fb434f86860f420b9c34f02e613928f8c7831eb142ee2ab90baa3df13cc75451ed82d213928f5c16909c147a63c08600a3cf0b1459846ff80661bfa785c5e11e153ee60b58fb88c9f04ac3274f4b82563d2a7d1c0b31f451e560508794a033146c80c510d8a3a44328bec5dd22f93dbe0538f6e837702840dd4f8181523e0285ec05f21790a0605382808ef704c43bd4f7d825e3df27f9c3f11fe51e3e1ed878ea33b151c8ce518d80be4632087c12d021d43f624890fca20f173c8834fc781463f1a8f2c2130139121620984849fc3028c7f051d78926475a8e3c48f238d469e1ea91a6a2c312648b051e38176449288cc51b20f5427e10f909ea0c7124c8315071855241c2885c63d223141362a1904c9d6718ec8854705842e3aca1dbc3b70e0a15042a387eea3c301340bb51df89f6191a8ecc5ad0905475e08a848aa39704548e4c4890b8e0b028e1c21b01391c261fc84aa8e0b0edc8e186172396409438487050f061ca48eb854723be47641708633059247228efc61f022a122424591dd8b8e476e29682c0a3b30b2403d807f0fea414c3f251d78a8e0b1416487d8a3ab170415d51d38cb23a928e8c5470a861faa8e7c435239b10b41309100a397151c16487e8a393174c2f885e90f421fcc28f8602a38f04548d647ef85921fba8e1c2c90a8e15143ee473d84a60a4a1dbd1c3238e01fc03c83b70e161cf42588812a38f150440f854510020fe440951c5a1f21ab28e1c54510014706236843ca37f17ac87f511985ca44628dec5c50a2946ee25e854309c1429e8538538a37316448568606a36f093415e46479c46191a888c13b222146d62f9841f08c12d26290851f169146ce4c28953064e25723bcc02f0ef146c626e87470b1d46be09b820902fd46b620c8488a357131c01551a9858a2d32754c5d51d52))) (q (q (ReplayFast.packedGroup 6 0x19441c82a31b99356e03480651bc1346603480651bba4324a07806500c634643dc879f05e20aa415182fb1ba2204441c8dbf04e608240528d5b1afe00c403886631bd20f8485e4d5b818e04840808d5b0d263cf4876540f80ca3722864c06500ce502446685d91b5643241548810a193502446690c9054620e284ad09500e1432612190c904fd50260338065003e005ca04940f1b6211cc3dc888728220ab440880df019a35e2a08d40f00ce0194a048daaa81f4564a078838a81350248ac8838a8135024a07d40b1136503607387b8a81711c48525409855e01a40328dcd1b8a13cc8df88c6a15742ac30054078a9a190c11e859ca80b226c9628325068a3b3c4435403a0d61e02a00c06900ce01942fc93df0b8a0a6a9ffc7e710ba4ff681681c9252d40b62a3902ca033177480c4f6f87ae3dba7c0c2011f014f5624993d4a45f1504917539b811a4e6a9c5c493271543f62a290fca3db124c8f641618aa205829fdc0b301ed3cd627d8f351e394fe6117809ca7ef137c94990f2a7eb15542c653f384a209aa9f8c5d920894fbe0a884dca7db0b9c04e53eb866e0d1c96653e99b2a34ac07e8dc8a7cf127477c40f381e60a5a8afc3df08f2457a9f2c45d276d08d611a85730b3d4f8e2df85c1018912fe25f833d09bd0d462a4835125d54f862e285bd0529142628485c8a7bf17e428a53a386a24e8a260c419083a045a0b0c4c102c213829eec05301bd4f6e12b811697ab4a6c5ea8bfaa7b300ac08892cea7af1084191531b8bf64c6a75cc1751d714c5e98b9202a11f092c847522f8ad214e28ffc5f723fd396e2a484e09caf48bc0e74e459c8a395c3128e5aa7ab034c0898126a3db044c8f653d3841e085429c53d1841e073a9e7c05509bd3f1e01d8fc6a79b093413553cb862600aa9e4c2c9058a2712371c2c7058a26aa370c2c51675158e2b186e30dc14f1e18f83a8a78b03dc14b5301840a0ad49805379a5ae2a4a882c24b22093cee79d8290a503393473b86251cf52eb69bc928117594f062e091352599431e2ea90c71e013ae675c93af27814f0e2fc845d0b914f06069826aa77f2d142508b30a77b02bc32753bb852e4ee605f85c8a76f17ec8ff53b581a600aa9d7c24f04a200aa9d1c33d2745117612a93ae88b3117422c85c8a767107c9cc53af84ae00aa755c5d51d5519762ea865ca74703749d74bd589422f525cccb9927454ec624d8ba2a75f035c136824f00554eb673a86251c954eae46888c1093622a29d4c5fb0846095c2e453a7892e3a8401580d5087d2c9659282c514dd4e9604690daa7472e6c2538ba4a67f4cfc4b784a712c54e864bc849b12d94e7e2f7939c816f02dc05c85c8a6fb17549be539d84ae0a4a9cdc4991fe94e662498486a72f09141218aaca72b12f48f5c54723d54e4e42e84a110a93d2e09d8f4aa3db109c24442f789f2194a0b9c1c9239647b42e681c9097a151c29e853907de0bdc2e0849902e643d41ce93531d964b3489a8ebea3db072425e85470a7a14e41f791ed07514e4616f809c85ef0b0415d811505be027401183a91f420bdc87a538f8baa176c581538d8a3a148454e538b822a12329c4c1dd0ef145362ef914c9dbf129c76f5387a5c618025e9c40d08162f4a9c2c2c9146d4e0e0738dc89dbf104c76f538194420554551537f8bbe3d54313537d8bbe178456d537b8dfa1c3a954c413255142a62ef84a7082642a43134f219e4244629bcc40d08262e829bbc497087d4c06057869ea35717dc2e484c5898a46aa263c4c7260145363908ea70826129c229862b01c245329bac11505794dce1b584c50a294dc6206936f894e482a9b6d10d15194dae19d84429eab3d5422953698baa482c3025367881a482e3c0877f0e563a9c905847e8f2717543c95181a302135a9acc2a324c54a1e2a58405250d498e3219262a4673d449198798a1d343a43bf4a05a6b228129b2c0dd26b941be236906ea6c7056c0b5802aa6c317e40c884c506ca14529afc0c726bb0aa41354f57893a43147ab8ef8a6a7190c9a9535b85922a629acc2c9150d46063a49180a6af0b2453352758bb649d29aac2c913f14d4e2a58eb4a553179c07392a88b67179c12185b2a6a3104c954d2a908fd4d3e1648a8aa69b27c41648a72a4e749cc53f534b94220b245495209859648224ffc9ff15014d2650c82c915354d1e7bf862a9f7701447dd503d893240f296acf9505924b529a2c2c914354d0e1648a229037206c74e4f998bda11c47cc4ee3864e3b8c770461188e218428a7d14f09594d0624e84a117a53e5624e8f94945b177c2f08a2ca67f12742508960a67b0b2450a533b855a439299cc36106454cde00d802501bd4aa69548452a66b18e4305533388020272998d3172165433e24b8115219d4cbe24d84aca557104c24d92ab1ebd4cb62d281a7071506ee09d81ba8097012c06f52678a924b14270837f24cd43ae20590eaa65716fc3064eab9d56181280bc5d9202d4ca610d93278c7a18d2992c0bf01f145068a084aaa6474aa474e532188420d8c191525d8e721e5c92e531f855a40c298ec16d09c54c6e21085c8a4470e4c9115011893a1754808872d0f3243147848109059646da98ccef723314c5e3968719233149762ef84a124b94c5625092068ee71cfc3b95313a5da4c460278126a61f104c24d8ee0a61b) (ReplayFast.packedGroup 6 0x19c03286050f021e1c3bf87530d9a21e44438db10bea1fdc2f888190ba616f403380651b5609fc13c85af059618d42aa84ff0a3a147c40a92671039221e39085d308aa17d43fb85f11032019427d84f909e6374a43cc5f510f21fda440c8730bea1fdc1de817b100e01a403380651102221c43c8dae910f05ec1de8873110217d43fb88070ba618143bf86cd110e16c4226827e910f174c1de817b100e21cc2fa87f70c0a1dfc3908ee10f4922062fa87f70be2206440385d300ca220427d84f909e618043c0877f1ba6113413a8652910317d43fb806900ca377c43cc0e70f4921ce02c817b100e01a40328825094221cc6ef87a501ce452c15187f690e701640bd8807104a12841de806700ca21cc6d98e29100e209425087a501ce1fdc32e85f909de2062439c06900ce219440c85130aaa1972432c4fb23dd149e03282771b950ef60bd8059077a208440386090bd2128441243bd82f6149c1de88650bea211c453889100ca007c00b87c901be11d407380cd1afd217642e88f090cb05ec29383bd10c301644088891003e005c3e480df08ea03346cf43bd82f616fc01180170c1217a44288493273221dc1de83c30a860d4a1dec54100d2018c1c583bd25a5214602c93ab0942127444b48398f9a12843d84527a57e149a368c063047e019c0d88017004241cca03854902ed149e0bd88a710720a8c42387c900b2090c368852710a121761fc887890b301a403380651baa36b427d8dce90a318f431a82e122e1149e2f888e70c7a0a8c42387c901ce16d42df8851093622f42478527090d2146034806700ca36cc6ef84f31bd91b46453884701ce01642e985bf00d2019c47b88110bfa144c2aa862726fe1e6420986d1117a09f42478489059a0454435483982f6229c02c8099012e01946ad88f1107223dc4088dcb0f92039c42385f911ce16042ab8e7e907305ec45385b500ca17d431e8847107212543e4862101ce450c2a9854f2006369241cc5f5108e17c447388f100b20264034806700ca21e420383f91cba385c6e3827709f6392c3168e74902323dc25088a68f7320cc250884882f705ec23690a482f717cc2fb85fb0bda174c0bd88e71042211c121805911ee22440348067003e005c3e480df22e21ee483188bc8f73033424e9303081a36346ce82f70e2905ee2f985f70bf6174c2e0805902f6200c41288190c0a1ee4831880b093a4d9a3dcc6050efe1b3441287f7012e01a417687fb04920b34755827b09e213ec741417b8bf6174c0bd882f0f4e489441a82c520c620a20bdc5d300b218142f985f70f7205ec40888390f021c5c426889526061f32426c49d1eb520e62e986050f021c5c2de85b5110222e43da80cd086a0c94962935311620c9c43948118b6a418c24982c510ca1f8e32190468f7322343e09225116a0b14831886082f7174c02c86050efe3a9c2f9851f02f622542ab920721a612744289063110105ee2e980590be60b14164817b10de1f348319225118105ee2f985f70132025c2c185810ba618143bf8ea70b7a16fc90390ad093a0fe40bd906327320e7c426417b8132008c42c87e30392429a02cc099012e5024466805911362174463817b1196147c46188110f7217ec2f9883911a216042ab8ead21a60b2c16493fe8f735024466805911362e4420b888710ba231c2eb88c31022107c45692250f71230e46185c11186171c5c8c059113601a4032846a91875024466817b11962174463851f0bae180c3c087451e2e2e444618151223136fe2f9806900ca1f9e20f846a82f71f9c41c806700c60a8c0bd47e780d2019c0318d5b1b7e0e3411f81b1064a0aa4408885d118e502446682c9221a1f9c0b488c29b7f356ca0488cd10ba231c2eb80591136019c031846d0f72221c11f81b102a20aa440880cd04861b1a6adc06700c605ea42ec059113645ec8c3417b847e06d202cc17b118e016441c806900ce4f7c151885c80b3503402c4d199c2613662278e1a82f701640bd82a309b1217603380650f3f17142de829689b3019c03282910596018c0da9409119a44bc11f88d12422232a1abc2450ca509ce1258b9082f71ee4073883880b30164a0488cd0bb201a403386050efe3a9c0bd88c70a26155413988390bf2500489a82cb118618a429088d1227e232a139c06700d205ec46385130aaa502468c844708ea1ee446685d90c0a1dfc390827282f7502468c844708ea23342ec86050efe1c843c0871700b2432403480650a3a147c27884f31186232c6f18455280a1024209852f02f509ce6e885f111a23b7c75582cd115a471c42e417b915a123c2434059a81223348648dbf1f92231c6ad84fb1be2016413982491d5a217480e88d080b33f244638d5b06ae432427c8dbf02f6502468c844708ea1ee446685d90c021e2434a87810e8a01943bb8409082a104c456848f2822016408080c708860dfc6f340598f3e01a4031805907ea503c7e29095006a1364461834507153f1601990bf1f89504603280631a39503e05381049be33f244638d5b219213ec27c8dbf04e2502446685d90c021e0422380650bfa374e6f8862d1ba637b413984490eed3f266df94091a32111c23a87b9119a1764300877f0e4201a403385130aaa37442df85c10be2234476f90d31d5a22b442e82cb091e121c29982ba9ba3019c0348fc89b7f)) (q (ReplayFast.packedGroup 6 0x3e8496942d9858a4074435413f827a090c076863d01ce05ec86582cb0c6504f6076817b203a3c1c22587f681db05ec02c806900ce0194076813d0bfe04fc752877f1d4e0b6441284a11ea21974165855508ea173c24b82f70fee0a6c2e285191032481c3f1881c85ef0b6402c813d027e20943d284a11d4a1dfc39083bd0b623b8216cc0ed027a04fc0bd82d905ee13f402c8ea50efe3a9c29384a1240e113432e88430aaa1b42293c2a3109113f602c82a30f722124420865d0aaa12ba27ac55121f51136752877f1d4e1764034806700ca12847a8865d0596155414d82411d1e113217bc243077a0bda226c06900ce01947108db309ea113432943bd827a016409f84a10cba1554752877f1d4e01a40328063077a12bc3e092070da21f0a257c06900ce144a1decea50efe3a9c7a882d3094219743c4873f0d2a1b342ec80e704fe346c6ef886507c6191ca0784ae85ef03b409e813f0f9a3a943bf87210bb217fc0738475077a0bdc42892d911810ef6204841910a2114a16cc0591d4a1dfc75385ff00ca0b641de84750f9a039c4148dca85b30164033801f09fa212495c82d889fb3a943bf8ea700d2019c03284a11ea219747308e1b0596155443282910a2621021dec0670942149c7a8430f898640b209fc0ed027a201c454813f00b209e67ad8f00827f17fc4288475083213f209ec13d114e05ec870813d055e229a09ec059027a208441284a10c1104f63da813d01da05ec02c806900ce019413c85e70486039c09f8609094211cc44a840b019a44ac6be8d790e2a194c25984f90a2a23aa09fc13d04f2039c12187b501320164034806700ca018c01188f7102221843d88dcb1a3636cc6ef8d81059a04fc17d80cb10d60cfc6e091c7075237b40528de509e6401213cc13d02f6016413c8811108e019c03283bd05e20c3c14d427980b218243dc80590c12128415282788f6b03b402c801f002e037c3da847310211ed6076801f002e04f406f843b02f6016430488f7104204fc423917100ce007c95c413f8bbe2084034806700ca090c0738db31bbe375c18287b1059a21ac8e388bd08263b7c9bf872307c63cd409f87768f63177c32a8f50877b01941de90e3108d0ef6410806700ca0a5c187c25322e109e60338065052e094c16c413d84f20162076c059061e03b409e42798f9220e4304413d80ca018c9f488391ced03b6187805900d2019c03287b50faa1754780877f1d4e09e42508f511d363a347128de91b3e0ef4104844d10ca02b409780fd01da04f47e142798faa1ed478087810e2e0c3c40387ff10a2235c43e87b1019a0b14217840904f11ffe034806700ca018c7468e251bd234cc6cf865d0f2621941f1835d015a04bc07e86f51d8e03ba3eac7b5061e01943ea8807114e182442888d710fa1ec40668d7f00ce1ec406682f1054a366c8c88d8a8fab016403284a10c123a6c6f48d9f01fa1f223dac30f104a22a402c87cd055e23dc75287810f121c5c39f912b112a235c3ea430f861e20943da87ff11ee1824414c851238e0b623ffc8a900b20b14752886f0f12471c39f87d590a212b23dac01f002e037a3d5d0670dbb0454922430f803e005c06f817b20be214430486dd100e229c18787928a4f149c70d430f861e0ef4419430f80ce01943c982cb0536094c18746dda0be214436e860900ca39dc3e48de901ce0a8c42346dd80b2177c94a44fd858a09e220ac0ad082a114a276c5130bf911261c98536877b019c0328e2504ee37a213cd06710a90916249848882fb0b243ea417b82f60ef42e9929500b105ee13c8059077a05ec0be84490489112e1628828889317d4224844b1066126c41a444b8c7a174c22485b508961ec444b82c5244a215443e82e123aa125c310849f8a5218d2225c49b01ce1ed2224c5f50b7e419c18782c50f56039c414430f858a2152122c27902f61124454830f0489112602c84a104f20b64187c17b10a20c362df906685b30b14437417d85b201640bd817d0942214413c85bf05ef0b14833886e85b305ec13c817d115221442df9067048b0b149c9417d84f20ef40bd82450bea20cc12185f1114218f431185d300d2019430290cb0f0e1dfc16587530d9a18d413f855502fa0b6417b830f09da378216cc1330b5a0c3c1f0830d06b21bd436e82c505b10c3e2e985bd00d201946ee8dc509fa147428f889f24ce2292122c5f50be209e402c83bd0ba6126c24f8245108222d41218ea521961dfc366827f061e102c224844b11190c3e104872108aa04f4329830f1fd1091602c849b077a09e42e987ff0c0a1dfc366872108aa0914121827f05ef13e493a42458ba617d4302877f0e42115441a8245105a174c17b482d80ce019432984eb1b69205642183f9105909162fa85bf048a419c41447ff80b2126c1de85ff02f601a403285ad0b6211246ee87ff089611d23ffc06900ca377431e85f50ba616f441a8dc51d4a432c3c382cb0ea64c9c2aa84fd0a3a147c45892671171112e31e85b50b7e123c24386210a8201a403280631a2e019c6d78099002e00841cf852d0a8e150c2038db9011e05dc6ed8d591b4e029c01781d91f3d09e602c817b0b6a16fc04c806900ca201c439863d1102126c40582790816112c2248803091e121c3108541103a0e7c3ff840707f2376a13cc17b100e21cc1de863d0ba6) (ReplayFast.packedGroup 6 0x345e2b48ffa9723086c7a748f79c8e13cc70748d18a86137a363c1fd09e61b1a263c5f7098e4dcc01548cd87c6477a465c035060e0ec48ad88c9813e01c2463c2a3032206ba461c63d27da18ca460c495088922e61f18137060a3cd201cc205007122d60a581ce91630c2c1ee835a915b269c44dc2c51395225e03e807b1ab91ad609c81d30d69225603e81fb111b074c78c46758dda19d2439c91b122e128449247db817603da3c5c04501bd0c661f6831906e11ac627891230d621d6c29146c7a0120d6c32dc00f00261e42308c54920e513f62a184fc8acf0f942b3455b80ba017c13f44e38a9a07c2251c55b0946189a218c0b301f10a8638b912a84f310c44ef827913ba14844ec851f13b60a841a8c54321f50a8621889df04f2277429084e284fb02947b2807084f30a844cc83510fb608fc321827913b217342a492c520e616942e185c50b7a100c16289bd27224b1a13cc23f0542266421889df12021f6c28e89db04f226bc15181910bf24d840da81af008e1174162829305ba26f213cc43113be14744ed827913a6039c1508999048610c44ef827913a6176432d827d05963c54308465b8cb61e2c75243518862277c1a889db0a3a138e4ec834513a20c9413c89d323a63b3a1a8c3510b9e1b1c4d784e30be22784321887313aa123c82348738862277c780877f0e4209e44e985d91dbe2402271c2a113320d443ed84e327d61102271c6c7135e0d441a385cf10e6138c4ea48738542266421889df04f2274c209887313c23c0425392750efe197425987210aaa143c1aa90c090e709e44e984130b9e10c44ef82a113321f6c43984b324e91b1e1a88337068e1f6c2fc819108ba1b1c4ea888d1d662782446c27913a610c44ef914d0efe3a92363c337068e1f6c22e85f90b9e138e20c84c30b910d46192827913a610c44ef835113a112ee02a8f8d02ed0d4675987cd13c109e621889df04f217dc4ed851f13ba17cc30842798862277c15089990fb609e44ee85210a3e27644ed85cd09760dac28a84c7032226bc12185db06a2031c05b90f309c605443634351911a187c1a8906f13a10d4621889df04f2277428f89db06d614844ec84bb0a2a06444d785db05422664121835109c6054430289010f02033487643518862277c13c89dd0a3e276c1b5852113b212ec1508999098e17343ed834906720d44879488d8542266421889df04f2277428f89db0a42276425d85cd0fb643ec9fb834906720d4621185c92782110213cc27906c610c44ef888d13b6175c28e89d90b9a152444a9293054226643ed890106a22744066904921e6225c25e80b6912f0dcc2a48d95112e361c0d286430b49225e0a891ba88cf0f541fe4441858a26f21a8c5cd0a92225494987db06a24e9a13cc43113be22344ed85d70a3a27642e68549112a0a84480827913a2105c1a2835108ce1104059905884f310c44ef85d70a3a27642e68549112a275c15089990862277c91289d504f246d44f048958862277c150899908da24044e8922513aa124c821488d8862277c75986118c222782443c41708da1182440c05502ed184613c89d688630abc3208ec3086211cc4e8443193ae190430685ed13a60a844cc85ef135e43944f084a1225a2402156c5ed0c210a8621889df0c8210c44ef887913b20ab487289e1054226bc3068ec30bd617b44ed89d30a36277423989d71202274425080e708164dfc2aa887d8a8241ca43cc2ad02da09a42e085c50c1a185c27044318862276c28e89d902da46ea218c43113b214844ee87db047e0aa493185690b3e100c04e821d10ef144c1bd81b490e715c42e4851103163a82218c2a1135e17443ed816d0976138c192834906720d149d789d104da031c75187810e2e10c4204840b0b9217dc4e942a190e6277c15085ef1fc63c14028887713ba092c3ed931f13b2146c4ed936103224d8c7d1829690e7092c14f887910e6276a43cc29f04961f6c2fc8191052e40c49b0826902d63e8c9b1487785422322439c51d20622762437c0dd1e0909e613c8643093a275443789bd058a2664249854120d921be25089d3093a418c4ea486b8b8e170423248658ba2423a430c4a9021a1a6c39948558aae147c86948518a8a21da412c55710491d1e2c6874709a9210659f82cd15d520d60c885f91067130c288482d9d4210f2414c3a7090d209688c88190e8a0b2c3b590f0903b147c7ac4819a1763d0c88c4811855e46fc8ac8e9f035d202e14e8f04900f02a41ec8f188fff01549e547fb8e721e5c25585850c4d1f562a690428fa31d949788ece8f9b500c78047c189f613c473144338e8a1c5c26e8261086519562f086551df11ee615e85bb0f6b151475a46d3824a1882368c0a9044e0ff438986c28c730eb48d145b1842e0272293c3dd06160d6228cc1311f7d13f625e8538889b15ac2ce444b8ad614e21dec48f235904fe17a8632827b03b431e817b027a18cc8b78806827b03b409e8e2b027d0b6670c82771c9904f609e80ed00b204fc304849b05b2202c1de87fb092621dc2a382c70fa10ef60bd901c85b30b64073863902f618cc16585e7048609f4369869508e604040bd82c5203a44ea09fc13f01da0b660bd901d227904fe09e85e701da05ec073813f10423a943bf86cd0c7a18cc80e82cb0ff6092413e413f81da05ec09f82d885ef)))) (q (q (q (ReplayFast.packedGroup 6 0x17c05d8d3900f63b2433f867b0d023c7c79f87030a0235542b383ed1a9213ec896877d87a60d6a2b3c0bb1a72003469e8d4b07a601ec764805f0d021c0c2b384791aa1159e1e9839906160c1c89f8d488a030f4c1f883ef1a9235446a584790ef9117e2b38761017634e4095800d1a7a01ec05f80bd1d92317422f84e90a0235247a58d3f0a6635446a583e108f21e427a5cec902763fba22fc5670ec202ec69c807b1d9204ac0068d3d00be009c05e80bf27561a0438193a10d3a02ac62e8d511e96352c23c810f056a34fc29885c907320c2c6a4845f1f913d2e69c805f0a663d2c69f53ab98ba35441f083df1a92352c865cfc90a5e432a9d0c5670ec202ec69c812b001a34f402f807b1d92025489ecd5107b20f848da8d488ec3007c923809d07d635322b3c0bb1a7204ac0068d3d1d9202ac00f8d55227a491c04e8d4d07d235246a884fb0c4a4e843b08566a743491c6a68d5107ce352c23c869d021944f66aa80bb1a7201ec764812b001a34f402f8f810cfe1cd46a8913d26a713c46a9513d8c4a3b242b3400da27a003289acd130c9a1bee2778d52801b02fc05e802518ba065c0068d490a0b141428685c8801b317405f80bd004a065c2818d5509d202ec69c8ec926ce44d400686faa26b0f8c9238d4d07ce352c6a8830b08f20d6c37886fd07311bee62e85030df6344c6aa83e309d201ec3264ec983f2007c7648d55004a4d4c89a81970af202729c9c5191aa144d69a991f91a8207fc89a509f804e009484f850b0a5e095c9c94ec99d924d4a9c9d3b71f913b26100922e8a1303c476485268a07140c28451bda37a35229b3c01f01394d4e69e81fd1a82082417753278c5e16f429b531f8266442c1428d44832709540c9929c830b082c22784fb03094bc61ed83e31a9a1dd46a452d987b6083433d5191842a4642963c2151e9d491e0539246a57345ac689526780fa01fc9338d3ea35f09dc8d74677841619da948d1ad1a91499e2998d4aa4bf0294923c6b11a253d161008f44a26b44d46a251ef8e82350c35d91eea48b1bec689522f9a8247e60cf8d42a3df067c7a28d40a27f353c1ba8d46a22f029c7b44fc987e20dc21cbc3d5060e0e5a358c6b10df7068c6a146b19a9e1ac41be8d488d6334f46a984f31a9e0e0c6a383051aa20f841ad86f71e3e1bcc69f86b11a8606a40d58d3b222e3502358c6b10706353a358cd531a7a35547e486fb0d613f266a98587227d1ac669d8fc90d6118e61838638a2d70df46a751178436018c5c88d4d22d602720c2c1850d1a445a8f4c58923f10a2e69b828b1a89477e05e93b8a37b0dd46a742ef9a860bbc6a2516f826204b48b751b59a9a46b61bc8d4ea33f1bec69d519180c60272791c07d040a19ea0c1cf230305461e8a68d48a2f70f646a850919f3a42428bbcd43050e34da8b5c13703fa02a41f78d511a9601fc1eb806122d61bdc79f8f1f0cf605fc098812d04e245be69b8ff91a7145ae185835b22bb13cc6a9515b8066450a8a6c3e11aa1452e17d8d42a287029c038513f9a8206ac6a1513d850e350a89ac2831a851e4602f86810f221c0c0098398a25f01f48bb512d80263c727f5c20b11993e061f28d508cef13c400086768df706a46a145659a7200360968d50800300040068fea87ff3e0427782010b1202a41eb86bf0d761b0c79f86fb0e260d742b283ff09423542890c19b1a85442e07a80bb1a7204ac878c2f11a8943b678e8d48a1c7467c0db49339d462bea498c931126521ae4359074a197117c2e450c989320f2a860c305211942fe6888cfb09f632f274dc05506a532fe02785cd0b9e0c4c74d4467875a119a33bc20b0ced32de65b84f109e633f265bccbf09de32da35cc6b907f920ce2b48832a14f00441ac4efb881a3bec23e4f7d81fa3df273fc54127a639fa847c8ed233141b620b9290a0bf06440da505987f212c2818c34525793fc62e085c50a1d3fa60d185149fc717048de4fc99a76134c6a34fc38052009c12e4fbf844214e27d0c3ef1f793e7e4bf83f912a93d0e7a18a6c9be3172c2e785d1154637c45e44f8d873614da7b2c51d13153d6e2e685d11eab4e3454a851f152d03be056813101dd3d0e1938a5e9e6b029c0528cd09e2b04549294ef9856611fa772c0731f0a149a76bc0a904493b0e0e490889d6b08e40bc81b09d673e140394e9b878a0d4a747c4b524c934960518527075e3492746c0a71e513a0e2e685cb0b9e392a73fc56f0b3939d628f89849cbb248c0aa89869c972efc5e4851b17892c7e58f82c514d1391e4208c189c4b17342e78e250a3e14845dd4e258b9a173c710cbbd0a3a2f0a6f8c0cd131d37a62b98f4e9bcf4cfc9d0898085af082413b82d7030537962a38de3898614e26f0c56b24bd377e70e8dcd04ee39426eec2a924c5376e15790209baf173c7f84dd5816e00aa6e9c5771ba317c490f4dcf8c7a0b948104dc185c20c026dcd07923d136d61b58577248d36ce2f885770c5d36c62bb910a82e315440b8916a9b5f4f940154dad873e475a6d3c5f30c65367e2f885770a2136760178f689b3707fc79e4d8d8b9e45726c5c49d22c9361e2ec849b1dad35fe2ef8f550c5520b624b882c9afb0c1c1cb9121065d35e6021808e9abb014c21e4d599d9e102c7724d33898648ba273c54f09cd346e24b84428ed3146c2ab85dd0ed1) (ReplayFast.packedGroup 6 0xa2a016c05b00fe08041e991e91ed242c40168311028d003e8a58d40801b024c6a4914d1aa2025469e800d24be48ba006c06d1a7203c40078271004a025469e821d032e317406180c10a06043c69f807d09d2003469b81310126352402e8ec90df1043e6e882b8801f025469e80f1043a003469b813101263524227806d1a72030c0608ec90156009462e85190d221b7c0878f2f00fa01fc0078d3f1a960d7c27481970a6a0a342e4410f812635243b0817e81e3025469e80931a92007c078810f248e497c6a68d41258e08440bfcd550df605fa087cd45021e024c6a480ab001a34dc07885190d221b7c34580951a7a04c4227806d1a72030402e8ec9004a3cbc791800f1a7e0d7c10b84e924ce065c6aa829520ea17d431288aa821f03c40498d490156003469b85190d221b7c04a8d3d0262113c764819f1a820d6492f800f1e5d03c604a8d3d001a34dc09880931a92113c764827123f235046a1925f0346066c6898d3b006601c433480f11ed21b7c2749166812b043c6a080931a9206046aa84fb012a024c6a4800d1a6e02ac10782131a7e351413b81bf0a3102560068d37012a0b0c0bf4181821e35040068d370262024c6a4844f1d9202ac10a876124ce0b0c797410fa4be02560068d370262024c6a4844f1d92025427d8d5524ce003469b8ec90262350c0498d49089e02ac0878f2e812b402432d835e80db02540368d55003e08543b0809d00da35540068d37025201ec0498d4900ba3b241e983ef0d02352c6a886df0616113c1ac4095801a34dc04a8d3d056a024c6a4914d1a82497c0068d37025201ec0498d491d9202ac9358f2e80db025469e800d1a6e04a40498d491d9213ec1f1806d030a350492f818104ee08646a2418580da024c6a480951a7a003469b820f042634fc6a2813b04ee06146a8406d8126352404a8d3d09f6003469b806d24be05fc6a082c384ee0bba036c0931a920f8c04a8d3d09f6003469b812900f60174764867f0d023c7c36f8181058635042b38f1d1a26004c002835f01ce01b2161c00d1a6e025469e8d43012635241f181291d9201ec02e867f1e3e13ec0d291231a7506060498d4907c6003469b81291d9201ec04a8d3d09f61d8a0bfc0931a92003469b80ab003e491c04e8d4d07ce35443bd8d4a812b024c6a4800d1a6e02ac00f802502fe0254923925f1a9a35041088f77258e065c1f38d551aa209c46a58d5309de1dea04ac181001a34dc094807b0126352476480951aaa350c0d19134812b01ec0068d3702523b2402e817f0302025476380931a9202ac012821f032e09c49c941818126461a0bfc1090126003400f817f043e06041e9809c83030034049810902fe087c3b084e9001a34dc094807b012635247648d4303461934689417fa7c63fc428785c30189024e0068d3700ba3b2462e817f0302024c69e850b1aaa354c1618d3900f604a48f7817f012634f40c7801f248e02741f48d4c8587030406185048127024c0068d37056b09dc6a282f11a85086610982191a8234fc92f912e830346b48bd8d4c82ff46d46a89247001a34dc09883d92572024c138800d1a6e353c1ba8d431a8e00d40788d3d021f09dc87840f19d923a7c69f807d1ed1024e0068d3700ba3b2404983d307da0fa41f88d511a9635346aa813100fe491c34087131a9e0dd46a38d530b0a119a049c0f11d8e19948b58d13012634f40878d411a9e0dd47ff8d46821f317408782110eea4bc40c08d4c812745ac68980f11d8e19943478f1f1d920ad40bf8d410126043a0bfcec902fe01c215acffd02ff00140bf40f1801a34dc07881311aa103c61618d45001a34dc76480ab004e007c078844722d60dc468984e91a9e0dd41bc8d431a8e35346a991e5006a491c8bd8d41056a162c69e8f690a160a0c2cf88448587003469b8ec90156009c097910f088e0dc4274916b1a26353c1ba83791a8e35346a9917b006a491c08782b51a8234f42c5850b1ed2167c0c88844856b00043b1410f801a34dc02e8ec90156009c9b382110426083c69e8d451a7e04bc03e810f0cf6491c8da41bf8d1a44420c0c3d51aaa427c6a5410f8d163d240788fb7222102ee13b817e801b3b24055802718ba02ec05e80bf1a7201ec006845f037e355410a82210436087c6a08d451a7e34f492f82b500be0b0c0c08d491aa2432c6a5810f07be1c020c0c00d037e355410f8d3d0a02086c69f813b1d9245740c04501801a06fc6aa821f1a7a02ec69c82211a8a086c69f82b502763b247f642c3801a06fc6aa821f1a7a086c69f82211a8a02ec69c84e91e9506fe00685011a82083c1088d3f1a7a06fc35482c309d21bca161c1bf0d5200342808d41042234f41078d3f027643b400685011a82084469e80bb1a72084c6a2820f1a7e0ad405e82c30aaa026c0138371201635446a9862509e22d520dfc0bb1a7200342808d41042635141078d3f056a084469e813b1d9206fa280c5011a26016c05d8d3924be117c03d8ec91f0219fc360925f1e8a354a280c0bb1a7200342808d3d043a351410b8d3f056a497c35a819d1a75140692f845f017634e403d8d5107ca1404689935324be15922b3d25f09f61596894919e8a03117c33b8d5288bf02ec2b2400d803e0274006845f1a8a1ac468980a505ea3502006c45f1a8a00346a18285221500361e9800d1a7a)) (q (ReplayFast.packedGroup 6 0xd7c145837104920b34071840b072a3c0486387931d561ddc3bf80eb01d2129c25b86cd04f6082c16290550f9a0cac06786830d661a640de810d056d038e06b82ef06e217dc1af828b0dae174c2e089f107c617dc06b82ef059a09242e989631e02431c3c98eab0efe039407183e509521b34430873304f60adc796813b040606f21f1c717081a151c4b19199085e489419380c714e62dac13582fd0a2d0dc62fb82ef01ae0d7c145872b0e2e0dc41f189f116522f342de85c103920b0c91182c087c71c5c1b882ef0b82102c78083e313fa4dbc4e243e38e2e492439582ef0b8213d42058b351616129c8cc847d064a0e4c9cd43718bee16fc1f192490b7e419c1b88b0a87c7419c594428b8e562e6c4f28405174a2e641f18b1b0b820a2c1659028851716f42e091750a422ed42a681c9051510165cd85bf20ce2c6c1f1c95b072b0b3412480e7218d0d7e06b82ef0bee16fc1af839520ce0b1c58d439597362e942e98f010efe1c8476f895a86bf0d7c16482ef0bee17041ca8a7314ae102c780837114fe129c163920b14890e5638b83950b824d7c82a439586be1c5c2fb85c116d60dc45e6935f21a10d7e06b82c90e2e17dc2fc85eb0b820d7c5398b9b064e4d7c21a435fa492299c23a895b01ce0d7a06bc2ef0bee17e456983e31eb21e043a28717072a2bac06b89b5059228c423f8ac52492101223fc5c10b7e037468d826d064a4fba202c5f915720f8c17780d7136a3d643bf87211d4e1e042fb8ad30ba60dc4562840b0e561c5c56f84a721a211fc8b28f09082a0b1c97e40d78bf20e5457582ef07c63d643c0872b0e2e17dc56980d7158a492455c85f9158a0dc4202930d15bd10162fc85f715a62b142058371080a4e6a06bc5f905de17042df80d7064a140206bc5f90b7e0e5457582ef07c63d643c386570f021d142e080d70a03346c06e8a31058a2ab427ac30f0392155415d82cb1d55035e2a38dd70bf20d1c19b84dd02a2190c577845f0392035c556445f8a8e37940f885550ed9035e02c81c70056035c1628a30872b0bbc1f18f590f021c5c2fc85f715a616f490b8ab9072a13d456243e38bf216f41f1845f15d613d61a288d089a3125c21f837f1a35117e2fc83e30a422bbc2da845e88cf15343218dd688bf125c3f143e38bf217dc56982ef0b7a2b1478087810e2e0e5455c921715d614841f18aee880b2b7c1c9923687c74a1c55c4395881610b4192832711a22baa1b8c5bf20d10dbe1638a4485df17c41778a9306e217dc5f085d30b8218143c0871725b6031c06e905517710bbe2df85f106de0bba1b8c5f10bee2f849f885f118320dc45dc839515260bbc1648a1107c60c941938b85011a43f21f1c7170bee17c45f08ecf17710e562f885f915e63a8c2f88c1906e22ee417785bf0bee2f842e985c10f020e5461183e31d5e0c9c8348b8487c71484205815104da031c85543958bee17c45f08bb908160e5460c8325064e2e142028ed8872b1c5c2168bb886e317c42e985bf0b820bbc1b78a9301ba09b40a88d1b064a3abc611928d00b234cc2a08d1702860f8c9e581650d4e4f521b7c2c520ce2d1a177c5f10bee2f842da82ef0f021c5c1b787e30be2117c60c839506e22a4c16484f51421117e2f88c2317fa174c1b88a930a42117c5dc92251301117e2f88371152616fc2fb8be10bf22bcc5fe84130ba60bbc3bf82430ca60e543c086c51a36031c06a826301f2260426880e71bb10e562f88bfd0bee2f84177837115261e0438b836f0e8a0c948cc8bb9072a308c1a28c190592148426e8a1102a208e48ce83ff858a2d1a1cac5b50fc50dc62f882ef0f021c5c1b8839487c716fc45143958b824d721b8cbfd018e03748688bb886df187c24c8497170a2ee47678325064e43ec60c435f855203ec6e442ef8bee17c47528be08587151c0e4853c85730e7c7ef42b59cae04649e6428b8a7a0b041c992a28433154c9d241bf8b8a16f4149418587b204cc3a04181844202720bfc06307064e9a087c3d901460ebc23c810d0d421a743818671072a001c0424093809e4f2a036c98b131e44244c2402d8b020fbc29e400f81164f62001c5451ff50006000802d1aa100060878d3f227a01b46a48069001e000c69e81fd0d62344c92f805b012619ec03f8d4b07da027410d8d5502fe13a4000417f800634f49a987a0821f44f400780031a7a07f43588d1324be016c03e867b01271ac468980931a9a198c04a8d4700da46f204ac0352285024e948806da29a000c69e915d001e07f43588d1324be191a001c003042e34fc10f8d55001e497c6a9858722423d1c69d400380ce000c6a68f311a96024c0368d488127000c6a680671f1101b66a880031a9a019c6a9800f0d62344c04e83eb1aaa13bc100878d005b05fc6a1400380ce003c11186b11a26354c04e802d012635241ff8d55012a0fbc0cb8d511a9609c40369177089e142429380030dbe19a48a1402d8d62344c6a9800f24be00340c08d490a160fb41b78d551aa2352c0c8818b01f2043c0164181801e0ffc2bc8d5482ff4c7c087c1311a6d03c61f7919081870f5c7d540959aaa0fbc6a58d5100fe018492383d30282052469d8d3f03f62234036916e812735042c5925f012605040a48d3b1e8e34fa049c3ed1a9635441f88d5524be00340cb806d005a4912036c1310266) (ReplayFast.packedGroup 6 0x1d8e03c805b013e45a23b0cf3b01e91d1e46187338afa487a381d399074a0272380c5771ff614fc2a387048df7124c08a92ec8df30fac0c092628de712f41a092c48d6b14f429b821b0b01040e2ab8102887b125421e46b3843a065a358c55709c90b9625a84a885170b9414546a9858a2732350c63d1b811a7620f90688d1f0f5c1fe467580760cb433a80848d1b12cc2d390d70a711a2e0df85108d072a8c340c2c516ad19de06d843b2595165e20585d92155164e2cb85930c4119ce20c902e8ce3099c339465b8be218ca329c4d300e6454c198464da2860f5c803464780a2013409345b1a002149a2b3c0b9244d15962a68d8c8a3312748a7450f87de4472284cbd5184914162a291628a0700a40e7821b234114062908eac89eb177c7bf926883eb151c0e481f489cb0fe42c644d58e8a1b1488184d689a34fdc949904121e64baa11dc6430a9a08ea25bc56f1f9912a619384d4890309cc028880a88a316a421743e386d644ca1afc16504e50ade2a981f68517092c139829d1ea60c02101ca21141e0fe44ef41bd80ce087c92a40e58936206a036c61706010036072811900da00349f4829100ce045c84481490b620e8c03b93d881cb0a2c12b82950bf20c6408c806d001a4fa41488067023606840c6819d1e6202741f781bc8073083479e400d85160464783915908ea173c036810907260a44033826d27c23c1468d849709a20e0c1898375067e0d141a3911b02360d7c1f793c30222498c07286170a5a0c040cc8371040600346d283e31a29003615b800d014600e46c142b781fa349c6978d311a5a13bc15b82ee84070dc41018451090203f469785851a61120600680a30073363c01c8d9088a30f8c68e85851a3d0f8e0538db71aae00e46e143719b8e364c07e8d288407381c70485851b52348407e8d8481cb3f9c0db815101ca080c1f183711d2a161c71f43e387c6114423fcb43058a2a3a228c81b080b2cbc1628a7887c72ce41628a8486e316142c48e4281cb0dc407282ef07c62f542028bf5255a2fda202c4a107f22da21f1cb7d17f903961f180e5080a126c1fc8b72880b0ffc54940e5894e12740728b2887c70f0c253849d17b90f0e5ac82c515490f0624d8bf086e30dc49d683c1058a4de21e0cb4725ba2cca1b8c2ef06e248c4544437197aa42b4195cbd109422fda177cbf92682303a15bcc1b093a30d2036c11900da0a2e15b907480db3c1c8ac82ef24c6379c08483930522019c0bc93e11e0a046c15b82950ba617e40d0818d033a0c04798809d0c2e0fbc0fb84e107820a2c088835f0736120474b8d771d2601b41d98b8885df456413693e105de0adc83a829508ea16d42fa835f092e0cac1f783e71bce415c1c9915905de0adc14a85f90ba609b483a8475092e110c192833f068a01b4084837120660f0c4ba435fa2b20adc83a8475092e0d7a1e1d15912ee25cc90c877f1d4e481c783897880db1cbc036870b12fe263c3b28954878325c44ba8979123225cc4818155203101b6396872f0f061c2c300806d1712147c3b2897c86e325844b1896912960fe48fb435fa2b20a44033826d022e094c8449075029211d4221834727950cae0138257276e0ea4447847485df0bbc19583e707da0e1a195c29100ce0cac2d89088865721ac08b802704ae0a542fc8fa885df21ac75e82ef08d20e3a177cebd06260a4403383c107860bbc02a845d06550bbe0db82ef06570a542fc8319071d0bbe2dd8fe6856f094c9ed428b8e0a14e2136c5bf0b8e0a52101cdef1a6a03f46d041bd9ade39bc7028e5f1c9a39dc73d8e3900f20774030820d0266201a09dc23d0601040e28d84b50e8d03ae19f88c081c7154427240d78b7e170417780e301ae03ac081813b20ce1704164936514fd040e07585bf01ae419c17781bd020627f20dec2ef0b8213d406b413b894e104c9b441039e021704209936e81d717042fb80e301d64d9453940eb8bee170406b85d30c0a1dfc07582cb0576072493f40eb81ae0bbc75385d30c5215542fb82c9061e27c206bc0e301ae0bbc2fb80eb16520924166810301ba0392081c4970ba616fc21f8d1b06ea3c04755877f0aaa1b34789851281d7038c06b85d30b7e03ac49f80e71d4a1e2434a813b064a0d1459f81031d5e2d0c0b8c56910f9040e0a885bf0ba6035c07180eb127e039c75287890d2a04ec1a383370efe1b3424b85c1020610fc1c1817104da29120b8c243059209fc75a89c48277346c0638100820703ac07180d7127e039c75287890d2a016406380dd01aa040c522802b00d60b240c581b104722712075c0d705de17dc2f8839501d60b346f3879281d7038c1de810905de035c16682490ba613a478087810efe1b5c36682c7056e1d9c13d40e381ae0bbc2df80e301d604ec83381bd04062c6c16389e5058a05c45334203827616fc17780eb01ae038c83381bd0b7a150c90a87cc837b2cfc1ca897a827703ac07182ef0bf217040de8bf5094e3c043c9813b108106f61778f010efe1c8475380eb00b2174c9ca81bd0826129c8b28f0908a2155416583550a26062c101870509f9080e2de85c1057a46ec2a18537022205bc9e584de837b46ec0b6927282772ec49b88bf481d7038c2fb8bd90b823c5c9ca934c81d3150c0e690f31fb503961628a7281c7174c82280d705de17dc2e986d70e2e))) (q (q (ReplayFast.packedGroup 6 0x209202cc01700b23a54309405980b2005c30484a100ca018c99d883880cb005c89b933b1091018e00b80590c12128422380e72676005c30490ef0132025c4758d5b10f23c1447a858111be0bd428d8e9310b1008e0bd8e950c1d008600b82ab0279007e309801781da05f40109173002e1d3417b4017802e05f400f802101be0aa4033806302da06ca010c2f702fa03b4011801705fe008483883530a8a145a010c05900ca03b417a806705f60a4401082f7047e02640348063027a05ec3d18341080e17941b8881508d6102442e82f7064a05f407682391d461e0438b842d0fbe0b2440147a381da0bdc0be874d8046005c3a68352804303b411c806700c6005c01085d10b9a05dc17d81b285ef03b417d82f701da174411f92d30e9b0bfc3da42f7802e03b411c823f00ce018c01081b302ee0bfc17b45e581da08e43d182c90f4905f624b817d257a179475a813c8bcb05f4034806305523b241c6417d82fa0aa47648d1c82fb0cfc1a280ed0472019c0318017004205f40bb81b282fb03b411f809900d2019c032806301ba202c137826b1fc60bd402c84070bca0dc440a885d01da019c032817d1bbd17963e485e51c861e9a364c20b11991796076823f0f860aa403380630a4206cc0b687bc8b530c14196417d82da08fc2d4817d11aa16a628e852111c505f611f816d11b104fe31e813e81db019c03181b51e0a019c03181b1054605440be87c9108e16a40768d1d112103b60348063071a0c94782882100ce06c40a880cd245a1b2438e8429114e03b22d4c7c91e0a208403480651d922244066922d0d921c7486888bd02f61f9c09e417d9e0a05f42f28ec905460fd402c84b10e721cec38b87830c0a16a42ed87f70f4e49ec41745e5a14a04f20becf0502f912be321903682fb12bc034806302fa3c2415187f70bb618143c0871722a23b24401817b08ea1794192838a8bcb01a4032842d081211aa0bec4af0bca05f2365c657100e16320bec06700c605f415181b482fb05f48a88ec9105e019c03187a7019a06c411d815102d2210c2d5883c82fb3c24151817c8bcb01a403185e5071d03b685280ec8bcb12bc2ed86050f021b14034806700c6008c00b80211d9217941c581b106a605440bb808d058a48b46c1913a8bcb3b2425785db0c0a1e04362806700c606c40a88169245a0b243ef80cd0f4512be78285e511ba12bc0a890031e0a20848ce91708bcb3c14410806700c606c40b482c90fe112be7828f090546211c034806700c6008c00b8021099a1b2c47885e5095e0e3c1c581b11d9222041a982190a6643d2365c06900c600841c58ed1047622022f2c8e70bca208412187c91dbe44647a0874d08121b2c91680c7019a224476493769e13019c03181b49e0b019c03182a9036936fe06e90350b8e346a6a6c24d1a99229e4488ecf2332229c6df88bc9dff123c825483980b21824a0588389dcf0f5c1ac4d1d9a3a04f246ac51f11a93b7e290851b11cd3b6619283f502053b46033806303610ade04682b69d9311b409e42d985b2372275ec24d26e93ad606e8d1b0b8e09aa74ac47102793a4e1658e429d0712d49834e57881645b2721c06700ca377a71fc345142138de2828e098b8641a26f7c1cd0581376602993109bab14dc29e821b1169218e2a7834b092a462230bc34508e63b9c30b861910c537462de85bf08e63b426e7c027003e202c7dc82729aa74b5c6a98a7e9acb373c6b680a91ac9373e05080a31c6d370e16289be9b83300c24e8c169b73487c1764daf80f63caa56ec5d915b936a675084429b4b4c6c6d74da186ca3fc26cfc5c9084f109c212802a90cb39ec2c48e38863f0c7c43244518e2e11426c8c2c307de40b2071c4bd01c5363e2a384cb038e14e26c6c585130a3d944c74d859d3e14e26c1c1c91f2d1d8e07e87629aef109c0624d5580f63e1a466c09f1199354e54984a714e5354694c8c189a9f173c7ea4d4d85c20aea6a5c063008a37526a4ce810f8238726a3c4c9074e14fa61bcc371872146c6184d45943a288428d8a169a873f3c01a8eb2889b18ec2264d41839213f269fc327249a12a269ec5c10b8a1442071c16901c534ee1cf80029a7306240d9414f8996053a2eec5dd093a18aa69bc3f90b2134d61a08a109a67117401584cb220d34c61c990528d47191435181569a530fbc1d44d2182b2059c0154d1f8b8a095c9254d1d82f6451a68bce9f032e087c27e4d15859a3d42689ca75058a2caa62ecb3b058a2a1a56ec5db0baa2b72607cbd518211c0626187008177082405d4bfd8bbe49a25e8c5cf20d90e5e1d683968acb190c2b24bcd80c642725d2c3d71f9d2e6e24a936a96fb0a8c6e74b6b8986367a5b4ce251d05138e11e84e2919300bc4644b338bee4dca225c541089523062a588c09573123c81d4a118a863f6a44bc079112d273612b93ba92fb177c76f496985ce4ca24b1c0191f45256e2e8910491a3095494e48c18c7e4982455c5370a7a0fc48e148a3a1c606d2447c0511dfd22361938db888fb12ac23e83f50726432243ed1fb0c0d21ae25a92490a364874254486189424522422c63d20461392420c64121451be6a0386f904751ec607387b09037176494a47b1859a09243d84791a07e47f23c6c2491ddd1dee87486008eeb42bc301476d8b9a455a09dc64302751d9e3598e9f0575) (ReplayFast.packedGroup 6 0x230c74a851f1da2292274ace95012d29264d28339058e3c145244e95942246ec0b7816d0a864a4c25e91eb1d2a230c4d38339058e292c782c2dd10793b46782809691873b4428f809705920b1425e854323d64a4c78289c909a2230c08892509e0b150c25e8a110b9a17e40c8913306223ae415189cc9dbf03341314ed1812e12f48f58e95012e0b2416289cb2112494c08880e89d430b1c5254dd58bf6173425e85432376284475091eb25263af43ff88a7062a094c6ea4ec99836481461a4ebd82de05740154eb9a03e4a4c0b7802a84c718143c087170d8a483c1314eb785c60a4225fc09b080d0d7e25f85cd09be170c2de835e9d2b3a5404b4ea18b9a12f49d44e9585463a4e11f84af052a498a2b6c56d223539be7e4859a9c4b126c60f4dcf847e12ba6cfc33710492d562508ed4943f0b749ac459f943e0b1c5aa4097812e167c6cf823f0c8622f42a085a49b3f4d6404b459f812e367c11f82950b3d35466a88bf49b534fec1484d9f8546025c11f864300da16726bbc5410ad2166a0cac5f903290a561718bc2832b0a4c14a81951fb135762e784190b91301e2e787a311412f0e201809c952b41ac3cb4a1b864a3b3a437c4870c3a17223fbc71724910ba6174809c850b092c14280f7016609aa3efc6190fbd1dce1298773057918666ae843e88ff175424e8ed4880b187c30c859c86bf223c22142eb877a2cd214bc4191cdd025e23f829705d6148428e82a3012e38945e1846d082e17ec290851d092e21bc95e938d066e0d1c162882516a2052c844409788fe0bac28e852118360a5c4c585fb1e0e30d42ea87f7271a3d6c125835f04e612046e78a1b012e301c80884048fef48941628c071e2a2d423c9c337005511fe6898296880b0b1c5a8429785d61474290829717d6306c7838c350787128440d429785d60a5c29082a30bf206449b087f71c8610143c9847e852f0bac29082971e0e390c1e1468b858a2d0a109c5f90426085434549a3874a121a175c2eb182a147c60982971516390c1628b3e85d7268c175880b01ba2ef47838c2f152a2d2c16e90111d7a300254ac35f058e285214fc1131aed0a5e2fc824b1016373c14f827303221e9414b8b3301ed0bae4d18a97152a309c2eb898505d617ec6cf8bbd1c4a125c20b846d257a0d1c19b8825058a052c8448b4a9b3f0b149128b4b1e2a3002175c9a317ca367c1298da905d60af46178e53859648ca6d4c109022a405c6004a9593462a5c7218d9e8ff7128482a87170ff5268e4d1824b0ba2147c4058dcf04e6031c06c87a501ba4d845dd8a9517c617ec21080ec952b474c82a49a39ca6147c54a89a31a27130c6d449a39ca6344c9b081910bf23c1c15185d91d26291c54d84a1058e268c11c88c7119a4e7416593468f2717e43c94e93832217e478382a3058a2d3c3c9c4a10cba1e4c2aa82cb0d153a3e06a802a9cdf173c9468fb29ccf035400b4e55948e0b1c4d14e5385ba449c28f8f071c8630ac5ff85d5093a19742c28ed49c870b74151924e8fef092c40587f701660a5a6f4c9cd278936a60c892f89b4b128432e47f78fee09ca54aca95058a2d226cfc2c5169522a621088a888fb103423e486590ca39ba6b6c82910b135a6699830e9ab70e9c29b465581ce129c32a4d4da3da097223ec49d08f9120e24c84829a6715e42bd809c9a4315e488f83ed1ff5347e2e78497208d34761fc8dc6972315146a748f588263a3a478c3f527e923ae2f885770c6d23a601b8d2491cf239c47483af075a35a2474ce53076635aa473cd6d1cce0ec472a48e383f6382a46fc117024d0ad606e880a849b0b848db8d4d049a0aa435088e904660ad200bc0171b51237600b8d9e884f005c21348d9802e369246ac0171a65223e00b888e919b005c69048ab802e22aa461c0171a3d1c0e00b8702917b005c7b34747802e1d1a37cc0170df119de00b867681d3005c0744567802e159a262c017098922a600b91aa896f005c25b400f802e003a049c0170125229e00b90908fff005c3ff48a5802e4b1a0c0c0170301228600b93c2913f005c9004891802e3e0a416c0171059131e00b84c690f3005c6f4485d802e2e4242cc01725cd214600b93f89093005c9f64847802e3cc2268c01709a1210e00b8f4e907b005c9ec4839802e4f2a417c0171d7120a600b9390904b005c9d34821802e4eba40ac0172745117600b845c9007005c99947f7802e4d8a3f8c01725991f9e00b92ce8fbf005c7c747c9802e43ca3e1c01721391ef600b8f7a8f4f005c8f247a5802e3ee204ec017013900ae00b802a8f47005c75047738fb60a523a6c49b10351b7625a85e31e41154e2a98eca8c1f148421e46098b5a12a2241c08d2736049c1c984828bcb1264428428b8bea0a2a28bc5410ad618ec993444d802e230a21ed27124190dc62df8fdd278d0bde0e4929705850aae00b8115219e0e9c967417d8dba4e2a0bdc017084e20a4015413da3ae495c29691ca81db172404cc0171e65025e00b815b26c613246cf40698a821132033c77309c901962a28eb720d101662a3862080470cec21e4021802e03649da401fa3be03da00bc0170c82502c0108023002e502c010801f0c8209a42e0860c803f005c1578059002e19048618151003e3a54032933b1151019600b8641218643bc4508d5b10f2229444f80638a36)) (q (ReplayFast.packedGroup 6 0x2ffa28cc58f17790e8608c82c0846b03643d28233034e42e411a8331813a0d841c6838f20220c5c452853e846b08d406c87a51e5a08cc154847521c216fc1988493013a04641d0848c86630aa406c8f2d046a11d487085d302da43bc07c8199018e0cc48438519049e3eac2b8851b15f62b5456387fb15d515c656b8aff15da1fec564451985de3eac56c8b0315de41f4565433185520364796823508ea43842de85bf01f242e43d280d3033208cc063816d02a202741b08223210e027408b83a3064614fc192855506620bbc2c791b10ed61c5c21a8a2b17610cc67438ded1c52380436c8e34846b03643d28233046a3fa49d9423581b205ac0b2816d02b608cc06990b903321e94599856706c60aa41568f2d04ca031c2e8857101323f3419885c9064615542e98325046a30dc28c90350a362fb460b4519981a14646104235846a148428f8c2b17fe146460947c9981243445e2433181320cc22b8c0d903321e94599816b02b6159c1b182a9055a42e40698f2d0466069c13280c702da05442e887c9013217242e985bd04463f341988571064615549c3832517aa305c6188bed8a32300a5ead1b118662f2469f8b948f930cd4401838a8ae31e1c32b87810e2e1d141118fcd06620c8c2aa83250b1e137421a8bbc86633f3429f426f846a0c9c710424f849e09a428d92351da109a61958c0b09362fb2127c24f0a363542127c32b183d08d6710833115f9063e1ce840681b30aa42e882731d8a09bc13485c10b8a093c06c8d4b031e08fc6ee81af0d6608d42b88da0831f0aa4137818f0a13151c09091f288c32f542848c0f09362fca0c7c2a91d8a11840d7870504d209cc06c8077049e09440c781970d66087c0368fb8831f0aa476281af0ba209bc13485c10b8a093c139818f1a95118615482690b8240bc79682a904d203642e8826f0b82171412782731a96397c76282330472073c0d0807721c21f242e380c7005a187c2a2846101f211d481d853f0aaa3afc7d482d91bd604642464deb88ea425c6f58f8b1bfe30dc56d8acd15e22c049be87fa9bff0d7c79585191e4137ae7138e331bd637fc36c8e84a0770c6418983a3080e0e1a230c5c50b8e0d8c2308fcd07060c8a72fc3651cbd036615480d9036d40d65a982c7143940461898847071103661548273046609a406c901106ca34cc7f85033944628344f4904f140540be22685c10e65408e2a2802ca03f1c14800821f0a7d10163218404a02309a40d9824f032d402626188a9a3fe22a40155007a2361ad2801c8bd06012f9608c91b6872b2d2c617898515ee0e545f24655859a092432a42218a7e08848d25001a16e14f4176806c9fdf494c16e8fed8fb60a427f4c3a101393f6e5b88b97094e2dea732c495079d397e0d08fe28d9338646b78e5f0d9239ea380c54723e513c638084f109e63992380ce1309de387a0c7c18f1faa027403683a30e023ea27eacd33031e3fec7e6c3a3013900b601685389f73026429c4fb79c06357c0ec8e0a9f57393c6e582771c350006018802f0001353e0da86b306012f760ff87628783153c6a742ef87822f7461184a705dd0f069a083c105dd3ea604d82ec9f4744c49874f8f9cca387c2798e809f13146c69fc4b51a7d3e1e249876c8e9f1d3c3014a2b973a12845e04609945610f451444338c1210ca241d0d12332031c2414f838aa213427c0c6670d8208b27bdc5ad21553d9e58283f916352b16533888d14ad20564d890d1136517765628ac9159e177456144618b8211841b18820842308440cb416382da058a109c2110425058e40a81629bb719046ed4b9b88362e6a33bc4370ced3d9602d90948ca700cc329417f809205fa381c41f0e0519ce2488672821f04b408742d7825e0b5a417c82f01b103e621893f301f13c7602983529b7f36fc78e90349eb73fa41c54f5394d60b145904f4f858e0b245254dc39b86266c1638a3e9b870b246e14f4b96a214745a54483864a120a0e2c49708da41bc95e861901aa0cdc3f888cd00560714160811f03dd3d1e8318baa986b03ec9c14beb86aa49ba0bacc2f0a3a30d20b1c0dd1b7e346c0ba81628f93171412782510f924c720f4c1e9011d1bb65f2851d17d519667b28984866310d432c8ea2802b0054376833095fb025c57b851d15f936e61f58db89e8b07f413e44c786d6131a79dd2351aa13cce2ed85d715e93cc61bd92b087230e3c1c8836506a53cbe1bc832294134d3c5044bdb8a3a25921afc5d706bd0cae195849d17b53cb61548eb4943328641638b4e9e43025c7904f2b812e2bec28e8afe9e432bb428e8aea9d6b037475a826b1e3b0d1c19b88208dc71b8c84049c7938e0b1c1628994910f17dc1b5888690ef03640b5815b10ed3c5e20f91ed254d11862e3846081b309a413780d9104121de010882104d515ce1638b14846b08fc93182ed0ae6063c43b82349cab218c72a4405880a1b6c45e85a487c717dc1f1435f8bb2176c56b434b86960d7a0b1c1630f453c4e9c289b69e130b2444d4f05858e2d0a750cea1134d3b46602849b17d13a5651d82c9137529264db82c71561289e8cc8a84938f289c16489ac9187098c269915490c70b1416489c6875313f47e5857d07510a0e0db82830361139e16489f686bf125c2a7886309ce03541af4097812e28448dd816f02da150c94984bd23d6) (q (ReplayFast.packedGroup 6 0x24023e4d0df09c91e965888b4b087a2c823b3cb170c1e2c1a393c727261d1d2e31e82f10c691b264ea888d13c519367188d991b9a38746978f7d1ca1019e03390588bbb25a485b459f8bee0dac78b457b88e63c0a2b9c0f90136401a2b8c189031a03e22b4cbe720aa2efa276c4ed1729159e1f7862e84a3094401545038a7a14dc2bf90b6898b0ea41898fca893f073c76d857f0c6d118e7f682bc874311d473c4251884e0942072c09901ca00aa1c8c0991ab600aa1c6c32522710e1e25a84fe86cb2bdc28f8af486c72d247a543318bb6223218dc49f05750bb62b482d989864bea154c957087a257a145c09f0b6109be00d821084d72d6c1638a2484d304542498425074e1232132c4470c99039628180e484a30e9c191424d9c422f22108c1b7042206ca110cb31058e27e20bac175186d036628d898e8043008431e828b01b1059655982c71371056e28d8a1c81b30884010933b055203640ad81651d6a21dc23a824d203a43342268edb04c90936128830d0499094631e82690c5a3b6c128884884d30c0411981a721720cc2132c57d04a30e8c1c6424f8be63f72110c2a9004217cc43b802706c61084953417582ea147c2908c2a82db3d74602416b849e0bba07fc643047e411c2a0840481f3073c01640d3826237ea010c2a90042202c13593cd0b8a034c32192631cfe0bb2069c2a9004209ac12880d902ca202c0b588210b8a4f340ad80d31db63ea407c8fbd04c903e61b28ff10af60bb2069c2a90042202c11080f904d61704870825101b205940b58821279a05b475a80d308ea09a403686db01fe0e9c1ce808f11bd09a60cc81a727d20b644988e7881a717142e0836501a509960728d471f7208d608b92ee84430aa406c816b0042202c135882104a20d8c07a9178831f3de423540d38a2a447c0cc819d0e0a407c072831325a1008606e80d30042456406c816b02b60aa40c78235012e088423a850c846b008406e818f22b211d41548e78831f03640ad816b0042034c13280990ba22362072c39d1fbd00862e880210c86048c823402181b205ac0ad80e50042109c833402181b2056c01080e50992063c1328767055209bc06e823502da17445f282690c82184c8708d4f070e16fc09181191ee60df48ed832284d317f418d8475018e229c091811902423dcc16085291cee11d46f386c904d1039606c815b02d60394249842720b909a6230824f270e3bac3c440e58ba20aa406c815b04ca08d40c78165004209bc07286130bfa444c1348edb1f523ef41c6c4c90a7d09a6010806d01ff13241c840e5855209bc06e80d902ca056c010818f046a031c0b6815108ea19048708d4f060216fc2de85d300d60e0c1be82cb1f520c8c7de839323420e3407f826907422fa40728c0487433cec9a3426998322ec45fa8f3b1df503fe1d0846301fe12b439c859f0e8a446207fcde704d244643a586950e7e03fc82c857313f5118e9a3881906550e861d08bb9170a3e2460f43a190322fdc5d9832b1df50e3681982ef1e0a4d1c5e58efd17e109be13780d9046a09940ad802101a603d40c7876706c60aa45f2846309920d8c1c393d7074620a2137c26f01b2124c069816b02b605ea137c0d902d6056c2b3802106c6471406c816b02ca056c01080dd031e08d4063816d02a20aa4238826f07423b6c7d48fbd09920e3429f43a188e2159c1b180c700da1ab423585bd02a20e341c8c5370a7a086c800438d87260e741c68c21179230b45ca8c0d18720c9c98b438d87220e8482c87390e8a1c5c1c643a1972e2dec8278b6487232edc5c18c171f1230721c6c7c92232300c8688bbe870f0e0c0da426f8ba203640b5815b0ace099406980990b9217b42e987a506c6063c7968235018e05b40b2815105520e1c1658fa91db63ef4359853f21360e4c1c68b890ae209bc2788c26871b4e1c3c0877f0e8a1c5c753838d0742177450c438da0661fec163907b16a10e1e1b186ad08c61ab42f685d306c6031c1c383830ffe407c0da438782a20c8c1c983a3073a101c1c5819d070e2e242b8826f15fa3d2c6138c2f059a23da1c3d3870f021e243a287170e7e0e1c6ef8815071a0b1c2588aac871b20541638f67156a2ab48278aaa870f29243fd8fab20f63b220c7c0d90f4a034c796823504ca056c0b6816b0552174487784c506ca402423a818f14562b1c2df85d305960b7c833838d066a34cc289819d07220fd41c3886108c2390474b85871d310e1e2e9906101ad063e06c816b02b6034c0c78221892605ea0c7cf2d055243bc2e880d902d6056c13280d30f4a402423a84c5046a05941b28a2b158e3ea476d818f0ffe045c110418f8b7e0d94191818f070d2b1e0368d331faa144a515c3651f3a4bfa286c4611ced0e361c68a2b013a0da41c3438d836a14341c64a2b9a663cc2453c2ef1ced21865f78c3910c230823fdcbbd21a2300236cc3a51fed0e8697183a08bbb446426b8f7b178d13b61938bc8874348441d090ab21a216b426b8bfe874317745d993e7175108d606c826502b605ac2e881a70466066406987a5046a026404e86d906c20e84309838d071e229c45284ec87430d841d18f2d055211d487085bf06460dfc1f980d904ca17441d046d9813a0e8c06980f501320d8c2b3832308c617441bf83f307430e8429490e68ae3148428f8bbb1e1e) (ReplayFast.packedGroup 6 0x34542aa86c914f222dc9d9841908da363c3ef40d79a96077c09e827b08be035c7ac87810e8a1dfc753833081af175412e815102ce0564757832501ad09762a38dd704721c040f88089038e035c0bf82fd036d035e3d184970b9e17fc22191c101aa026412e85c901ae17f222fcf590efe3a9c3c087450d160cc62a38bc70392270c17bc49704722f1c0e48d8320520bdc0b38159057e096c3ff811f002d09ee6a5813d092e3d643bf8ea70f021d142ea81df04722a3c52b854704f6117c0e48d8302a2059c0ac8eaf09ae0c94346801705964a8213dca8f14623d643bf86cd0baa29145c282cd049221542aa827b151a05e426180d70a2104f63b3860f03be3d643bf8ea71a9620544f083310f560b2c8ba8ead217612742aa830f027a2dda3d5cf590efe3a9c3d58a0b16ba2d946c54a0b9eb21e045e381c905ee054415f839309aa045480a80cd129927867ac877f1d4e17546a589e1059645d47a8849d144622345058b6e94473d1c5cf49e19a963d643c0871713c22d8c4a980cd26062e54505d06316f127867ac877f1d4e1e04938899d83924ff415f8555022a362c5d548159eb21dfc75387810e8a26742a38bc7039220544e1c15105961a3426b48159eb21e043a285d5178e4ff40a891191a6620524cecb8124e22ed23b3c60f03be352c4ce8f590f121cfc3c084cd058a1e9482c8b05126e239406682a1161213543b389bf82a22c824cecbc51615183e7ac87810e8a17540ef8d4b1692183c5e381511d5e44646b48af48c1f2d242ea8ac50c120cc451e88a70786434c2618a530aaa4bea198cf5905b31e2439f905883bf352c4ce82d90596352c7ac91750efe1e24753873f0c1e077c8e38331093a1b241648a0320b22752364c49d150a354c85d88871505183e16c82cb22ea17546a58bed093a183c09e86c9059236ba09ec2f90279183e30782c9058a26f421e89be8c1f266c5a488d9058e183c51f42d99a960b644cece950bb6180c3c4873f269626741648a2320b227824ceca611203416455242d985b2352c0ef82ab06620aac7ac87890e7e1dfc3908d4b12020b2430c8f95132e1c243fd89ae932f24244db8a0312fa27da480c2ab1eb21e2439f877f0e42352c30c92d512022954514891312fa294a480cb170e123c4c542897d14f1186624b8417238211b430c833710b3216441e43319eb21dfc3908331059227f448289b512fa27c48e08887064a443450543319eb21dfc3908a31123629fc4be8a732382221c192936c8557125c08a82ab01b6376477f41df83be0dbc19882c9058a270c4de8ad713950cc61b788d9138e0cc44cb899f093a3c2a198c2c71e9e2b5c52141df9eb21e2439f836f03be0b2416289bd20b2272a0efcf590efe3a9c4e388d903be265c4ce89a710aa221c4d241df8f0e195c3c087071e9e34dc0ef8b3315710b666a58d51066217547ac87890e7e2fb425682d90f564b5216cd0630baa2fb47ac87810e2e0b6416486c908fe374483c8327260624026e8c9e907f2274216ccf590efe3a9c5a48daf08fe12746c583f923e2155416c8a5a9b5f299421e8a5497db2b141648bed13ca183c5064d518662352c7ac87890e7e35441b78daf058e0b144cd4daf899a1e941fc8da1937a0b2451e4d7d9ff203d412d82bc86630cc443e4d5b896e501a6a8c4b106dd352e2a08643047e351e83985a51a7f15bc5e14d1f8966364261cc5450afa3e3261bcfa903021f0c84d4c338c86019260fc40d089121660e688588aeb147429093452719138e2ba84e2972318f45c848f5941626d44f888f513f911266c5844921ed3076250870890c30b844304c0f872643da605c5d91119228626188a098131e1c32b884497e3147429093451ea90d9604b836497db0b244eb4be587ea08ea5eac3271e1921f6537843d14c10cc61648330883729a457a887c86df4f241b740238836008a30bcdd10c2d071620b81c4832b095c0ca467781aa19da5e4c0211f650a1614280fa8e8f04a46d7417f866e05fa2b5c4930a8e3b2c2da8746846f16fc9cc40698c7a145c034856b0a8208dc423859a96932d2452e4861839247522bac63d05c2070404e857510c247f24cdc999087a266a5e3d19d03ea022442888291b22171404c811120b52c2e1628b0a978b3d643c08433058a2c6a219c74508652e5e2aa82d8972b2d8c82a8b6e90a30bdc9fe83ef10a12e167ac87870cae13947568a45059a28c25bfcd8b24b611fa5bdc2cb16cb15549fe445fa33a088c0e48f590f0e195c2ea8a8f0eea117c2ab8a8c969310f45354b338726406a590c5470db12c5e4908affa0b2246a57aca5b064e29a256bc3f908fd26764ce8d15132d2b563218d1e88670c9c21943319376278419889ec95933f0c88944498aaa11222b6c4bd0a8614f42b684fc86af102c1ab4ac78aaa3ab2231c5fb08c52ad6151813a9557125c00c80db11bd292631e8dd694570d2419c883c944f0b244db4a1982224c4a4b4c2c714851b6624986d90e0621440e181f092630b144e148f7944e29aa46cc999058e28f21b7c36f1341229e5308a29147a215452d489f8bee227a43bc39310ed0e460448d33072121de2aa904c8ef717643bd486187d618d2410c39b01391c9e01f8d7c8aff191c976457d8afe15f404e45e78bce1c9a0f4c04d03d120565d9888d16fd1fee4ea89d3261e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc75381df008e4e345478a37154a221c53c92331a2a0b2c17b8a4a808f14849c786050efe1b343c086c5038a221c1248aef0d16011c17b4249a71e0b141248b0315b22ac491982cb05ed0926302877f0d9a1e04362804705ee2d641e18b2e808f151c6eb849704720b2c17992e902f206d40d7804702a2056491687a302fe4a3a0e2c2390a3a14842ff84cd183605d41628363038a0bdc72986ec83bf18143c087170e8a14840ef8a5d14d60c9c924843511ee10b453c89bf2201077e302877f1d4e1e0438b87450556130c0ef8249064e473a124c6050f021c5c29089530492230a0efc52103be2ed21ffc5471492374c9c682ab8a4217fc2668b8f15fa388432c85db019a2f5213ccd4b01ae14842ba8dd3271e18143bf872104f2221c1ff8921151e269c51b8aa514f20b1c919930f14960b2c1558a8487ff14841ff91c71e1109e606b8521027e15d46e984c304f22a3c55283c314f20f3e69992fa84f314849c786050f021c5c3628745059209e44db89e9064e47341e7413f868604fa1e6c4d3245904fe94380d7099a148409f938f17e218143bf8721079a221c33983ff12422a3c51b8a79261e2a121ffd38f0c0a1dfc39093430592265a1e6c521271e18143bf8ea70f021cac2668bf1098615141e68a6b151e269c55282c7149636b460f8a84879b14849c786050f021c5c3628a270a420b241e789e9019a242209fc545093218f481c813f05e215f4318413f8932151431e9039203a04fc1e643cf8a4248b416484d3086a27a2169c4c305a50f361c685451dba30dc180438d8a8a126431e83cc837b0b144e440d781ae12640de863d071a0f3676e90390afa30e44248630871b151406b40d3871a034c6d1438d825204b46e541bd81ae06f41a1c23921ea070c04e839b0802086218dc8511b050b4e699838c837b0c6c06b85450932133416981bd0b6e13242658f73107a0d0c1e641bd871a34cc0de82f105ea3e8420d41bd871a15141ff81bd05fe224445287b907360f3a0decd7d1a66106c1ce839b037a14cc6b682bf023201dc326441b8a8a3f7c0e6885d1d3e432444081ae87ff151424c82fd1f4a16ec88a82bd10ba14cc1e7c11b21b50f3626584c90b8a151424c82bb001e14d41e7438d8a8a426c29b81cb10410b4e18d80d7071a130c97186050f121cfc70483cd07fe0b144d589a51342269c3e987cf05a626521ffc9c513961f5c4d687d9139e0b4c4e4438d8636035c24c838d0c0e1e2439f83ff0dc60dbc4728931133d0ffe30387890e7e0f3616482c7148a293c4728a42871b15141cf8505057234cc42e86b500ca122c08d83cc866325a44cf431ba50e035a124c953019a2d8a0efcf5317963644414899c827b0c948e040d781ae04f415480d7027a077c124827b0c0e1e0438b82c5160a24dc981856b1611092609e80d704920aa62a38a488493352c06b81df027a092413dc2e104bb15f49fe42498c0e1e0493887890e7e092416290591635092626682c50f4904f606b8d4b0c0e077c164877f0e4218f412489af13ba176c12189d7027a110417082ab1b4e1fea09ec2c913a20b144de82e1260a04f44ed8223096a1dd42aa900b1cae274a124cd4b01ae181c0ef82c90efe1c843c386570c7a092412e827b05c20aac15487c90636196c47a431b85c21862154c909141a280c98792c913ed09ee121860705921dfc36687870cae18f444d827b05960b1447f8eef138a27042f9884484f71f241b7425d936e26d412e82c513590926303878124e20b243c4873f13d241644f241df81ae077c524854701ae077c303877f0e420924514891314ae236417082ab14aa4c3c9648a528493035c0ef8a490c7a0924170901d0b820c6a12ecd37044604f2124cd4b01ae181c3bf87210f121cfc0ef824904ba41644d0425d81ae352c303877f0e421e2439f81df04920b1c82c8a448493269c5478921146e0b1c52582e105562a1498792c914f1077e06b81df047204f406b8d4b0c0e18242ed8ac516921e2439f9059147a092452885db0c7a093c5298e57096a36cc20d424f8c7a17cc127844c83bf352c06b86070f121cfc31e899b0c122d2416385db158a416451e82e1027a088c86f8774827b1a842be874a81af035c0ef86070f021d1409e825d14c20b1413d8b1484bb04f40ef825d0c0e1e043a2827a84bb352c0ef80d7027a097415486070f121cfc82c8d4b01ae0ffc12e42a98c0e1e043a282c516b209ee5e382f702a220a468f84d684bb181c3c4873f12022a4a09ecd4b0c0e1e0406b81df10fa04f41628b1516ce2f1c0a884d5019a0aa209ec6070f121cfc21e8bcb20b22ee206bc1df1eb21e0409e877f1d4e1d14198827b03be07447ac87890e7e035c12e877f0baa416409e87210d9a0e3412182c50ab6213c49b82d3161e221c5838da501ce12842aa827f08ae05e41aa851285a73d643bf8ea70baa128c8f88557215a4844099877507f60b4c78c438d858a2aa213dcd4b03be3d643c087890e7e035c12e877f1d4e416409e874514520cc451e88a721a60b347858d15098615543648a5317a2363c6a6425d9a96077c7ac878101ae04f43bf8ea70e8a097419882c51eb21e043a285d504f62cbc2508ed284f7221c8e0838d16a109766a58f590f021d1406b81df027a1dfc7538331146e3d6424b877f1d4e292c86982cd1e16) (ReplayFast.packedGroup 6 0x46ec0ae805507ce04fc88d429183fa45fa147c51b065d0a2604b81c481f311840e280f91e762fa2122c24503960a22146ce6f07150a26321857084db100c32d42458c86050c0e790b90ade15042ce4233828600840bb4205a0b617141614189894213d20bfc155004228e20b6c7810efe1cac753844882b702a41148f7103a20eac6bc41478d121bbc22783e1214e463a089cfc10afd03e679d816c817f016c0308d2681730fac2c0403d803e0a8c7838e9305464e54168401fa2b20a8c01e80bf08ea007c3c580b9016a3c1c122850d01db025c73c401f9e0e0a8c8ac80bf08ea00f400f823903423fbc73c80c5812e156a00fc2a322b202fc23a8d9519ca00f403580c50276007c8ac82a308ea03b4171809d09260a8c23a89a301db39dc6f38d53019a2e645d793b11771007e672813b0db60a440df80e10fb6122400f850d0ba639dc04b86011bce1e2434a8104818b0a8c8ac80bf08ea3654672803d00ee06240ce8e79012e031416e8289051a3de42868427053e03b2062c2a308ea381471c82711c9a07fc79e8d6f023637e405782b30d3d02fe783803d00ee0a8c05f85f926c20d3c2618c06817f00f41518497017e03e40d080c481f30a8c01e8497017e035407c85cf027606bc6d493fb0f3e0b8c04e81130c122332089c0f9054600f48ac84970b9e04ec0d78151017e36a47f780c70c62174c2fe82a30ab6025c3018e7d0f02354c26a8e5481f30a8c01e8497017e173c03b81890f4603e4144828d01aa03b207cc19d03120a8c03693fb27c205fc08c926324a603e205fc5cf00ee02fc0c4813b0cb102fe3d18017070610fa01ecf0722b20a8c01e85f90322390c82f834f047208fc11981b3039e05dc05f80190aea4a349e2861f092a3f8c69e836908d23f4a062c2f51b5102fe23a8fef05ea386413882911c9a1f6c6fc8f1b1c5a3eb49e8403d818a00f411c82a305ea1e9201ec0c5047e08e48ac82a3033200f406380bf08ea39e470280970ad2056c0aa856a817f173c01e80c50312036c06a87a3017e0a2414680ec817f036c19a843b01aa00ac11982a311224fec1b093e10cee211c1c5403d818a0664119823922b20a8c138803d08ea339473c8e051b2a025c08993e905ea1f6c14780f71c9a37e405f930124a622d471641139cba242a01ec189054600f492982dd0ee616fc0888d1b068e1e4a01ec0c505ea031411c8705033208fc8ac82a31122044c1e982230079044e1de8113083500f62ad80971ca234bc73e8e311c0e366409982ef00fa081401e91172371031615180c5036904ee2df85c2818b031416e82e322b20a8c7bc814708ea38e46958dc90276029467281190242048c6fc8d6f013a3dcc03d8129005e0f4c7b4820103f639ec2948e2c827738e46e4813b026239da0a3c0c505f20a3416e8dd70a8e062415181b7052e1a2a062c2a3036a0a8c8ac818d0f9e031423a8e4d1c7234ac6e480a503fe04bc09d81191bf20274090807b07a636746b7413b9b9234ac13893e91b2a42640568f24818b1f5c15187cf27c209b40c68189036e059c06280d5013a18240a340c58fae0a8c36d818d0f9e09b40db8167027610fc221833706ea233422e80c502360a7c04e83d30ec605ac6968e4f1b9638ec6cb8d71025e2f723b1ce511c7a34bc7318e7d1ae637346cc81ff07c204cc3b147d785461b6c3e7826d03121a340db47cf85461b6c3ed80f7017e122400c93fb031209c40db81770276049c0f287c902d638bc7278dfb2602365a3e4c2711ca238c46cc93011bf91ee6012801902ed1eae70983e11c351e9614881b312c603da3b5c0971d5915a660b8c29186215a45f38c2d21061c523b3cf9f131d1d2e24e8ef721a103ce2fd80f28ae70fac35a40678aae019a2b8cbc30cb503e62b88eb701f10b462e68a11237612f42a1834906820574268857305a217e40c889cc8ae7044492942d18ae215cc07c842705c608cc36d82d105211d0e1928a108e7b12f4282470189421b262558c9b240d1aa61f688aa8d1b05dc440928a8d1705dc8f08aaa8cb7150486c458fa2c208641928393262d110619f916127360fd422044c98992044404c88cd011207d2252c51b20f6155c40c90190e861d141048ea70ed6481c2c6858f094a201a0adc15b144103ce12b80f28cb310fc1c184428c9b11b41a383348c630d1c2e78bc9035d186624b80db1bb2346a307c39b21910d1e06d83471a3518261d18337267117f61718ab906db0e9404e433ba73e4b82168c7db0911053e16782d1100d052e12a8189028a052c0a7432389860db41ce833b0645172624d8a848b87170c2e38de8869b1f6c1de42519dfe036c06a809904a1008e0118825069a036c2224575832217e400c8077068e4f140d985c7251515ae551851b153d156e2ad89a9058e29322adc2c90d51142654a8bfc88bf094c81444578bf20644419444187264b0221ac87312361c24489441b91ae3bfc1a38337070634e401543ff9a66426a0bfc1f701121e8c0bf85091a350f3e0448aaa86c70b7439e434f804a09540c493c4866b367c41642f78a8a0e7419a90c885e7130c1e742ab8932022c1a74279873a00aa124c37f1cf1077e0ac81671cce23320e2c021008d05ee321854b067e461209fc49323da05ea06bc39d066a1324990404784f2356c06b8279027e14841ff938f0c0a)) (q (ReplayFast.packedGroup 6 0x385c079c3851c31004e0798e1307ae01840098cb10242046c0928d891be602bc0ca8d23014e03f40188dab1c3204b41068e11060a386c12a8e0f04ca0d6422380fb02760cec221847484cb01ec3788f3f0d3619ec96c810d03f2387c23c809d07de385212ac03104ca03ec142803c825b04b470d420d9a46029c03d8cb1041a3dcc7f38e0f1c1a07fc88b420d809e3e6c1e48e030d4e07ac0f38e0d112a382a0cac013008604940798cb102263f9c17f8fa503d5044e70e8e1307ae0184706811b1be601ec09281210b16044c17c8e0f025607fc0ad4113835e38340548d891be602bc65881130756386c096842081e303c470d84791c29055e709852706ba385428784f081e7055c00980f302423622079cd23068e384405380fd1b56386422d80f70fb6009c6f98e1d01e60c647e48e1b1c2a387c23c83ad234e4dec05040f39a4603f46d58e1908b603ec07b8369032a014e3d381b48027386419482ff00a636ac65880131c220e0c69180fd1b120bd4707805d1abe028c08c908b1be602c470d83d9021e193c70a852d1c15014e02980bd807203ea029c05308b63862029cd5f00a61ab46c480370652112422380a31c26018405e8d251c2902f63568d89006e3fe46f980f50156009c00c802505ea383c095864f1c16083c3f3820c80a70ca417a8d5f0026384419480531b1200dc07984470ec2095414080bd1c310a0670e8e131a4a385441c80491a460a042788215842a0fbc7ec40538026384402980f306520a640148315062e256c0e6833527b90a6602982f50531073605981cc8653004c70883e9036904e605186b90109004e6af80131a46025409c86608027357c1d980a31c3a004c70f80a10e223cfc8608e1302af0df470c40139c3a0ca46af81a71c06134c1d9803b07fa1a9437591a30c72004c70a81570a663eda1fec66f1f8d0ca670e8d5f0766028c706858b06520ff4224c3d91c350ca638781398cda3f1a00ace1d0756023c0e88449034e078c00a8e031c160c9c19481390d45112670e8e0d035e162c0ad81e511c500560d381e31c06382c02084d302720052210c07b1c3a38340d7858b02b60ff40ff81fb0e1e383c705869b028607947da8eda87e70ecc33a43e987063862106c079039e14cc0e88e1f01060834357438f8042037a05ec0bd22490d9e1be8e1286c7111c5d240a187b602821a3c3751c310d06645862085bb0a8c67442db8c7a019214cc45d0531038e91582db0776038a16dc34127350a2e379856d1421097611d940707d620a2117c2db045e501c12e8d3f045d0976117823b05b507060e081f2845f0b741458b5305b609740e0822f057e046c7cb425d85ba0a2c5a982db068e0b741458b5304ba0b6a1a3c547205207242e2802c85bf200c10c42dd85162d4c17082df05b6151c0e4802d0b8a1324160428b858a0a2a16dca1d05920a2a149d08f27cd0a2e0108a9e8493087c74f802c846b12847b68bfc840f255c4c883f91301073621d93dc837f2474492810312410686547851b1515052e48e891f0a362482076c56b1531035e2eb8e832211031603e8206814316141fe40579602011c57b401b8042375401e400f9e0e0a8c11c823f0bf60084006870300da22441b3800f00ae41dc06f80990035015e0e7870504aa0bd4149401b805a408c11a400f91220d9c00687030bf643fc01082a30472006c00c93d1022e0284007805305ea03143e4400f801a08fc03b82a30c3e0bd40928123001e015a050c00d0032045c11c801b27a201dc44882a30c8e376401082f501420f9c1c540a1818a1f246fe8e591a5e381c7358e7d02421bfc6b9406d8bf6173c20b846d068e052c19a4039804200f2007c199217206fc016400d801a008484481cb039a0b7401c803d0a8a200c06b800f21b500e6929800d0546094c7838e43143e008484481cb039a3b0c16e91590232046c08e803d06c6027483a806d007237540ba8b8906ce028407683f30a62068422c8ce118d20ebc67141a1a1f2490c210883c81db02e41bf92808143239c05c8e451cd202841d88d670c4a35d2050ce490c4a39b201cc447007203b40d08367014106867398d731c7a112470340ed834233a47f3852b06ce11641c74039888e02e41f480a1007206847358d73216a398c1458d2e814306640ce8e6b1ae642d471e8e631a5e02842d8406da112072c92982a306c6046c7838a1f001a390c16e82b1012e03b41fa80b90c0e09243c3865705b601b401c853702a2067425991811cd6396469788cb1ae50b6e13882230b2239f472882db1d0103b604b82a31ce6094c15182dd004200f483a84472112072c929809d0236046400684610a620fc4076845919c231a466f88e918f903b615180ec88c30d9c1f940399ca23a046b98e3d0072381a224c1dd0405003692982530892185484485330a6a0a8c01081cb05ba0ac478a8461007a0034423845904e239ec4328e7705b63932230c2ff08934224299852d0396211c15182dd24a60ac4138811d0c4233ac6738ce319b633a42c282db841a0f9416d86250ac5109e1228e5a86c70b74129846306c5106e06d87a287c34134234921286c3173431e9192869f15543b542e38826129c3ae414f8a3a47c42ab858d0a02053c95a42d1855e1be207fc2af0b9603fa14bc2971b9d0006000806e853f42e42ce42979422) (ReplayFast.packedGroup 6 0x78470987ab0091013e70c87db1b56386c09880131b1202b402e80790022384401f800b1c2e028c02783d91c260fb404e837d03f21dbc0e6404f87ae01268c7844f0d221b7c7e740118022357c050800880230c4c70c80131b12002c0ab83c5009e0fa4691803106fe385c053806f0cc21a1400883530852034401bc0ad015e36ac3ed8df280230f1435381610126004470c837f1c2e0fa40ab83751c26348c05380750ebe0f5c70e83ef1c3647b470f84f10a261614195855e80230f143538161012647b488e400f8fe20b02004c011036a004469180cf001e01540098d8902a602b46d580090156385c0518037001609547eb83af0cc6385441c81431c36382c1ec821505ea387c70781330189004600780131b12054c0568dab015e37cc05580bf1c2e387400581a71c1a162c3ed80f5055a025c4c7400f802636240a980ad1b5602bc6f980ab019e02047018195009200447db81dd1c1a083c3ed80f5098e003a008c195002636240a980af1be602b46d58011019e385c0518037010619bc79f83771c261f6c2238ee6832b0654691800b0ef106561098d23002636240a980ad1b5600440558e17014600dc040800b1f6e1ef4037865f0cc21bbc33690a11c2a0fb47098ee7088e03da0a9ce1902a6348c70b80a30026362401b8081001600040ca877882a70e0c067ce171c223f1c33786871e7e002c7f08d230026362401b8e1904ca10ac14080cf06ce3f1c33786eb1e7e19ac1d9807900c209141828ba501860cbc32285e302a6146c1238f408503004c6c480ad015e36ac6f991e30fb60d8c70942659f8e19bc34380a3006e0fcc00880d0817f02fc70c424587ae099205fc0bf06ce160c70b80131b1200dc1eb82451c2209961d98138848b0e0c05fce170026362401b800b1a463f847088fd704aa197c1d78e15017e0dd47098e1b0016051c05e8daa81df004c6c4800b088e116c0778daa8427348c701800b271238320abc21306ea055a109c0132316013c1e2831306a64e5435341579c26013c1e286a70626111c0098d8900160e0c1bf846d1a46385c70e83530062029c1eb816100de024c32f86ef23da055a05fc447001601e41ba838306fe384c69180bf1c2e38740538fd707ae197c377835906ba0044278821307de36ac70d8fd9030207e40c28e0e8427002c7b781b99d8e04d68c78e1a8217004c6c48df31a4600c402d80af00f6002c7088fe11c2e38641f38379080e384c18287791fae387432f86ef0d3219148468135025a387c085852f0b2a0ac40dc8e7f039e382a0cac6610d0a0b24067413b8dde1eac7e74085842606d2009c085001609141d58013077e357c09d8e110076065412acfd7013e3d82122ce1d010a004c1f384070242357c09d8e110016078470983051c320e146918fd70ef2197c0e886ef211a387c2cc8e0d03ba075c70182451c1507861bc8e18802704ec708801303c2011469180351c2a002c12a8d5f1fae027c1d88f6084ab078405980130042012a0f0cdab1c2a386409d8e11010a002c1c283791a46384c1ee8d43010a0de468c41cd9a46002c039413b810a02861bf8e18810b021470c4045816601141c740759a46002c03a40859c2e0284708838306ea385c69180a71c26002c0908d5f005e3f5c32f86610cda021485083ab1c2a0c4c2d1882f039a04ec6d540a18142348c1be8e131c3a0c141eb81211abe00ec1d98fc70272083433780c30dd60a3a050c00b02423f846af40139c32004c70b8429001632c421d843708723844236847303c20eac0508d2306fa384c70e834b041a030c27880d904aa164c0d742558852004c70b84370876384423681e107560284691837d1c3a384c10680c3001611cc1a580d90a962e94996863b04ca0952106c3050de23cfc37487112346380c0d38e0d0152162c34740d981b239d44c340d98a3a0362050c00b1962029c01a8e8d0cc219a437487130b520cb41998e1306060c1c70a8e1d063202842698e1f1c063fcc283888e83c3083421d8e110026385c005846d03c2252a106c0131c2e002c239820d12aa176430287810d8a002c2398955087638440638e1d0042025c4898a1112520f344a7420d887638440f0c3b30242357a009ce19041a38440f08e15060e004c214800b070a11b42398d231c3a194c70182811422387470a851716d62e240da83b103d2357a140cab904a90786106801300160f9c2038e1908da0de423990491c3a384c0f08ebb232a06cc132c34d09b236aa0f0ce19070a348c0058429041a384400983e71c3a0de470983050ca6380c203904908da10e421b832100520e9c12a80210896078434642558016379c70d420d887638620d9c96717b625aa009c3ab0852002c19f8fd11c224fec6d58013070a0de46918e13006a16a4373813b828e386a009cfd10802002c36a87ed0b7e386c2268de6801738640098e1706fe04ec69180131c2e002c6af8e1106f2232470e81b51c26197c4528891060a1bbc278877c8017004c70b800b032b03cc691400b8026385c0ca83bf1c2a0f1c1d5811b1be604846c480af024a32c40968f731fce386c7078e0d07be11e40ff80a50015065609d819503d206ca0cac0131c2e04846c4813b1a4638641bc8e1306fe38441828e1d0f56046c6f9812d006201ec0578e0d014a3d947b48e2303f2210c278413b8026))) (q (q (ReplayFast.packedGroup 6 0x10c0778922818303044928eed01ed03060328921124646ec067851f1422150c48f92930a8613449ca8349067212f42e680c5124a03dc1b583e30bee402444f84230336066405b80c1031e1b6c98940cf924a248c2ea80c51226019449080cf0c0103160628d35123a01940798924818b0eac4918043018a2472032c065124a042c07b406580ca043649180431c7e2472032c61708e6019448e410b9f32248c021891d021638fc48a410b8c863e644918043123a3c0448d85490b9a12f40379013123103de07b810d123a248408583ab0189043602180f31245042e48a89170c4621cc48d8913086a0fe439c86c90e2e247c9248ecf123a0c941a840f7922a246c32180f701fe248a07bc917008624742a4804924b903ce26689151236188c4908eed122e21cc2ef840b237e456448f814b121e12d42ab931526fe1e5c3cc87770ea209d41c340ef9242246c1fc84cd0c46245419381bf237e247a032c0430c26248a029c46f1081010e02981c5012e010c49086431e0e24947ac878101de24642b28065122a49c448940ef838a025c78389251eb21dfc75380ef0aaa362c48d40ef838a010c49091fd052a2ad2021c1c500863c1c4924043923614842ff80ef1eb2151c076891101e6246402182d9122503ce7ac877f1d4e1e04395849d1b16481c8ba8555123e0acc6988ffa808738dc0218ac681e3361c7af849b08260fdc1fd87470ef503be4918053838a23ec006805281db00340e240d79dee4922067c7890e7e2bfa062cd351225030e9e784e0817f150414f84fc817b13c46a440af90520aea051c17f15f102862be8634813f10c4992918281272a4c547855714e6039c32085cb0022102c9bf8d532026419c2a3836e8123416477a912a811f43ac89540818702228a030c08100c6023c03087810e2e1d0c47b408f810246ec0b4809114f2023c55283c3151d02464d3841f20ce3d3a047c4930102150c2e68eca8103020453c8a8f011e172440d408f80c629ac0408a79152e3a943c08717151e492452e83c305b62a92042cf07038902065478081152e018c535938d087a29740e28a9d22121e043958717001a292c16389a700c60214192869d11ed02160318a6b006e023487e8a848103018c5358a97008e025c21e860714ba018c53585451b62130c552806f0d3a2a12037c40d02d9018e031849700de2a5c8dd8a11067a05a475e80d514323a8203ac497206101be547807514f23a943c4873f00de47d4552407580da011a037cf07008d018e5c8834b152e2a945478047012e3d643398789150a1cfc47240618c0e3a8c04b8a3680a70b1c488404fa06e069c2a492c5265a0c7414640498e2e1d0c76740438596010c1cf817c80872444166890f0d3a00f201bc40d090500662eb874f09fd004e7aa80ec802300648df82af0c82004c4f282d121ca183400885bd23d62ec200ccbb7002a00640e28bb08033004c9ca89e4802b004c4f28ec316360b140108a6680232ecc5dc888511122ed42ab851b002627940088bb7038a1dac8f8881d256a035c099878703fa1b2a009c02126ad00465d9864100420abc11c8a6700c60544162919d1635002e00887c11f1d002670c80018022348c00480011c2a002c1bc83751c2e384474680130cbd00460088e1880271b941cb401186fa002600480f31a46004c6c48031002a000470a8e1300163b92004c0131b1200246af811b1be602bc0928e17002a004470980011c2a002c65885270de21a6c00c8091014e02a40868d231c1a19440788fe705fe08fc94f80bd1c3e07ac3058e1d0a9e363200cc0011c2a005470985270dbe19a40048d5f024a046c70b80131b12002c8498d230ca200641d5808f0472044a00cc0011c2a005470985270012357c37886fd023637cc8af8e1a802b111c05e80119c2636ac26c8dab00023854709852700263624056800b03721bd2000c0131b120044708803f1c3200046af801507ce0efc1bc84071c260e1470e84b71c3e4304691800b1d6500560058e170092005400c8e1307da0c6401b8dab002238446918e8d0cc6385c69180a700b6014c707812f036a11243de8f231c1500de07d80851fb1006600580111c2200546918e8d0cd21c4c32f86ef0cc6029c02d80490002357c06180371b5603dc3ed80191be601ec09683d70cf607e404e83ef1c3e03142ac82011c161a3c70683ab03c500de02480370016004470880151a463a3432f8689026900de00980371b1100560008d5f0022384470c837d1c263874030830507ae0054106828106b613c41f781810086383c344804f1c1a02a408d8df302561082027c00b042a04d46d54043860a004c6c4803f0dce1c348d1832f1c06146c0d3868f0152383200ace190002357c021837d1c260f5c0088e11060a018400980151b1101260088e110016013c32f8e8d0092348a027c4470022384470c86ef0d122e9470980ef1c35012622380011abe00447088e1900263624021837d1c2638740308305174a0f5c1068015823637cc03d80af025a0052000ce1900020e140044001809202040088e111c32002c691809f0002386c0778ec70cca3ca2000cd23088e004470880130016384c000813b0cbd01260098e19002236240248009070a348c708803f001609543bc83ab03a2042a024c0111c22004c6c4800b0fb636ac0568e1b009e) (ReplayFast.packedGroup 6 0x534545814f228a0534545814f02fa1e6c0c78092829f2a440a781c4831f2a4c9848dda82fb063c0b4ca91029e07140a68a8a829f2a442c180931d8605f45468db115264e545458169029d05f604b809309d2175c0be418f8bca024c0c793951515063e52b8749031e064c518819509524afc00841958c8212cc2d385ad0b5e12d454685eb0c163c44539801100ca039c93886cf0e4609fc5f5845483270a942bd90ef00220b94546418f899a160c0d091bf151900de38b872b006d05369ca8093829a2a441578641031e064c54691590c1643fc30990e500ca28c42df84730125063e2a0814d031e2a420c9c14d237e2a420c7c5cb208608fc1578404829b064c0c785cd0a8628441b7863d06c20b8480984c5029a28aa0c7c16d031e2a2a0c9c16d1515063e2e68a9306de150c25e8e3f1422134494980c3064a28ac12d818f05962a3c00887cd242229cc4548a8c831f46ec0ae92c5047e0dbc257861107d620a45154181867243ea0bec0010c061dfc75387870cae2a3c0e8880f10262a347838a93240e42ec2ab8133059e1dd440392b282db17fc0be416982d2268400682c7000105a604b8f590efe3a9c3c0872b0e2e17fc07684570986060453f8169079e05b453992b70aaa46846c78c0682db173c20b8323114105a601b8010829f2a4404b8a5702d23c1c5498f590f021cac0a7806d031d05a652b86430a82115c5468169064e375c008414f9522203c4098a8f01da05f40b6800103a22a340a78f07152505b6548809714e61764301877f1d4e2a3c52b888d002203b46d8817d00022a4c0b68a7f1aa6104c77c862a831f2a4404b92710021060654880971eb21e1c32b8781151e05b4008817f24e2295a0bfc39f1a7623c410c416d8a8e07440768001101e204c2e7848f1d962a4c0a7816d1519053e04b8f590f0e195c0a7416d8a8e173c2478ecb1526025c7ac87810e8a130c2fc8d5d04ae10642e788d10a8e05b426e8391245105f654880ed06dd05b62e7841911a21334192825106d6007a0b4d10d1521058e1b585cf0326058620b864c827708c40e040cb8a82173425e842720260a2a000c00102762cfa000c021148a032c0ab8b450c260abc23880011bb60dba0abc1c5019700841b780cb272a2cfa065c14b054e2d140ab80cb0476501c75888791681055e0a58021148a05544e2815385461be20a5c14b22b22d120a5c14b16860a8c7838b4702a6036c06a81610232055a0b0d1c1066e23520abc0971eb21dfc7538b2902ae4adc17541578042155c5a080f3003d054e04b8f07168e3d643bf87211d4e175449f849704e241bc5948153077a2cd495b84a70aba45d46cb84150d3e37ea0a9c49720de1f6c260843f1a3636646e6838301fa34ba0a5c021148a00440a58153019a24fa0a9c2a3012e36620a5c097018e052c00885971651052e0088021148a052c16489c50a8e3c1c36c8b47166a1754912893e8297031c5a18021148a05442d58dd5167d04ee010939506dd032e010907e80034e5c49f8aad1652039c16580fb1dde1b3c15080111b9604ec5a38fa9094e2cd41de81190f8602748438d7b11ae36dc10e8dbd0236032c00081bb1aad04ee2398ec0826b155c28f92b48257025c0098113025608ba096c90b135203344f5412b819a0362089c0971c95042e239810b00422a1c154927682170aa4085410d9f464cba085c47308da011c010810b021a11cc961410d88e611b4023802102163c1c9aa932f0e761c94164930f1371042e5488a7b265e1cec392855b261e003451c40a3814626e207bd323261d011e56a804681df0b24485404788e6011c4bf846d12d603bc4a391c712ee042c22080f68217011c23980ef128e471c4bb897f08da25ac3b392c125ba0e4c084820501ef03144854047808e2b5407b8e3f130903de076804715aa042c07b898482172b54023894502c60b1403240f795aa011c4a282c500ca0ad40e240ef858a03da062c2c901ed011e0238e3f12f6008403282c501da24fa023c46d08e6011c06280ef1c7e008408587810e8a0194162810d00ca0b241548906821b446407689428217181c75281b281df05448dd802100ca03bc16482c5120e2f1c4a040c5818a38fc4c4802102160192023c02101e6031403280471312042e16280ed1291011e079810d0216130c2bb85f1008e044c28840478be2130c2bb85110322011a089c17900ca1764300877f0d9a23ac16592e9032224ba086c10b018a025c2908e3f125e262401085770be22dac03281791d4a1dfc36692e9059618da085c0c508da25b42f8810b129604342908e3f12c9043660486068217485c4b28db1038903de0108064818b38fc06280ef81de0712062c5d501ee18043bf8ea70f021cac062846d129e259475493150aaa260c0018673072648ea07bc0c50baa11b428f85211c7e253c4c185450ce6130c4b8860502da104c4b240c58baa11b41fc8e3f018a14845aa896481e70d141a840ef88da0ad401e40cf92f625944a78985183a2622032c043019e2472021c04300c9033e032836101830194060891d0087010c8a2892281830304490806900c903060608923228a0192060c0c1122e38fc48a840b1d4a1e0438b874308590306489891b0182031616c86068183019428f84bd1b6a247a032c065021a4afc032c065124a031448980c1123a)) (q (ReplayFast.packedGroup 6 0x20a2026c04d029e03dc3e5814f009a03dc45f807b00fe01e403e802110460edc1068893149223e4829849d0e5e1c2c162886d15aa23cc81282c910f61fcc04681c91ac503de010861303da083c07b84730f5d03de107861300fe11cc238887f22b203dc418420f841e0194309807f08e2456440480f70ff1083e03f807b201a1cbc385872d0e32184c77483250e62103432085cb00f24c0c8ac87b50f521eb493e901b0f7e1f1423892c50f6612cc2d941ed8c2607b4238889883db20343db81ed110619041db8dd683db0334895871f0d2e456441b80e70201053e02688cf115e00840a782c500024b7c469861322b2008441d814f03da227423780110f760836066905083db01ec25392a90f7501360f6804c83f30b1416387d283db19042e581ec809b008441181f904d2045416487f303922f1c82d8897009a1fc20fcc02110460b1443641ed80420edc80941eb804229420b6c16d03c707140bec2b500da00f20b6c16d03a20714010817d0592024c163800d078629020bec1c5001a021401081e282db00840b681c503a2003404b82c91b8610f446c416d838a0744006809703d60b240be816d0f021e241638dc30e5641e439f83250a8a1a7423e8a4283d70714006808503c7074437141e1990a31ec2c48c8c839b12442a941c782d205320b0d1c1066e3f440b081c702b22c820e3c5470996071c29c8d290a79070663e8620837f27e40e289f2837720a415e41b983da1b4a0d9c2c5009d069e0108a768333104c8a0418f80420652086c2c514e903ce010814c8073036406380210026033408280f301b208bc01080130072043461684b5092e41bc5f782431842058c60691c70d01058e95580f708f6179a086c22f01e6125c83780d90a362f9c60b81631dfe04346014163845e146c0108013064a0cfc5c4905907f21ce439d8707058a1c941da8b4d261e0e4c8678c02807303cc0b18af9092e41bc01c416381e608bc28d8b01092e41bc010801e820b03640108013019a03cc5b480c7020a2bf42908364820b125c8378289020a1bb428f8be2820b125c83782890042004c12180d90226025c1af81630a3e18143bf87890d9a1a5439f827f020a05e4035818f036a0b2411c8a12831f0bf47d28c1320b22e220b1c49720de0a24010801304860364089809706be309c0b182fd00b24cf20b1c09701f6063c60a86050e9a1dfc60086cd1dfe09fc1ba84f31b89044e0b1852102262bf20b1c16306ca039c5f141638a3a147c1b2811381ce1bb2079c113049a392c0e2851f1775036606c898b1306148411740f18bd60f82065c02114d1031632180ca809f000c02785eb1286069c4a280bf018a250205fc0bf0006013c2f58943034e251425a92590006013c2f7892701e203cc2f68001129224ec01080650486174c5fe87970eee102c0238938817f000c02785eb1286069c2a08944809f06644a1804f126e069c4a2903d0005013e4a181a7128a013c2aa8541000618fc00080f112923e64813859b017e24ec49c83f5128212840b1404f8002000c4a181a7128a18fc078894903660fd47cc9027127624e42848325064e250402792f683670004078894901e6000c11a81b2834f03cc00080f11292000c0d384a1036711c449d41a781e225240008f7f240d03ce309800281e300040018de101e24cd400140f19276251400180f10bca24da078c1991286000c0788939008e38aa078c3f901e221ac4a084bd0a86137c1928ecf0fa21c6c1c9865727ea4132078c00301e603c430b894081e3000c078800301e6011c1578f7481e3251428d80f0833346fc0014163800612ac11a87390aaa1c5c4609249126d03ce0d389411272000c010806501e6251431f8de10a820a9c4a48927048617840cc893b02c600020cccf990005058e205925d0e2e1ddc2678ece81e7069c4a0851b000603c68df8942818b0204001c947018a251400185210375000e062894502c606e44a480f30332155c4a184c3037e17e4001893901e224f46ae824b003d000e0628945037225240cc85571286130c2aa80f3128206cc3c0872b0e2e058c49d9249126e1414001893d0726129c7f240f1928e06cc0dc8949037e09c40628945033215743c0872b02c624ec0788000837f251c07981be8333251c0dc894902c624ec754800081e706cc3bf8ea70f021c5c062894502c624ec0dc894901e6250c98a800081e7150c0b1893b01e643ec50d8938818b058c49d81b91292251c0e080c500023aa42aa904d0726066449e873d052d0316062823d0a9a190c4a081c103661dfc7538163127606e44a4894700022dfc49e8c330aca24dc60589388383251c04b81a7037f07144a040c5818a23fa0b1c1630377069c4a041b3837225247ac894682c700844a381b3037225240328f590f0206ec49b84331272125c2e78947038a06e44a481b31eb21e1c32b87e3000225141fc84e5256615540b1894283770194164834311fd06e64a381a7010a25020d9c51d0a42250c1768944834f008403282c9272a23fa040d159142212f431f8e7f02e208fc15780811b9d068616686aa8333176491e4023892e008a0cac0611545064e04d8db8831f09c461a417d812e3d6205fc0bf237505a61628000829b053c548814d151e024c9ca8a8b02a607120a7c14d151e0b44049414d829a2a348df8168829b) (ReplayFast.packedGroup 6 0x2820d0c3a5046e1cca0aec0211ca904fe8dd816f02ba04fa039d27506123c043c4873f006a01cc32f866103421ba425c832f13060eac0b880ce8427109c14541d98bc60d5a0dcc20f270d069e0108a7703b2069c0108a770c82172c11c82c5165a46740dc8d8283b30b244fa41a7834e07645f182c913ea0b140b98b2c83b308bc0d381c5058a084a0c3cebd237504d605483d9030d00662ab851b096a09c4107801923e204d4758876b0f0e0a443a986571e9245f495983d70152076210ac49d0ed1084e0068b2c841f025c303415b835e465a026c04d02b507e602684a4830b01340c241ef809a192a0f6c04d1ec9079e0268fc483b3013485e41b3809a3dc20d7c04d0c9106860268644833b013433c418f809a1d020c3c04d0cfd05fe026822881df378c117408581d60214077817f228a30320bfc06901d505ae0108a0481df01a40774157805e3d120a7ca81058a2cda077cf07038a30040108a8505924e54501408581d603bc0a7808504f64e541628b3716fa07120a7c0ef01d602148a2827b0dc1052624b801681df03ac042914501d603bc08f82e1237605745158a10823f0b2449840ef81d600844ff8f07038a49da042d14500422a1c0778085150103be7838021150e0d840108a5501de28bc2ed86030f121cfc82c814c81df0084290851f01de2a0454192170be20f82077c0210a3e15dc54140eb81d630443098021151203bc57480eb182211c42398bd712f22ebc080c0e7019a0a84349810081df00840778a8881d703ac503811f272a301208fc1c501df0b140068b3c81d7008454440d381a60f941ec8e8a81a73a241ed8e908187030c0ec81dd1981030e65081d7194502de33882671f7501fe2e785cb08e901b6010806c80fb01f405b823900fe20440f7407fa1c216f48f582390c8240848ac85ed0c2603ec05b807f21de43942e586f9033a0e141be80091aca016486a8493023a2f340b583d301a638ec3638e60816f43842e091590c82408411c80b680ff01f487085c122b2184c8778641070639648108239016e35cc01d807e816f43942e586d30372046c0f381af043a469203fce3d03a235cc03f86b3029206740f7407f801207f43ca407da2b243bc32082391146353c0c381b480f717a4010830d0ab501e60108065036601e44c3802100ca05cc077407980f2264c010806505920b14485827b000501e60268079131e008403287c705920b144858003178e05446b4822f094a25fa03cc02100ca03bc010806500f21714162800304ba40a203cc643047639fc4219406801f152408a8269097a030c213800e806f00dc2c78739207d011e02380ea809b013403c8605009a176c2ea807b00fa0084783882680fb00843fc407b809a175c3d085d50bb60b1403d884b260a20aa03dc2c5009a175c3d08e43009a1754783887080f31e0403e815702fe01ec01080790b9e123c1db904280f302dc08f92410a82190c38390130b7201e403f82c520d2213a03fd069100101e603f80790771047e076804c816f190c0f683b724ad01ee3c0872b009a01ec03f802115aa02dc50f81c5029e22ca05bc72b00f601fc05b818f058a047a0c7c72b10a60b1405b417f809a17fc46d80ed10ce0b140c741578042055c0bf9395018905fe40f81730fdd055e3c0939502ae1734395807b00fe05fc43388710c86152400090532026216a0bfc02103f1055e010815703f200843ec82c90ff9055e2a8863d00421cac03d807f14923e1c05b82c510a6047e806885a816f01ec03f811e80fb1e043958707009a01ec03f80b7038a055c0e891d100fa008431e817f04f6084c5248f87058a047a0bfc021102e0b1413d885e80fb1e040ab804d038a1dfc75387070dae01fc03c817f107e23842ed807d10be07240d082cb06360234462901b10e9068631490bb034101f603d807d201d06862aa8de50f4105fe0ab877f1d4e00840bf8555041e1fe441381a102e61ff2107c1570f021c1c1628173042505fe25e81570f021b5c0bf802100f601f43fc88271a82403c3fe417f8f021c1c162902d0425055e02681c502ae1fac8dd87810e5601ec03f817f0fca40343f0820f0fba0f0431e87f520a61fa2107c7810e0e083a0bfc7810e0e05fc3ee820fa04a1fa20bfc4bd0e7a0ae410d8dad216d055e1648021009a07143c0872b0e0e01ec03f8079102e0b1c3fe8093203620041b08dad104e414c406411f900a403440640b7809a083c0b6820f042a00343c0820f009a025c395870700f601fc03c8547016e0b1408f8a4902c221c442b8001090a406c42d8673109d047e162804d0e561c1c03d807f00f2214c806885b0926055c80d817f109d02de3c0820f0e8a02dc0268097023e01fc03d872b100a403440684930e0e01e40a6901b100205fe83c808d073e0c947fa411f8a8e1e043a2820f016e013404b877f1d4e1e1c32b872b0e0e01ec03f8079149205844138809029a121480d9315101a20040bf87a080db01b400f40b7809a025c03d807f00f2120414e82731016057c0a8907b09ae1e8425980b71bee047c6b540b78bf2174405b831f00550856266804d00f601e403e80ed0fb20b143e98481053a09cc40582331ac2047c6fa420f8036083a109c0e3109e4094000420f8042205c162800d10bd0836066801083db217c1628816829f403444540f79b22)))) (q (q (q (ReplayFast.packedGroup 6 0x2d40e880ac81fb320c2798c7881a32da42e885cd0b96004c01c805925c6098a056c07b0b76172c1178cb707d606ec0528ccd09e632ba052c5cd0b9602947ff86670d8208b428d91a880e7025c2db85b50b76172c0cd8515053608bc45e8cb6806b051c05c807b0b9a173c1bc8c5519a633c40528fff0cce1b0401a8c87033602dc65d81d103fa089201ac07b19a63ffc3308685006a016c2e685cb0ba200e4274836b021e325c07e80ad00f201940688059012e0a24215892f00e62622087c07b19a6066c07d8cbb04e2043a0a3c1a1017201ec30e86150c36316466b8cf319f600d4182815d0682051c64c819b02ea19847fe417580f6335c0528cfb197a3fac688885d198a3ec48c68271015603d20aec07b19ae02942e685cf033602dc65e867103a23ff40558661231a19b4662808303ca31ca0a3ccfb01fa01ec66b80a52126197c0a38d0e823316dc2da930a822717342e7831307760d4a05cc0b919ba0dfc672410f83fa060c7fe40b9817201ec6638c4919d633a47ff865f0dde430466f837919c902e603d8615200501ee2db861b27a6172c2e882fb19d201ec30e85cd0b6a18542e7809d04da34840ae80b9007203646738ce30382048408c93fb003a31a464e8c910162044c0878ce10736159c7ed8f1d076633720aec09b0b6e186c4528230817316dc2da85bb0b720e94437407b817201ec7bb85b50c36348205cc07b0b6e4bd203dc23f0b9a172c2e8807b0172004c11c82c91a8902e617d8ce880f702e403d8177047e02e403d85cf00b2088c2e685b70c3616e46158bbb184e06e43c38657182601bc69b8bff20d22e1a03dc61b0b6e01ec29b83930b9a016411f93d3012e07142e5817516d2304c80a870317fd01ee2e68059047e16dc30d93d3012e07142e5817516d218742c083ef1fee2ffc03d8c12817316dc02c823f0c364f4c01681930172147c04b8e9f02ba14dc65b83ed112105762e6823f0b9e01642e58175012e38842db861b27a618742c083ef1fee300460a807b80de01ea05cc1930b6e016411f861b27a600b405c85331a22067c65e84fb19f605740d0c3791a15057668280590a66344410585cd0bae33a4301877f034206940ae84f70b9a173c2e88137039a155c54b8bbd24ca06ac207841118b2029c0f341cd8b9a173c2e88a9b178206ac9328c59081e1044053803303d9069657d855715ed0686682827119d205740d5917f18b23c9c019865f2285067e0cf8ce8817317342e78059047e064c2eb85b70c364f4c22382230d6a340429b83d30aaa02e41f88d0519f60c2c0d086010de21e043c386fd0e2e195c1cc8397233214620d0c52719f5064e28e817785ba07120aeccab034a33a20a2c2cb02123d5a01bc49d006d0226044845f04a60ba482d8d9102220262094c1d1178e05446b481f9045d03060b791ba8147191c0bb40a184b237ba013c02709a101ee0e28f330c0901a602c812900d216d40e6807a80d304a403485e90bea16f40508acd157e028c0ae8af8814717cc2f485f515b617c411784cd096a0c9c924886b0e361c54580874903b2136c559815109c6028a050c129014218ec2da807b0a9a404a050c14500d204a42f485f1045e00840c981a100f6028420582c50d0603045a641a1825201ec2f481a100d102862de85c101410686162827b1645064e09485bd02bb47ac03d414580d204a42f485f3061a479a094c0690bd217c411785f50be6174c5d68129028a2e8456d824302ba437425a8be7272a4d520aecb71064a0c9c5088be6828b04a42f485f3175a17d40a28acd15e22b9c55f849b02ba10b438a87170e521ce474e87090726145c580415d864a0c9c5088af8828b188c04285e90be208bc03485f3175a05140ae84b50486179c03c415d8bd201a42de815d177e47ac942415d8c46021403485e902ba0b141648b4d04f6285a0aec5e900d2051424d82430be62eb42f8822f0bea174c2a18a1125260c9468b90dd1ab213e42758e28828b01a409485e90be62eb42f8822f0ba600445c18145096a305c2f48069272a4b0a0a2c24321ba0c941938a11182d04a62da8128818312d412185b30dba1c74130905480d317a42f8822f004217cc2da8a7b14da01a40ca80c1153221ac52f8129893218f47d240c18b7a47ac01085e90182156a050d0290c5a40b2005cdd30c7a002c17880a08217042c23a400b80b24394117863d02522df411c854720420b9c451824f0afa363c0cb800b06324c9a094c14505ea04a20a2d0e500420164350855a80b301649ca805906c2057402c85cd034218f401091bb03263c1c2a184bd0a060dc45648145093e0ea20c9d01d02bb057402c83612376150c2de81a10a06177490d83a882bb0164060c63d0a86173431085c1023a3b3202cc38d1e0e0714060805902b9030602c901d0ba618143bf87210be6170478381c50342008472a8ecd021228240e289ff0bfe030480b82c9037d016602c854702520b9c0c985bd0c5a08c6423853683273c1c02c812905c2064c226422980021e345ec40c194662a0453a930f0181016602c81298c7a028202cc1d11e0e17fc31e82f505e2151c6eb88490afa093c1e9805901f611d4092811d1c7237246fc88651cf6359402e8129040205fa02cc0590afa488210ecaaf148e2cdc58e89410bb6489210dc1c51ca906860d0863d1092) (ReplayFast.packedGroup 6 0x17342e585d100660a8c178805700aa07440028cb303fe08ac35f8663119201c4018803a800b17342e881fd04561afc3318f491f5e232403880050062014463b8c7f0f7209dc07a8c7480ab01ec79a805b045a1afc35d86631e9223240388005006200ec0fe8051190a31fc0c28c8880a31ab40908c5f017631aa01dcc63024231e2017c02f1e6d00ce03d802d003a001c0d680090b9617440ca861d0c2a186c01981c100620b247a240338b9a173c2e8805101be1ee409081d102ae31a2016c055187a00cc0168c4d006a314c62b83d9024230ec1d9803b027101562e585d10066065400e8007188607f402f803518a602a42e78df100b201cc02a83d9010e3aac09982c902fd021e00385cd0b6e16d42e585550a22021a02ac5cb0b9a0154043c03918b101ce4c880cd179501560198df100b2001c2e685b70b6a144462c85550cba0a24617404b826e017c2e685cb0b9e17441308a5114b201947a18a5b019201640ad81ef14c20b549084033803a00d40198c52805b00d4629801d005a00ce2c58c58805b00740168055006630ec0258007188607f401a8c53015217342e782270d7a19b40398159010e0eac1d78f910ffe3142043c07b0c3600cc01a8c53003a02a40168c3b00aa012c0038c4303fa089c35e866d0d861c4c03981f30da21e3c1ea8c5b0a663142039c5d10b9a173c25d83ab010d012e2e681d103ae08cc622403398b200cc01a8c53197e31441ea802d003a001c62181fd015217342e7858b0da2089c1d586bf1d363cfc1888c4f09e622c2019c02d00aa00742e681d104660754622402d800e01ca00ec07b006a33446238007195e3cd400e865f00b601ec66382f1199208240c28cd4803b01ec2e685cf0ba202546658faf119201c46518c67006231ec66380b7003a023478e4007800e00d403d802d19a200cc089804b03a602d4661404b80f600d400385cd0b9600b468280330336173c30d85d1015a07dc0f88e9f025604846424033806a338c016c007005a029c019804b016b0a8c74f404b8172020c02585cd0b9600e40908c768097030c2e885cd0b96004c2e78155185a162c025812b0169012e03d80c30b9617342e8801302aa30b42c5858519b2087c0cb802500f617342e585cf0ba200e40258c7a810701ec66b8cab03a63312019c0a7005a01ec01a80331e6a001c30d82a31d3e07c40568cd71956020c66240b580f6048463d40ad8b9a172c0618d44814f00b403d81b681073ebc0fd86670d823b5a016c033000e00d403d819b0106331c0cd8ce9018606340a0807b1e6a162c0538b7d03a216dc30d802d03ca31a47c088c8814f172c2e68c2d0c3a173c30d85d11102478466e83d109d9020e0cd8141000e01ec30a8d4e806700cc0cd8c488067001c62c80c30b96173403d8c47006a314c2c58c2d11de174400980a90c3606dc62080b5270205540fb81f1197e3a7c6288283050e0f546258c3f03fe04bc0bf4007800e316403d8035015a020c00384e90c3634140198d110a1633ec1c58ce90336029a056c083000e00d407080ad0a1634146888033806632ac0cd8ce8806700cc2c4820103b609f2056c03501c2062c041800709d217342e88cfb24da0e2c4408cab00663ff432f86ef1162340429980ac81c3001c62c40a783ee32ac65f80331ffa34047c28f388107001c03d8cd6800f020c03d80070336331a041c08300f6001c623803519a213a4651915b0cce06443ac8146810701ec0038c47006a334405384e90b0a33642858ccd071603840cd8ca322b600cc33090050cda333c65f8c670a6602e404140e180f6331c003c4e9006a038400385870b16341c285803519ea0e2c03d8f35022600cc7d790050cc233fc3368cbf1f2631ba003c0e109d200d40c88119040205740cd814700f63cd427487550eb61bbc33480711f5e001c0898cad0ee2142c652415d8232080427480e1006a0644671815d19d61d543ad850b0dde19a466f9143000e1dc208cc4e901c200d40c8811882bb13a40a3411980f63cd408c81478a4a071429141198eae3daa089cca70336338a070c1910b96174401a8c530b16065405484e902f217340708059271e07142918af70eae181435f877f0d9a1e1497440e198aa00d4629858b00f617342e5861b0ba2149461687550dde31240cd8c41016a4e041ba81f7189e32fc4588c50818716dc30d8059012e09246c240b59882134c6264035806a02d410f8842817301ec0618c6718c2074c63240b5806a16dc05a861b046102d62db861b042e14e201ac03500e502ce1f383eb0a6d02b635b8cc480e701ec0d84035817200d40cd85b50b6e01541b9851500e6172c11780a50226186c1f586b5117a16d430a8632814b32dc85f4073817200d40cd85b50b6e01541b98515022601642db861b0ae614da01ac0b90b6e16d401a930b0172051c01a81190b96173c0cd80a5012e08bc07e8671016601ca052c0b90b96051c2e6819b0ba2004c05680350232054403d85bb0b9e03441178cb701fa0fac33880b7016602d40e88c3f191e324c0dd80a4815b02e40a3803502a216dc2da85cb01c202b4627819b0a2a057462141198b9a172c08c8038815b03840568cef02a216dc2da85cb0336145465a815d80e60344087c4f3045d02b60a885cd0b96173c2e882a30232066c01c801301a208bc07e8671016e)) (q (ReplayFast.packedGroup 6 0x21430b91591a6a00bc164939513dd00be01f802f031200840a68169059205cc4fe402f805a02042aa802f17f2155c0788bf6805f128401780418e4a1cec256402f894200b404084cd0082010c2ab802f17562f4c770404395c63bc45d440418aaa03c4016403f805a02044b7896112ea25341fc8701046a25cc2aa80f0803b00840028041010a188c01680450c261904239801d14e2354c0218a65145a28bc073840b08a61ed439187f714a90076002802d0c2611cc3208045010a007456f8ad112562b0c250818922560b242aa871713661ce43da84ab0f222adc1fc8ae4803b00b43098473008a0104042801d059227bc157807c803b007499f8101173100762f0801d002225bc073808e803b00b4320801d25ca00fc16280be807f001497287b5129a0c9c01f850905960b242aa93fd12050076016895901ce0072022d15900590106042802d179e184c239897117ea2e9c0108a8125ca4564570403f9ea223b4924403b811207d201cc2cb069d00b6010803b007e053c01c803f00760084020811f0059010602080210072071404b803b0686295421e806d14c9010601c81c5041e1e043a28097007e01040a8815902ce0b1426a80c7008a0d0c5844045887a137458c83250291010611c8039038a083c3c4873f0546025c01f805901d60adc1628001161210f458c81610df22c9c60e8b38807f00fc02282390076008401c805901d603b400681c9178e2b845408bff17ea43d40a88b7500963d643c087870d8a195c91680410d623002020c02100822a02025c0ed17fe151c28f8c010c86167469f823a808b00ec010803901da27fa020c46712e203345d3403f9ad200e472181c5007600844ff403b8076009401481868077008401d803900b24e5401f80c5150a05340758a1114560b2c1e192111d5629c45cb8a82807f008401d9395066100ee9ca811f000a00e42a184bd01824e5402c80eb00760b2401f851f1c7e28449498a0113c60c940c0889f0f9a27ba01fc039272a0b244fe803b00b203ac7ac8d3505b2275201dd395018a4aea01ccbfb00422a1c1628b3b000a02140b58039180622ec0948c0d047a1f540928d82807300840b5817318b900d625e82128067100430740318aaa155c077402f95c20204572402d933e05b4540401d855e03ec6e5400780422a6a002c00700f6185430d859d003a001c00285cd0b6e16d42e585cf005a342c0228ce5190e068c2888038805b001401781a9005900be003800506fa49b430e85cd0c2a172c2e7861b19d200e402281c0805b00141be8383000e00bc0168d10805f001c002837d24da0e0c1c2807b0b9a172c2e780390346011405281e118ee19f4640402d800a33ec6798cab034622e465e401d800a00741c28005003a16d42dc8c9708ca34241bd8d0b000e343467b926d0059007600e802f000e01ec002838306fa33bc67d8ccd19fa325467c8cf501a6161c100805d026202a40d983b3009a31b2017c01d000e01ec30a861b0b4216d431785b70b7616e46868cd3192e11946848d0319ee08041f2805d026204d42c4873505de21bc18c84e90ac100760038355233649b400e8d0d192e3424685802d889e13bc0d3401d86aa466c03f4007800a00740d48005005e01ec30a861b070a16941c1837d003a001c016861d0b9a16dc2da85cb0b9e17447ad803919ae32ac018812d010614cc0ee83cb1af231ca018c005005e01ec30a861b070a169400385cd0b9600742db83830b6a0df47ad803919ae068c65e81fd19f633cc182803f005a37c468283d7015232ac0f891610a66012c1d68d00805f342c016801d000a00c40d1802e806300b4002837b06ee01ec30a861b0b4a17342e58cd3006232a2003c02d003a001403d85cd0c2a172c30d81a3000e334c6548d0b005e0dec1bb85a50063340c678858b09a630b2017ccbb1a1616dc2da85cb19ee14540874007800a0df401785cf008a172c003402f800a00740d1802d0c3a16dc2da86150b96186c1a08c87070a0df41c18f5b01fa08ba016c02d005e173c02c800500d617342e8809705122f044c48a9b15f603340838697254900be00e8d0f005e0bc4676402d803a155432e8eab005a00be0998005035201ec0d18d0b19ae32ac65e8383070a0df40ff805f026e33cc6828cfb008202a41ec8135060a067478f81af235e45fc0558c9904e203d2016c01d1e021e2434a85551d5617342e5802d005e00c40908c87096e34cc082402f800a0e0c017403180f6334c6cd8c70805f0014035807b0b9a16dc2da86150b96186c1c2837d0b4a3d6c01c810701b100b60028097035201ec2db85b50c2a186c6548383070a0df42d28f5b01a10076002807b0b96173c6638ce919ca0e141be838319c6337c66e80a90b1611d42238ba50dee3cfc36087110d1e0eac1d98c691af207441164007a33611d2002c07b000a185430d8d46800b00cc016801d000e00d40028cb9006232140178121194e3d8c6374031806200d400285cd0b9600e46824031806a001c00285b70b96173c97a84751a0500be03d8f350b9a173c05b812103a200bc6374005803a00142c5803300f600d40168f35000e187430a861b197a00ec32f88c900e231cc0188121068100ee0fe805b1a1e0f640c28d55031e33b464f81311e9a3262019c07b000e06d2002c07b006a00b479a801d000e) (ReplayFast.packedGroup 6 0x45d2003c0030036003402c91c70006005c00a8021003a00b401c8a3300c6001c52c85db093a0fe476a40398006005c016801d004200549a482c9142a2b5c4ec402d802a0084504401b8036009e71f80028037018402c8003002a006c9ca801702c22b7423383950c0a1dfc3c48ea70d9a1cfc0678027007200b402b8d1509421c2455d4039802a2cac5a784a1007100b601080150219009e00a8e4704522baa00dc17d0007000c9ca80030686009c00d803d00063b0c10787890e7e005401f814a804f006c00a8059005a1e040218045130a009c5de40458086005402c802d0f121cfc3c0801b008a009c4c4897b129e017c06740458086005402c802d0f121cfc5e0801116be017c38484a11739009e38b8027019a49ec868840920ce0072021c01b002a0164016803d0f121cfc01081c7007f2c3482c8b4a807b0b14013401b802a000c01380210a9a190c02686f904760a8c201801b058a087200dc54d0c86008c04e81250275000e02c8003007e27b40088047003646ec0b78151004e008478087811b861b14508922d1a6a0ce406387f10df600f400e403f8592009a001c01b0bb6009c30280472376054413180c71dbe0b14164816f0bfe150c25e803f0086000c48286fb0089010e0138059121900fe69a80468037011c01380590042006c04b91bb02a20b2402e803e8037011c00d80272506011c8dd815100b2009c16489bb1eb21e0402188fc808f009c00a804713cd018601080151ca9011e013804700c201642ff8015004e218c164802d0f021c5c8689055003a418c0df4061804e005406682c9120d011e00a800d10c5009e0108059004e29bc0378021003628ec2ed86050f021c5c09f801d0e864662013c06f272a00840388dc300de00846a5807100c2150c25e80c1029a009c42c87f10596484491980cb14c6011c75c40278a86009a038c06f0042352c030814d00e204fc00e40718baa3c043bf8ea709461e2439f87810e561c5c00a849d21a2480c8cc87090e4d01be02c80211a96018400a8007029a3c043c4873f078629d4037905914b101be037869d003901be4268f0080bf0fe423f805a807b1dfc7538783251221dc6c5402b813600aa01dc54505560bdc42c4039802a1c2458640358986070c1ff401988ea0e2200ac1e3038a00540398071006a03b404b820f0f021d1402c927116222c5400c8b0f0072054426b85ad0baa1c5c21780c7101628f476f80be8073017c11c88c6806b005404b843d00e600d401082b100e217fc16281950032071c52d83c31a26294a01ac059002a01c402f820f0f021c5c3a28097058a29841258273101612040a8815f018e41ec01a90d1007a2e4a00ac01500e201cc5b18039160a0b140f5403980b22d9c00c8b6100be117c01c830e802b0054129805f041e1e043958745012e416c01d806b021201bc0a8801d0726476426b4015841e1e1c32b809700e600847a9805f002a139469b82010aaa0fe403d87810e0e07442a38ffb0726406c91f83b480f7008458f8073004201647a98019164900f600e85f9007901ce0a9805e80e30d0c02fcd4b02da017c01080ed115901b6243801c80bf01b40e282a3004205b404b85ff01da01cc03882c5000227241fc805f1b4101ce02c816d038a006416289ce80e3071410787870cae025c2c6855502da03b403681bd106a0712036c1c5004201640b6820f0f0e195c04b85ff135600644d2806d0b1a155441a406d8042024c15183f91332017e00b8d13074101762ea85db137500d625984d6801f003c01a405ba0c6007202ac05b00e2017402a8c1700422a6403c801d00e630c40b0805f177e01b45f2805080e701740108a9917ce003457c824300e200742a381c900aa30c42ef8c1700e6155429d8393205a12cc171407388262ff4854879702121cac607820480ab017431e88610042015454c407180ba008454c806b2351016e02d8b4c80df1324161405b858a016a036cc2d17160fe46188bbf00d600746e0840d25e61b241c9822f09860b0a035c115092607248e4405f806e2efa02eca1700424d6a02dc0211531015e162800680ab0b1402c8b4c80a303343a54005800a1f8a026c0052025011e00291fe807b001446e4033800a1ed2014c0051fcd008e0028620802f4afc1a5801700b2005c24a833f005211143398fd10215005e24a833f0052110c20e8409008e00f47e8809f004619cc00e80f902f6237c045808d002e00cc6df8143009a014413581650442039c3d892ab26fe35fc8a08d811b7621a45ab83db07f64ef2028c00115e22f7c32a8c24809b0714016877f0f121c8439f84ad17b22bac4be8c18806719cc0118495067e00a4221841d007a237c046803280530d2c02680dd067e008c01e85450052086c19f804d0a8a00a406e80230ab500a60148495011a077c8f9404d867e01342a28050809b036c06a8023011a0392019c21b0ab5008e011833f0a8a2e6c0198495067e110c2e385450556100404e802b839602ba011c33f01aa036c0268023083600ac1ce82f701323cba028c0db01aa09e4732404d81b60cfc2a28029006700cc4148858807b00847e8803c80970b244e0404580de0072021c0cd08a2098a01fc9b1132a3b7c47e402f96da25440738abc805b3c04499401d805a3bb4042802d003a185c8ac8d35005e0084538802d003a))) (q (q (ReplayFast.packedGroup 6 0x140108027002e00d400682c5003e00040388047005208d401881c3013900560be8002800f001c045400f8bbe421482a40038042000c00280808007000c005800e8007002c0118019015e0b1400080470072000c0718551005201cc00a8f82800701e40018019015e0b1401c802d007e0c9c0118029008e00040289155011e1c6c38b870b0e720ed43848393010a021a016c3430033097c00c8080805300041fc803e8047008c013c021000a0152011c021003f065400c80368037023c0114013834e129c712400f804200d2006c0750042014c0b0800d010100160068543001e007c002400f9c7e003600282c901e6004c007801b004e00a40068ad500f2104c24d802100c245040468194805302bc04440278036004c001802100de01fc02f80631d9e1c5c39c80270a8200a2013c14d032a21ac1fc8083260a4abc01640138026006e00b801a8027004c09e80050592004c56a802100060534031819507f24b240168103110e020a009c013000a150400f40138042001400582f301060b240a68063032a00b40098066803f0b24014401b8a8a011200cc2c90009003e010806e800b01641fa80190c8600146bb8082800b02bc00c928700d6006c02e801f00d2003c0018327001a009c02685e1000a103425a803b0212437412080a8807702bc00c928700d6006c02e801f00d2003c001832700ae0014026849d2661006602c83f5015e007c034804d000a006c02e800d004e015c03d84990076051400c4059815e015c002801f00d2013424e801b00ba016403584990032042483290b280b302bc00f8069009a001400d805d00ae016c00180c500b201ce24e93190d920c94056405b815e015c002801f00d2013424e801b00ba0c9c98c401f800a006c05780570a8a15042a1806b00f6000c00f805b093a4b24026405b815e006c002854500d6150403d854300060174193931900ad007e02e8057003e126c06b4005803602bc02e8057011e025c00285450a8601640358003064e016c00f87d10726029200dc01b1c7e000a00dc0af002e022403c8ad500f60164039801b0105022604a80070c32024a00dc4b5015e003401380210036090c02b821502c60134964801e80e702bc006801700f2015c56a807b004e4c140268089012612740cc80728127125c04a809301423a3c9764089811202540038618811302bc982804d001a005c03c805715aa01ec013849d0112186420484172282007a044c057004e01e408492ab00e7221c00f40458932006401480af008a00a4057806900e602bc01480ab012e0424862872d0e324c0c03c40298042025c034802d00be05340148089093a065424c801902124314398879d240e0b4c0414097812a027a044c02100be10340a68069005a1274014819500c60fe400680610bc21b2438492f301061cdc1c984c31d4e14dc2aa8088805300840a6805f00d200b4057800f000600a40848095093a4a1c03f9330805302bc034800f00060084016805f013e1034943807f24a605c403080830bc212d4014920921b900a6016805f029a0a4c0304019816a01a4011801924a6025c050809f05620be401482fd057a35f42e385c10b8a1aa429b8579032e11ac0218dcb1c76393c6fd8fab016207fc34f4019a4a60e8c1f383ed05f20af442c8d7d0b8e17046ec86510c3211ac00c40b5812e027204fc097013a0264052409783960b0415f85c51f7d024e0498097013d01a65248069203902be05781c920b60afc2e280f6815f08e408d8d82815b43ec04140a5812a023c05240ab85920172042c08500d9022e045806c80e70b2402640458592015a021c0730086126c02240a98c8609b40dd40a788ee045a00ec48900390296245801c813f123400e4099874a007204bc3a70039025608a801c8127109400e408f89260072045c48f0039021620f801c806f0154042403581164e54001802d006a00740a6849d006e018c1fc87690106151c04783931ff6155401b8063029a0fe40168035003a12749ca8003046a1c24037873902c21c5c02f807f2331023e031814d07f20074047816100be01fc7f2902b0ec9023e0a6801d258201ba01bc035003a00b40a68017006e017a01ac08f00c6024c1cf803505bd024e0478063005a4e540018083073e4e6c76c8218811f0eac04780930aaa37942a381c306da3fea049c14d07f200b411a806f1a26167a047c063272a000c0168083029a0fe43b4810309420c9403f91c100dd02361fc80628117356c0ca408997fa189c037849d00b501566ad80808007000c02a4031800600c2043c003277d01e60018078810b000c3414083800608ba040c0030ab501fe0018f4280f7000c101407380064a6a038c003166101be0018a7a80d7000c4ef40638006297a030c0031471017e0018a6c80bb000c4f540598006288202bc003141d01360018a24808f000c5ad404580062fca021c003184900fe0018b12807b000c559403980062c8a016c003154d009e00189b8803f000c4fc401b800626a200ad1ed0039001e20c801c8007009c0018ad5000600840038161003e000c003816100b2005400b8add0c0a1e2439f801b005a30645c69059185d006e02c80150006001c0b08add0c0a1e043628239003600842ff919d02a235a40098365020a48b2016c003000e058400d80590bfe01ac07c865d16f6) (ReplayFast.packedGroup 5 0x4cac00e400780023bb4009800300220034877915900420054569892d15da001c2ab800e802b0004776800b002a005e164807d13e1005600080030022002c08082c900fa2412009c00121de3bb4006800922b2190401980050026127400d808f012a00748ee80a4802703ec25687371d4e481c7388dcb07f200ba006c00122b2000c6a5800d002225745e58acb1dda03ec91c8b9e801b00046a5800b1dda003403e84e6801b000403e8001001243bc87085c122b219040198d4b0056005445182f5057a0aec088801301d21cb438c800c802b000400490e10b8219040198d4b0c260e0c03b8a11001a1c54394801324f2000400490e10b8200ac8ac86410602469411988108027042404a8f5f1de6129c611400d8816002c001927b23663b3a004c00122b2000487085ed001601f400482c500950026000807d000600846e1800100fa002c162800b0042013c08089c6800b00046a58613004243bc1c2837f22b243842df800d023a01f400b840707ce01b400480a714220012004c0010c2645641c290ef1a96005c25f88a305ea003408e90e10b7e3bb4872840707ce01b41f581090ba617041bc82b105763a7c05e8009034e004c9a882d71c9d003600090e10b7a003430f84991a9602cc203400d8002184c8709159070a43bc6a580210c8240e400a8407068634d41e38127001a028c10840158002438432090390b7a170404d83e707d6006415e8015024e003403e81cf0a7d0066000809b0c2645641c290ef05ea228a00ac0010802184c8729159070a43bc3208fa906023e9c0f4826e801700040108017029a005400c800b14c2062400f90ef14b6155c07f8a5c803f00040108019002e01940a6800314a200540058a610942102c1528a2900823b8200cc001228a000400a8021029a000c6a5801914de29ac1fc8701237e29a200cc0010042352c00a8065029a190400c801f1422150c192801b1d9e126c38a93190e420fe49878a36803f000400c8015081600846a58065029a007c1fc8025237e008a012c021029a0fe400a870110d62a6a011ca35154212848a0401f802a102c0108065029a2a9454b8a3709423b8a00cd1590001005600080ff0042000c00a8a63002e294c00c8325064e284453a40198002008400a8a79237e00540d38001002a00840a6801714a60fe432082af21ca29f408186c914ea12742a1801a802f179400040159dda0002006c02100064cda003c20d0299001601287b90421000e95f8001801600140108081004e000c0108007001a010c0028015006a000c00b8021001a007c162800100e200f4014819900f1001e00280210102000c2a380070132)) (q (ReplayFast.packedGroup 2 0x1db44fd400f80020034004800721de190401980031a96003c4af820712ae2634258886b0e7201244c4400f8002002400391591dda03ec00686410066001400580030202039c68e8b66801300040038eed22b2002c001801117c22bcc0808980800f0004776800b0026005c0008009000e1904253808f012a) (q (ReplayFast.packedGroup 1 0x140078ac1126a0244567400580020034004800722b23bb407d90ef0c8200cc002800300162e8c0d38b7312da03341fc8f891b26371c5f481230592) (ReplayFast.packedGroup 0 0x20abc0009145000200348ac86410066000c00580070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30050 : (runProg 6 (evenMask 217) (s30050,get4 s30050 0) p30050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h80 h84 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u78 Z787 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30050 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4271,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1139 7),Z5287,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2057 100),Z5825,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7395 u111 111) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4558,Z247,Z247⟩,⟨(R Z1366 u28 28),Z5391,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6138,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,(R (R Z7768 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4773 u76 76),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5506,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2651,(R Z6666 u116 116),Z2651,Z2651⟩,Z3666⟩,⟨⟨(R Z940 u20 20),(R (R Z4888 u76 76) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1857 100),(R Z5735 u112 112),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2876,(R Z7050 u111 111),Z2876,Z2876⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),Z5310,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5850 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7615 u111 111),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4602,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1424,Z5411,Z1424,Z1424⟩,⟨Z2407,Z6354,Z2407,Z2407⟩,Z3449⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4796 u76 76),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u65 Z1704 65),Z5548,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,Z6801,Z2677,Z2677⟩,Z3716⟩,⟨⟨(R u84 Z1002 84),(R Z5201 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,Z5759,Z1908,Z1908⟩,⟨Z2928,(R Z7171 u111 111),Z2928,Z2928⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z5331,Z1235,Z1235⟩,⟨Z2186,Z5974,Z2186,Z2186⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7727 u44 44) u111 111),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4646,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5463,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z6450,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩,⟨⟨(R u65 Z840 65),(R Z4820 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1750 100),(R Z5567 u112 112),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6890,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3763⟩,⟨⟨Z1051,Z5226,Z1051,Z1051⟩,⟨Z1955,Z5778,Z1955,Z1955⟩,⟨(R u121 Z2957 121),(R Z7245 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4402,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1305 30),Z5372,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2236 u111 111),Z6046,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3352,(R (R Z7751 u28 28) u111 111),Z3352,Z3352⟩⟩,⟨⟨Z493,Z4691,Z493,Z493⟩,⟨(R u96 Z1583 96),Z5482,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2608 u116 116),(R Z6546 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3612⟩,⟨⟨Z897,(R Z4868 u76 76),Z897,Z897⟩,⟨(R u100 Z1792 100),Z5712,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2848 u53 53),(R Z6972 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3822⟩,⟨⟨Z1103,Z5267,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5801 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z7276 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4279,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1146 7),(R Z5292 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨Z3107,(R Z7530 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z290 78),(R Z4563 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1378,Z5396,Z1378,Z1378⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6158 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3422,(R Z7824 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z4781 u76 76),Z599,Z599⟩,⟨(R u1 Z1669 1),Z5534,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2657,(R (R Z6690 u44 44) u111 111),Z2657,Z2657⟩,Z3674⟩,⟨⟨(R u84 Z945 84),(R Z4893 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1866 100),Z5740,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2888,(R Z7097 u28 28),Z2888,Z2888⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4314,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1206 u32 32),Z5316,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7630 u111 111) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4618,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5420,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2423,(R Z6386 u44 44),Z2423,Z2423⟩,Z3500⟩,⟨⟨(R u7 Z716 7),(R Z4802 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1730,(R Z5552 u112 112),Z1730,Z1730⟩,⟨(R u117 Z2749 117),(R Z6843 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3733⟩,⟨⟨(R u84 Z1010 84),Z5206,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u69 69),Z5763,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2940 57),Z7210,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4366,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1248 57),Z5335,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R Z5990 u28 28),Z2200,Z2200⟩,⟨Z3319,(R Z7735 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z444,(R Z4655 u112 112),Z444,Z444⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5468,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6498,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3569⟩,⟨⟨(R u65 Z849 65),(R Z4825 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1754 100),Z5572,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2809 126),Z6894,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3780⟩,⟨⟨(R u117 Z1058 117),Z5230,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,Z5786,Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7253 u28 28) u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4413,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1336 u94 94),Z5377,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2240 u111 111),(R Z6062 u28 28),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3359,(R (R Z7756 u28 28) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z509,Z4703,Z509,Z509⟩,⟨Z1590,Z5487,Z1590,Z1590⟩,⟨Z2613,(R (R Z6562 u28 28) u116 116),Z2613,Z2613⟩,Z3633⟩,⟨⟨(R u84 Z903 84),(R Z4873 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1797 100),Z5717,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2852 117),(R Z6993 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3826⟩,⟨⟨Z1114,Z5274,Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z5806,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3045 121),(R (R Z7287 u44 44) u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4286 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),(R Z5297 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z5837,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3121 u116 116),(R Z7589 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4582,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1388,(R Z5401 u112 112),Z1388,Z1388⟩,⟨(R u126 Z2382 126),(R Z6194 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7831 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z631 78),(R Z4785 u76 76),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),Z5539,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z6710 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3691⟩,⟨⟨(R u84 Z952 84),(R Z4902 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5745,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7128 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4331,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1212,(R Z5320 u112 112),Z1212,Z1212⟩,⟨(R (R Z2160 u44 44) u58 58),Z5862,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3259 u125 125),(R (R Z7650 u28 28) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4626,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5428,Z1447,Z1447⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6410 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3506⟩,⟨⟨(R u7 Z723 7),(R Z4808 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1736 u36 36),Z5557,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u117 Z2758 117),(R Z6847 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3739⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5212,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,(R Z5768 u112 112),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z7223 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),Z6006,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R (R Z7739 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z462 u14 14),(R Z4670 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1569,Z5473,Z1569,Z1569⟩,⟨Z2570,Z6514,Z2570,Z2570⟩,Z3575⟩,⟨⟨Z864,(R Z4854 u76 76),Z864,Z864⟩,⟨Z1758,Z5578,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z6898 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3787⟩,⟨⟨Z1076,Z5258,Z1076,Z1076⟩,⟨Z1976,Z5791,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7261 u44 44),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4190⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4419,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨(R u100 Z2276 100),(R Z6086 u44 44),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3376,(R (R Z7760 u28 28) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z519,Z4722,Z519,Z519⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5492 u112 112),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2620,(R Z6614 u44 44),Z2620,Z2620⟩,Z3644⟩,⟨⟨Z908,(R Z4877 u76 76),Z908,Z908⟩,⟨Z1817,Z5723,Z1817,Z1817⟩,⟨Z2856,(R (R Z6998 u28 28) u111 111),Z2856,Z2856⟩,Z3830⟩,⟨⟨(R Z1124 u94 94),(R Z5278 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z5815,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3055 121),(R Z7292 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),Z5302,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z5842 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3202 126),(R (R Z7593 u28 28) u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4591,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,Z5406,Z1392,Z1392⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6226 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3441,(R (R Z7850 u44 44) u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4791 u76 76),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u65 Z1698 65),Z5543,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6760 u44 44),Z2665,Z2665⟩,Z3710⟩,⟨⟨(R u84 Z997 84),Z5197,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1897 u53 53),Z5753,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2914,(R (R Z7135 u28 28) u116 116),Z2914,Z2914⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4342 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5325,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2175,Z5872,Z2175,Z2175⟩,⟨(R u126 Z3291 126),(R (R Z7693 u28 28) u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4638,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R Z5457 u112 112),Z1487,Z1487⟩,⟨(R u57 Z2522 57),Z6430,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),(R Z4816 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),Z5563,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6885,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3759⟩,⟨⟨Z1028,Z5220,Z1028,Z1028⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5773 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z7231,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,Z4390,Z88,Z88⟩,⟨(R u121 Z1279 121),Z5367,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6022 u116 116),Z2219,Z2219⟩,⟨Z3337,(R (R Z7746 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z483 78),Z4682,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1577 u32 32),Z5478,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2584 u58 58),Z6530,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3608⟩,⟨⟨(R u84 Z891 84),(R Z4860 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1787 u36 36),Z5585,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2832,Z6910,Z2832,Z2832⟩,Z3799⟩,⟨⟨Z1082,Z5262,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5796 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R Z7270 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4546,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1362 u28 28),Z5387,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,Z6118,Z2310,Z2310⟩,⟨Z3384,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z543 u76 76),Z4731,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5497,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2629,(R Z6642 u111 111),Z2629,Z2629⟩,Z3651⟩,⟨⟨Z917,(R Z4882 u76 76),Z917,Z917⟩,⟨(R u100 Z1849 100),Z5729,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u117 Z2863 117),Z7040,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3837⟩,⟨⟨Z1129,Z5283,Z1129,Z1129⟩,⟨Z2044,(R Z5820 u112 112),Z2044,Z2044⟩,⟨(R u121 Z3059 121),(R (R Z7358 u28 28) u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4274,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),Z5289,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2062 100),Z5826,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7491 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z4559,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1372,Z5392,Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z6142,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,(R Z7780 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4776 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1659,Z5507,Z1659,Z1659⟩,⟨Z2652,(R Z6674 u44 44),Z2652,Z2652⟩,Z3670⟩,⟨⟨(R Z942 u20 20),(R Z4889 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1859 100),(R Z5736 u112 112),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2878,(R Z7085 u28 28),Z2878,Z2878⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,Z5311,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5851 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,(R Z7624 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z338 7),Z4603,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5415,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2409,Z6358,Z2409,Z2409⟩,Z3488⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4797 u76 76),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1706,Z5549,Z1706,Z1706⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6808 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3718⟩,⟨⟨(R u84 Z1004 84),Z5202,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1909 117),Z5760,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2929 u116 116),(R Z7178 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4358,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1239 57),Z5332,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨(R u126 (R u96 Z3305 96) 126),(R (R Z7730 u111 111) u116 116),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4650 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),Z5465,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6474,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3551⟩,⟨⟨(R u65 Z843 65),(R Z4821 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1751 100),(R Z5569 u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6891 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3775⟩,⟨⟨(R u117 Z1053 117),Z5227,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1956,Z5780,Z1956,Z1956⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4403,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5373,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2237 u111 111),Z6050,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3353,(R (R Z7752 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z496,Z4698,Z496,Z496⟩,⟨(R u96 Z1584 96),Z5483,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2610 u116 116),(R Z6550 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3613⟩,⟨⟨Z899,(R (R Z4869 u76 76) u112 112),Z899,Z899⟩,⟨(R u100 Z1793 100),Z5714,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2849 u53 53),(R Z6979 u111 111),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z3823⟩,⟨⟨Z1105,Z5269,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z5802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z7277,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4282,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1148 7),(R Z5293 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3118 u116 116),(R Z7568 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z4567,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1384,(R Z5397 u112 112),Z1384,Z1384⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6162 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3425,Z7826,Z3425,Z3425⟩⟩,⟨⟨(R Z620 u14 14),(R Z4782 u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5535 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,(R (R Z6694 u44 44) u116 116),Z2658,Z2658⟩,Z3675⟩,⟨⟨(R u84 Z947 84),(R Z4895 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5741,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2897,(R Z7103 u44 44),Z2897,Z2897⟩,Z3864⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4315,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5317,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2145,Z5856,Z2145,Z2145⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7631 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z387,Z4619,Z387,Z387⟩,⟨(R u96 Z1433 96),Z5423,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6394 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3501⟩,⟨⟨(R u7 Z719 7),(R Z4805 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,Z5553,Z1732,Z1732⟩,⟨(R u117 Z2752 117),(R (R Z6844 u28 28) u44 44),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3735⟩,⟨⟨(R u84 Z1013 84),Z5207,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z5765,Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z7217 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4367,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1265 121),Z5337,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,Z5994,Z2202,Z2202⟩,⟨Z3320,(R Z7736 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z454,(R Z4662 u112 112),Z454,Z454⟩,⟨Z1553,Z5470,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩,⟨⟨(R u65 Z854 65),(R Z4850 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z5574,Z1755,Z1755⟩,⟨(R u126 Z2812 126),Z6895,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3782⟩,⟨⟨(R u117 Z1064 117),Z5232,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z5787,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7254 u28 28) u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨Z141,Z4414,Z141,Z141⟩,⟨(R Z1337 u94 94),Z5379,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2241 u111 111),Z6066,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3372,(R (R Z7757 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z512,Z4706,Z512,Z512⟩,⟨Z1592,(R Z5488 u112 112),Z1592,Z1592⟩,⟨Z2616,(R Z6566 u28 28),Z2616,Z2616⟩,Z3635⟩,⟨⟨(R u84 Z904 84),(R Z4874 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1799 100),(R Z5718 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2853 117),(R Z6995 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z3827⟩,⟨⟨Z1118,Z5275,Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5808,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R (R Z7288 u44 44) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4287 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),Z5298,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5838 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u116 116),(R Z7590 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4583,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z5402 u112 112),Z1389,Z1389⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6202,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3433,(R (R Z7843 u44 44) u111 111),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z632 78),(R Z4788 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),Z5540,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z6713,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3696⟩,⟨⟨Z958,(R Z4903 u76 76),Z958,Z958⟩,⟨Z1871,Z5746,Z1871,Z1871⟩,⟨Z2908,(R Z7132 u28 28),Z2908,Z2908⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5321,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5866,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7683 u44 44) u116 116),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),Z5429,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2507,Z6414,Z2507,Z2507⟩,Z3517⟩,⟨⟨(R u7 Z725 7),(R Z4811 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1738 u36 36),Z5558,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u117 Z2761 117),(R (R Z6878 u44 44) u111 111),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3752⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5214,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,(R Z5769 u112 112),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7224 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4015 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4383,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1274 121),Z5364,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),Z6010,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3327,(R Z7742 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z472 78),(R Z4671 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1571,(R Z5474 u112 112),Z1571,Z1571⟩,⟨Z2576,(R Z6518 u44 44),Z2576,Z2576⟩,Z3578⟩,⟨⟨Z873,(R Z4856 u76 76),Z873,Z873⟩,⟨Z1763,Z5579,Z1763,Z1763⟩,⟨(R u126 Z2818 126),(R Z6899 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3789⟩,⟨⟨Z1077,Z5259,Z1077,Z1077⟩,⟨Z1977,Z5793,Z1977,Z1977⟩,⟨Z3018,(R Z7263 u116 116),Z3018,Z3018⟩,Z4191⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4522,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1352,(R Z5383 u112 112),Z1352,Z1352⟩,⟨(R u100 Z2282 100),(R Z6094 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3378,(R (R Z7761 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z535,Z4723,Z535,Z535⟩,⟨(R u96 Z1639 96),(R Z5493 u112 112),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2623,(R Z6622 u116 116),Z2623,Z2623⟩,Z3645⟩,⟨⟨Z909,(R Z4878 u76 76),Z909,Z909⟩,⟨(R u100 Z1845 100),Z5724,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2858,(R (R Z6999 u28 28) u116 116),Z2858,Z2858⟩,Z3831⟩,⟨⟨(R Z1126 u94 94),Z5279,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2024 u111 111),Z5816,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z3056 121),(R Z7322 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z5304,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z5844 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),(R (R Z7594 u28 28) u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,Z5407,Z1393,Z1393⟩,⟨Z2402,Z6246,Z2402,Z2402⟩,⟨Z3443,(R (R Z7852 u111 111) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4792 u76 76) u112 112),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u65 Z1700 65),(R Z5544 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z6761 u111 111),Z2667,Z2667⟩,Z3712⟩,⟨⟨(R u84 Z998 84),Z5198,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1900 117),(R Z5754 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2925 u116 116),(R Z7141 u44 44),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4343 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1221 84),Z5326,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2177,Z5954,Z2177,Z2177⟩,⟨(R u126 Z3292 126),(R (R Z7694 u28 28) u111 111),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4641,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5458,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z6434 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩,⟨⟨(R u1 Z823 1),(R Z4817 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5564,Z1743,Z1743⟩,⟨(R (R u117 Z2769 117) u125 125),Z6887,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3760⟩,⟨⟨Z1044,Z5221,Z1044,Z1044⟩,⟨Z1951,Z5774,Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R Z7235 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4391,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1280 121),Z5368,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6026,Z2224,Z2224⟩,⟨Z3339,(R Z7747 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z484 78),Z4683,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1579,Z5479,Z1579,Z1579⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6534 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3609⟩,⟨⟨(R u84 Z892 84),(R (R Z4861 u76 76) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1788 u36 36),Z5586,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2833,(R Z6913 u44 44),Z2833,Z2833⟩,Z3800⟩,⟨⟨(R u30 Z1087 30),Z5263,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1987 7),(R Z5797 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z7273,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4210⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4547,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),Z5388,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z6126,Z2313,Z2313⟩,⟨Z3385,(R (R Z7765 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4768 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5498,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2632,(R Z6646 u116 116),Z2632,Z2632⟩,Z3661⟩,⟨⟨Z932,(R (R Z4883 u76 76) u112 112),Z932,Z932⟩,⟨(R u100 Z1851 100),Z5730,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u117 Z2864 117),(R Z7043 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3840⟩,⟨⟨(R u7 Z1132 7),Z5284,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,(R Z5821 u112 112),Z2050,Z2050⟩,⟨(R u121 Z3060 121),(R (R Z7359 u28 28) u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),Z5290,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2068 100),Z5827,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7527 u28 28) u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4561 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1373,Z5394,Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z6150,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3413,(R (R Z7792 u44 44) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4777 u76 76) u112 112),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1663 1),Z5532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,(R Z6682 u116 116),Z2655,Z2655⟩,Z3671⟩,⟨⟨Z943,(R Z4891 u76 76),Z943,Z943⟩,⟨(R u100 Z1862 100),(R Z5737 u112 112),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2884,Z7090,Z2884,Z2884⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4310,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5312,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2126 121),(R Z5852 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R (R Z7627 u44 44) u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z340 7),Z4610,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1427 96),Z5416,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2411,Z6374,Z2411,Z2411⟩,Z3491⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4798 u76 76),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6815 u111 111),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3719⟩,⟨⟨(R u84 Z1007 84),Z5203,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1911 117),(R Z5761 u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2930 u116 116),(R Z7205 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4359,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1242 57),(R Z5333 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,Z5982,Z2188,Z2188⟩,⟨Z3317,(R Z7733 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z436,(R Z4651 u112 112),Z436,Z436⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5466 u112 112),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2547 121),(R Z6486 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3564⟩,⟨⟨(R u65 Z845 65),(R Z4823 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1752 100),(R Z5570 u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6892,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3776⟩,⟨⟨Z1054,(R Z5228 u112 112),Z1054,Z1054⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z7250 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4039 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4410,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1322,Z5374,Z1322,Z1322⟩,⟨(R Z2238 u111 111),Z6054,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z499,Z4699,Z499,Z499⟩,⟨(R u96 Z1586 96),Z5485,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2611,(R (R Z6554 u28 28) u44 44),Z2611,Z2611⟩,Z3620⟩,⟨⟨(R u84 Z901 84),(R Z4870 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1794 100),Z5715,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2850,(R Z6982 u28 28),Z2850,Z2850⟩,Z3824⟩,⟨⟨Z1108,(R Z5270 u112 112),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z5804,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7280 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4283,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),(R Z5295 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5835,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u116 116),(R Z7578 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z293 78),Z4570,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1385,(R Z5398 u112 112),Z1385,Z1385⟩,⟨(R Z2346 u125 125),Z6166,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R (R Z7827 u44 44) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R Z621 u14 14),(R Z4783 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1674 1),Z5536,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2659,(R Z6698 u44 44),Z2659,Z2659⟩,Z3689⟩,⟨⟨(R u84 Z948 84),(R Z4897 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5742,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7104 u111 111),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4326,Z35,Z35⟩,⟨(R (R Z1208 u20 20) u32 32),Z5318,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5860,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3255,(R (R Z7648 u28 28) u44 44),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z389 1),(R Z4622 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),(R Z5424 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6398,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3503⟩,⟨⟨(R u7 Z720 7),(R (R Z4806 u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),Z5554,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u117 Z2755 117),(R (R Z6845 u28 28) u111 111),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3737⟩,⟨⟨(R u84 Z1017 84),Z5208,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z5766,Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z7218,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1268 121),Z5338,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨Z3322,(R (R Z7737 u28 28) u44 44),Z3322,Z3322⟩⟩,⟨⟨Z456,(R Z4666 u112 112),Z456,Z456⟩,⟨Z1566,Z5471,Z1566,Z1566⟩,⟨Z2560,Z6506,Z2560,Z2560⟩,Z3572⟩,⟨⟨(R u65 Z856 65),(R Z4851 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z5575,Z1756,Z1756⟩,⟨(R u126 Z2813 126),Z6896,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3783⟩,⟨⟨(R u117 Z1067 117),Z5233,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R Z5789 u112 112),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4415,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1339 u94 94),Z5380,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2270 100),Z6074,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3373,(R Z7758 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z514,Z4707,Z514,Z514⟩,⟨(R Z1605 u79 79),(R Z5489 u112 112),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2617,(R Z6594 u116 116),Z2617,Z2617⟩,Z3641⟩,⟨⟨(R u84 Z905 84),(R Z4875 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1805,Z5720,Z1805,Z1805⟩,⟨(R u117 Z2854 117),(R Z6996 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z3828⟩,⟨⟨Z1121,Z5276,Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5810,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),(R (R Z7290 u111 111) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4290,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1165 71),Z5300,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R Z5840 u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),(R Z7591 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4586,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨(R u126 Z2391 126),Z6206,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3437,(R (R Z7846 u111 111) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z635 78),(R Z4789 u76 76),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1694 65),Z5541,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),(R Z6754 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3707⟩,⟨⟨Z961,Z5193,Z961,Z961⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨Z2912,(R (R Z7133 u28 28) u44 44),Z2912,Z2912⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1215 84),Z5322,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5867,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7685 u111 111) u116 116),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4630,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5430,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3519⟩,⟨⟨Z811,(R Z4812 u76 76),Z811,Z811⟩,⟨(R u100 Z1739 100),(R Z5559 u112 112),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u117 Z2764 117),(R Z6882 u111 111),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3756⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5215 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5771 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7225 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),Z5365,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),(R Z6014 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R Z7743 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z473 78),Z4674,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1572,Z5475,Z1572,Z1572⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6522 u111 111),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3579⟩,⟨⟨Z882,(R Z4857 u76 76),Z882,Z882⟩,⟨Z1765,Z5580,Z1765,Z1765⟩,⟨Z2825,Z6900,Z2825,Z2825⟩,Z3793⟩,⟨⟨(R u30 Z1078 30),Z5260,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1981 7),Z5794,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7264,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4194⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4531,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1355,Z5384,Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u112 112),Z6102,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3380,(R Z7762 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4726,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5494,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2625,Z6634,Z2625,Z2625⟩,Z3647⟩,⟨⟨Z910,(R Z4880 u76 76),Z910,Z910⟩,⟨(R u100 Z1846 100),Z5726,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2859,(R Z7000 u28 28),Z2859,Z2859⟩,Z3833⟩,⟨⟨(R Z1127 u94 94),Z5280,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R Z5817 u112 112),Z2030,Z2030⟩,⟨(R u121 Z3057 121),(R Z7333 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),Z5305,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z5845 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R Z4595 u112 112),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨(R u96 Z1421 96),Z5409,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2404,(R Z6254 u28 28),Z2404,Z2404⟩,Z3446⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4793 u76 76),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u65 Z1701 65),Z5545,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z6762 u116 116),Z2668,Z2668⟩,Z3713⟩,⟨⟨(R u84 Z999 84),Z5199,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1903 117),Z5755,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2926 u116 116),(R Z7155 u111 111),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4346,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1223 96),Z5329,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2183,Z5958,Z2183,Z2183⟩,⟨(R u126 (R u96 Z3294 96) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5459,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6442 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3546⟩,⟨⟨(R u1 Z825 1),(R Z4818 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,Z5565,Z1746,Z1746⟩,⟨(R (R u117 Z2770 117) u125 125),Z6888,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3761⟩,⟨⟨(R Z1046 u53 53),Z5224,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1953,Z5776,Z1953,Z1953⟩,⟨(R u121 Z2955 121),(R Z7238 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4394 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1282,Z5370,Z1282,Z1282⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨Z3341,(R Z7749 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z485 78),Z4686,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 Z1580 96),Z5480,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6538 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3610⟩,⟨⟨(R u84 Z894 84),(R Z4865 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1790 u36 36),Z5709,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2834,Z6920,Z2834,Z2834⟩,Z3818⟩,⟨⟨Z1088,Z5265,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5799 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z7274 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4554,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),Z5389,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R (R (R Z7766 u28 28) u111 111) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z548,(R Z4769 u76 76),Z548,Z548⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5500,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨Z2634,Z6650,Z2634,Z2634⟩,Z3663⟩,⟨⟨Z935,(R (R Z4884 u76 76) u112 112),Z935,Z935⟩,⟨(R u100 Z1853 100),Z5731,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u117 Z2865 117),Z7046,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3854⟩,⟨⟨(R u7 Z1135 7),(R Z5285 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u36 36),(R Z5822 u112 112),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3069,(R (R Z7360 u28 28) u116 116),Z3069,Z3069⟩,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),Z5291,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2080 u72 72) u112 112),Z5829,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7529 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4562 u112 112),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1375,Z5395,Z1375,Z1375⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6154 u44 44),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3415,(R (R Z7794 u111 111) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4778 u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1666 1),Z5533,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6686,Z2656,Z2656⟩,Z3672⟩,⟨⟨(R u84 Z944 84),(R Z4892 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5738,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2885,(R Z7091 u44 44),Z2885,Z2885⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4311,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1205 u20 20),Z5313,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z5854,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7628 u44 44) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4614,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1429 84),Z5417,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2413,Z6382,Z2413,Z2413⟩,Z3498⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4799 u76 76),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1729,Z5551,Z1729,Z1729⟩,⟨(R u117 Z2748 117),(R Z6841 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩,⟨⟨(R u84 Z1008 84),Z5205,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1914 117),Z5762,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2939 57),Z7208,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1244 57),Z5334,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨Z3318,(R Z7734 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z4654 u112 112),Z440,Z440⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5467,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2548 121),(R Z6494 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩,⟨⟨(R u65 Z847 65),(R Z4824 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1753 100),(R Z5571 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6893,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3778⟩,⟨⟨(R u117 Z1056 117),Z5229,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z5782,Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R Z7252 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4411,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1328,(R Z5375 u112 112),Z1328,Z1328⟩,⟨Z2239,Z6058,Z2239,Z2239⟩,⟨Z3357,(R Z7754 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z503,Z4702,Z503,Z503⟩,⟨(R u96 Z1588 96),Z5486,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2612 u116 116),(R (R Z6558 u28 28) u111 111),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3632⟩,⟨⟨(R u84 Z902 84),(R Z4871 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1796 100),Z5716,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2851 u53 53),(R Z6992 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3825⟩,⟨⟨Z1112,Z5271,Z1112,Z1112⟩,⟨(R u71 Z2007 71),Z5805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),(R Z7285 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4285 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1158 71),(R Z5296 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z5836,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3120,(R Z7588 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4571,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1387,(R Z5400 u112 112),Z1387,Z1387⟩,⟨(R u126 Z2380 126),Z6190,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R (R Z7830 u111 111) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z625,(R Z4784 u76 76),Z625,Z625⟩,⟨(R u1 Z1675 1),Z5537,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2660 u116 116),(R (R Z6702 u111 111) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3690⟩,⟨⟨(R u84 Z950 84),(R Z4901 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5744,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7108 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1210 96),Z5319,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5861,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7649 u28 28) u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4623 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5425,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6406,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3505⟩,⟨⟨(R u7 Z722 7),(R Z4807 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u36 36),Z5556,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u117 Z2757 117),(R (R Z6846 u28 28) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3738⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5211,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,Z5767,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7220,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4379,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1270 121),Z5339,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6002,Z2207,Z2207⟩,⟨Z3324,(R (R Z7738 u28 28) u111 111),Z3324,Z3324⟩⟩,⟨⟨(R Z461 u14 14),(R Z4667 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1568,Z5472,Z1568,Z1568⟩,⟨Z2563,Z6510,Z2563,Z2563⟩,Z3574⟩,⟨⟨Z859,(R Z4853 u76 76),Z859,Z859⟩,⟨Z1757,Z5576,Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R Z6897 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3784⟩,⟨⟨(R Z1070 u69 69),Z5234,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1975,Z5790,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7258,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4189⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4418,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1340 u94 94),Z5381,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2271,Z6082,Z2271,Z2271⟩,⟨Z3375,(R (R Z7759 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z515,Z4721,Z515,Z515⟩,⟨(R u96 Z1637 96),(R Z5491 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2619,Z6602,Z2619,Z2619⟩,Z3642⟩,⟨⟨(R u84 Z906 84),(R (R Z4876 u76 76) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1808,Z5722,Z1808,Z1808⟩,⟨(R u117 Z2855 117),(R (R Z6997 u28 28) u44 44),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z3829⟩,⟨⟨(R Z1123 u94 94),Z5277,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z5814,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z7291 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5841 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3201 126),(R Z7592 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4590,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,Z5405,Z1391,Z1391⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6218 u44 44),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3439,(R (R (R Z7849 u44 44) u111 111) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4790 u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),Z5542,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z6757,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3708⟩,⟨⟨Z969,Z5194,Z969,Z969⟩,⟨(R Z1894 u53 53),Z5752,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2913,(R (R Z7134 u28 28) u111 111),Z2913,Z2913⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4339,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1217 96),Z5324,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2166,Z5868,Z2166,Z2166⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7692 u28 28),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1473 u61 61),Z5456,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2516 57),Z6422,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3521⟩,⟨⟨(R u1 Z814 1),(R Z4815 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),Z5560,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6884,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3758⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5219,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5772 u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z7228 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨Z87,Z4387,Z87,Z87⟩,⟨(R u121 Z1277 121),(R Z5366 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2214 u44 44),(R Z6018 u111 111),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R (R Z7745 u28 28) u111 111),Z3335,Z3335⟩⟩,⟨⟨Z476,Z4675,Z476,Z476⟩,⟨(R Z1574 u32 32),Z5476,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6526 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3591⟩,⟨⟨(R Z887 u20 20),(R Z4858 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,Z5584,Z1779,Z1779⟩,⟨Z2830,(R Z6907 u28 28),Z2830,Z2830⟩,Z3795⟩,⟨⟨Z1079,(R Z5261 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5795,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z7269 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4197⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4535,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1358,Z5385,Z1358,Z1358⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3382,(R (R (R Z7763 u28 28) u44 44) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4730,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u96 Z1641 96),Z5496,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2626,(R Z6638 u44 44),Z2626,Z2626⟩,Z3649⟩,⟨⟨Z915,(R Z4881 u76 76),Z915,Z915⟩,⟨(R u100 Z1848 100),Z5727,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2862 117),(R (R Z7031 u44 44) u111 111),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3835⟩,⟨⟨(R Z1128 u94 94),Z5282,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2038,(R Z5818 u112 112),Z2038,Z2038⟩,⟨(R u121 Z3058 121),(R Z7356 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1174 71),Z5306,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z5846 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3207 126),(R Z7596 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4598,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1422 84),Z5410,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2406,(R Z6286 u116 116),Z2406,Z2406⟩,Z3447⟩,⟨⟨(R u78 Z683 78),(R Z4794 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1703 65),Z5546,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z6763,Z2671,Z2671⟩,Z3715⟩,⟨⟨(R u84 Z1001 84),Z5200,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1905 117),Z5758,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2927 u116 116),(R (R Z7167 u44 44) u111 111),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4347,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5330,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2185,Z5962,Z2185,Z2185⟩,⟨(R u126 Z3301 126),(R Z7724 u111 111),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4643,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5462,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6446,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩,⟨⟨(R u1 Z827 1),(R (R Z4819 u76 76) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1749 100),(R Z5566 u112 112),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6889,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3762⟩,⟨⟨(R Z1049 u53 53),Z5225,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,Z5777,Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z7244 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4399,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨Z3351,(R (R Z7750 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z490 u76 76),Z4690,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u96 Z1581 96),(R Z5481 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2607 u116 116),(R Z6542 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3611⟩,⟨⟨Z895,(R Z4867 u76 76),Z895,Z895⟩,⟨Z1791,Z5711,Z1791,Z1791⟩,⟨(R Z2846 u53 53),(R Z6961 u28 28),(R Z2846 u53 53),(R Z2846 u53 53)⟩,Z3821⟩,⟨⟨(R u30 Z1090 30),Z5266,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1992 7),(R Z5800 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),(R Z7275 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4214⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4555,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5390 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6134,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,(R (R Z7767 u28 28) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R (R Z568 u16 16) u44 44),(R Z4770 u76 76),(R (R Z568 u16 16) u44 44),(R (R Z568 u16 16) u44 44)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5502,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2635,Z6654,Z2635,Z2635⟩,Z3665⟩,⟨⟨(R Z938 u20 20),(R (R Z4887 u76 76) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1855 100),(R Z5733 u112 112),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u117 Z2866 117),(R Z7049 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3858⟩,⟨⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u36 36),Z5823,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3071,(R (R Z7393 u44 44) u116 116),Z3071,Z3071⟩,Z4270⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30050 ok30050)
