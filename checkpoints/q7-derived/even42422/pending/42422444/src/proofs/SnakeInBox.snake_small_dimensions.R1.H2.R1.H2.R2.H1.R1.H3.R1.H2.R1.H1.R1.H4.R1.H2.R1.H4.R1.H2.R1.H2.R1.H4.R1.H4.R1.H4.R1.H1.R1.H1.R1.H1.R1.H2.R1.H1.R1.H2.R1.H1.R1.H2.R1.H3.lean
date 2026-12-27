import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 7010456383720266088468) (lf 57349)) (node (lf 55528088969221) (lf 1026943867054456843) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964745) (lf 1144008871808237612) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611172) (lf 139654620758136) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 900799099506311300) (lf 3342703) (lf 6272640667264605274138) (lf 900799099506311300)) (node (lf 97318390292621) (lf 9150422813661565763608) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1117004865827602484) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 1103509463463952426) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 116557292929052) (lf 999900283486847014) (lf 14027202705)) (node (lf 12550824083) (lf 426012) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497172) (lf 139650460008506) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007277) (lf 6051225685288554807304) (lf 2007277) (lf 2007277))) (node (node (lf 981871590588432522) (lf 123151745187847) (lf 999903577189843006) (lf 981871590588432522)) (node (lf 17114325151) (lf 1008900880973791272) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701903) (lf 8265096220299510841420) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 1044909887320686600) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3178833) (lf 828759098391920660) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1144040758518464614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 8412670155297269645356) (lf 128107132035209) (lf 128107132035209)) (node (lf 127008828350631) (lf 1103463281961631756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 1044919782925172762) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 8265096191712208519192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 15033172020) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 1103509464806129726) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 94567328481320) (lf 1044928579018194986) (lf 46731190542357)) (node (lf 16711688377) (lf 1026926274868150300) (lf 16711688377) (lf 16711688377)) (node (lf 53332287234073) (lf 9371900858127027437632) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754602934462) (lf 8560027915313891016712) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 2080595991) (lf 900822189384204346) (lf 1044943972181147718) (lf 2080595991)) (node (lf 4765294659) (lf 1008908577555300392) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 126457528238156) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 8559955859918876213260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1044916484390453268) (lf 1409392645)) (node (lf 57727649128457) (lf 10200776728) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980291) (lf 139649520484396) (lf 13758980291) (lf 13758980291)) (node (lf 66527500509225) (lf 1103492969312894996) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81605370723245044590002182) (lf 83572212072472) (lf 7010555471708161441828) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 136349643374616) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 9150449853951027707962) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134155586912434) (lf 1103509466953613406) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10256524826167014998022) (lf 327691) (lf 909823887658270768) (lf 10256524826167014998022)) (node (lf 855787295844221098) (lf 1144026463994478620) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733439131) (lf 8043699260418551283784) (lf 121510733439131) (lf 121510733439131)) (node (lf 3350935) (lf 828759097586614280) (lf 3350935) (lf 3350935))) (node (node (lf 6509797393) (lf 1008911876090232843) (lf 6509797393) (lf 6509797393)) (node (lf 46734143692805) (lf 1008918473160097832) (lf 46734143692805) (lf 46734143692805)) (node (lf 123709958095056) (lf 9150611997831264501844) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522863) (lf 7305649320498383061004) (lf 3522863) (lf 3522863)))) (node (node (node (lf 581639) (lf 3391845) (lf 96762929217558) (lf 581639)) (node (lf 12550791339) (lf 94568200896536) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1035933474257109044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040681643) (lf 134701180813348) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 10200743947) (lf 7674737337554715590692) (lf 1187857)) (node (lf 106114751783085) (lf 954857684640038940) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 116560715481146) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185273) (lf 6124985639985762959368) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094446217) (lf 1026915282369413164) (lf 936859785516154954) (lf 101715094446217)) (node (lf 11732696719620923834398) (lf 15033171996) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510321749) (lf 9150566955237920948296) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8560145008904202862600) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 1117004867103031372) (lf 11476967587) (lf 11476967587)) (node (lf 13893181639) (lf 15033172008) (lf 13893181639) (lf 13893181639)) (node (lf 1859747) (lf 8486529217773582450784) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 891789696731480076) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 8559982885914686996500) (lf 548869)) (node (lf 125905692565637) (lf 1035953267949748324) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 9150422824656682041388) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 1103463281693196296) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 3424627) (lf 828755800259641370) (lf 106507)) (node (lf 103915460059277) (lf 105563317338136) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 1026937269984591924) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 1103490772168654896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 119855827861532) (lf 7674737338654227218470) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 918836583665713180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14899888326) (lf 109964048269376) (lf 14899888326) (lf 14899888326)) (node (lf 1941693) (lf 7305604282303086018568) (lf 1941693) (lf 1941693))) (node (node (lf 1946378261) (lf 125351036878859) (lf 108857557303364) (lf 1946378261)) (node (lf 175926223028272) (lf 1144008871808172072) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 9150539935839179931724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 6051198665889813790732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3293521) (lf 909828289731313684) (lf 1204363)) (node (lf 15503515811) (lf 17046757502) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325832) (lf 8412697176895033917484) (lf 127556839325832) (lf 127556839325832)) (node (lf 1044962122311188646) (lf 765688910721662988) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 774698310208405636) (lf 3506557) (lf 1044919782925336602) (lf 774698310208405636)) (node (lf 4228259887) (lf 9150539907251877609496) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 1117018059967332404) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007699) (lf 134706147213380) (lf 1007699) (lf 1007699))) (node (node (lf 46732801187861) (lf 105562176487464) (lf 101166881472560) (lf 46732801187861)) (node (lf 1531963) (lf 1144019866924613660) (lf 1531963) (lf 1531963)) (node (lf 12691900403601361141784) (lf 9371927879724791709760) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17249067201) (lf 7010510420318724866056) (lf 17249067201) (lf 17249067201))) (node (node (lf 6375596055) (lf 1026922978950807610) (lf 8560289163674697580624) (lf 6375596055)) (node (lf 13624729795) (lf 954868679756480552) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 9372062994310682837068) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 792710503452557324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 765696601867108374) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 83566373699608) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8043708269824413548682) (lf 954865381221548084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835915977) (lf 1103509461987557396) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433745) (lf 83571943833624) (lf 7674638258362913259556) (lf 1433745)) (node (lf 12819226791) (lf 3489988636) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 8486403096093294919738) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958517) (lf 6051162634893771505672) (lf 958517) (lf 958517))) (node (node (lf 1252017190627065862) (lf 139647305891880) (lf 1071953475720118320) (lf 1252017190627065862)) (node (lf 855786745484361882) (lf 1035944469373550620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 9150503904843137646664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7674638242969750470664) (lf 3178761) (lf 3178761))) (node (node (lf 6510092305) (lf 12885426187) (lf 6510092305) (lf 6510092305)) (node (lf 97926681079912863791333380) (lf 1144026463994478632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589652176) (lf 9371981933915436531796) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260721) (lf 747674509863337996) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3539301) (lf 104459510726678) (lf 1122313)) (node (lf 26941055131685) (lf 981868287690702872) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 954873077803057204) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723052202) (lf 134701180977188) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5435957261) (lf 2684583943) (lf 8560226089090658467876) (lf 5435957261)) (node (lf 97318457409680) (lf 11543085084) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369429) (lf 8412697184591615311930) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180968632) (lf 7305577260705321746440) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12349284488) (lf 11543085067) (lf 1044949475108126800) (lf 12349284488)) (node (lf 106115691405471) (lf 15301640220) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820701) (lf 9150593976835685220424) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 74772696825864) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 1026937269984591883) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 1117018059967332392) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 126458870415456) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 1044912086343942156) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3408201) (lf 738671708655091732) (lf 286739)) (node (lf 125355399856260) (lf 15301959780) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333810761) (lf 109962706092076) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798918) (lf 1103478674856214536) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 3424633) (lf 7453277323980437848090) (lf 1155211)) (node (lf 103915728511117) (lf 7822320290746845429784) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1144030862041055284) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 1103512762401538096) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 123154631229468) (lf 828759099868315690) (lf 14161191059)) (node (lf 12819308711) (lf 1026922976333217820) (lf 12819308711) (lf 12819308711)) (node (lf 14899888326) (lf 8412634137495366893632) (lf 14899888326) (lf 14899888326)) (node (lf 69826438225983) (lf 6272631650169745866760) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6241361941) (lf 1105972) (lf 999913472794427460) (lf 6241361941)) (node (lf 106115557171377) (lf 116553870114856) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 119860458373196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 828743704692031500) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3424597) (lf 855765298966937620) (lf 1597587)) (node (lf 22542605918217) (lf 83566373601304) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 123156845821996) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 1103509461450686476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 3408255) (lf 747687704002871332) (lf 253969)) (node (lf 7449468971) (lf 9371927857734559154200) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632368042000) (lf 1144040757645852724) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 134704133767248) (lf 679987) (lf 679987))) (node (node (lf 117108257235091) (lf 116557292929064) (lf 1044936280431722544) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 13422362652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 9150593972437638709312) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157564758855778496) (lf 747672310840082440) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14966841503) (lf 1116994971229945914) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 918844280247222312) (lf 15235375299) (lf 15235375299)) (node (lf 6510338137) (lf 9150566961834990714964) (lf 6510338137) (lf 6510338137)) (node (lf 3309867) (lf 828747003226963980) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 765702099425329174) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 1008889885857480728) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710789) (lf 1035930175722176564) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542600) (lf 134701985955862) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695883) (lf 918817895927611416) (lf 891813892295540772) (lf 1695883)) (node (lf 35737416622125) (lf 116553870016540) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 8043699252721969889338) (lf 5704933395) (lf 5704933395)) (node (lf 8523817079) (lf 7010393326728413020168) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346069) (lf 900814488306286603) (lf 108863999754308) (lf 48929945346069)) (node (lf 105565801365676) (lf 1008926169741606940) (lf 105565801365676) (lf 105565801365676)) (node (lf 999920078253801626) (lf 8412670170690432434248) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 891813890416492552) (lf 3293449) (lf 3293449))) (node (node (lf 10625756967207314849808) (lf 1008916276754251848) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12027628456416746422278) (lf 1035944469373550632) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504023779) (lf 8412724223781565628506) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 8560081960708442816524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 936857579513495574) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 10200973336) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769868) (lf 1117002666804314164) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315693645) (lf 1103478676869480486) (lf 7315693645) (lf 7315693645))) (node (node (lf 401425) (lf 9060122652) (lf 792724799788285990) (lf 401425)) (node (lf 3959857203) (lf 105557411659804) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 8412724206189379584058) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007725) (lf 738665108095549448) (lf 1007725) (lf 1007725))) (node (node (lf 50031738724379) (lf 102258474123275) (lf 1044957171689521246) (lf 50031738724379)) (node (lf 140200686117039) (lf 16643981340) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853197) (lf 9150611991234194735176) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 7674737322161552801800) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 1117009265149542484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 17046683688) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 9372063005305799114848) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 747678904554274836) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 747678907909849108) (lf 1106053)) (node (lf 25841275035683) (lf 15436144742) (lf 25841275035683) (lf 25841275035683)) (node (lf 99135754527527676485861384) (lf 112161729380396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608643239) (lf 1103496267042521096) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155085) (lf 3539321) (lf 1044936278955327514) (lf 1155085)) (node (lf 8707709976289488486564) (lf 7822338305145354944536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1117012562409111604) (lf 13893198023) (lf 13893198023)) (node (lf 17114718383) (lf 16443179096) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 1105948) (lf 936849888971980842) (lf 1220629)) (node (lf 12349489318) (lf 918839882200645660) (lf 12349489318) (lf 12349489318)) (node (lf 66526426865737) (lf 8265096213702441074752) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358756543) (lf 738665110243147784) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 253979) (lf 139646432870411) (lf 1044957166320730180) (lf 253979)) (node (lf 1153027620231151792) (lf 136347495333928) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321375) (lf 9371954907919625748556) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3178841) (lf 891794095985967124) (lf 872488965)) (node (lf 57727112241161) (lf 954846689523630104) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 9371972904725949218860) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500754985) (lf 1103478675661520916) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647179) (lf 83571943604235) (lf 765702102512386084) (lf 647179)) (node (lf 91277957943850287122169894) (lf 9371954879332323426328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556937) (lf 7527136375461634375738) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 122054045843544) (lf 2007219) (lf 2007219))) (node (node (lf 116558434312338) (lf 125353654517800) (lf 936845484885573680) (lf 116558434312338)) (node (lf 105015911276715) (lf 1008918473160097820) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 136352327729216) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227907) (lf 6494019600652427411464) (lf 3227907) (lf 3227907))) (node (node (lf 6510092319) (lf 918839882200645643) (lf 6510092319) (lf 6510092319)) (node (lf 55531042021443) (lf 1035937872303685672) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517712) (lf 9150593983432754987092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 7453178237092054122508) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3440993) (lf 792724797103849494) (lf 1105927)) (node (lf 102815948431523) (lf 7084324427007554584600) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 954868679756480564) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960171) (lf 1103473179177041956) (lf 16040960171) (lf 16040960171))) (node (node (lf 1433759) (lf 981868287690473483) (lf 855774095059959844) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 327708) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 9371864826031473524794) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 8559919828922833928200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677893641) (lf 954857684640038923) (lf 127555697705028) (lf 1677893641)) (node (lf 69823350956091) (lf 1117012562409111580) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321755) (lf 9371900862525073948744) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 1071957875511640072) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 954875276826345483) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1026940568519524392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 125358956118106) (lf 1892579) (lf 1892579)) (node (lf 3359035) (lf 101164465717260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370117) (lf 3162479) (lf 1044957166320730134) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 7822257240352062128152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472298815628) (lf 1008918473160097844) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941733) (lf 1103496269055787046) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 105557411463179) (lf 891813892429758502) (lf 11879456909)) (node (lf 1532083) (lf 119852807651356) (lf 1532083) (lf 1532083)) (node (lf 102762974708232082422267924) (lf 125356808634426) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2105589) (lf 74771354271752) (lf 2105589) (lf 2105589))) (node (node (lf 85232590831888008332066826) (lf 116557292929076) (lf 891817185730150462) (lf 85232590831888008332066826)) (node (lf 17114325179) (lf 900814488306286632) (lf 17114325179) (lf 17114325179)) (node (lf 1008927827197329612) (lf 136352864600136) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293463) (lf 909801897425715208) (lf 3293463) (lf 3293463))) (node (node (lf 55528894275619) (lf 14630469643) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 954857684640104492) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008067021611234) (lf 139653278580836) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 693635711039127572) (lf 90117)) (node (lf 55528894341157) (lf 1026943869671735392) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 7527109346167288709164) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 134705744666728) (lf 1892455) (lf 1892455))) (node (node (lf 900803497552822404) (lf 3482023) (lf 828753601236353050) (lf 900803497552822404)) (node (lf 130304007577771) (lf 9371783742546483036184) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 1144026463994478644) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 134702523875376) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845489248239752) (lf 116553869918219) (lf 1044936279760633894) (lf 936845489248239752)) (node (lf 29140480991253) (lf 136347495333916) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 9372062984415078187066) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007261) (lf 6125012661583527231496) (lf 2007261) (lf 2007261))) (node (node (lf 981886983952621706) (lf 123154362794036) (lf 1044939574134636606) (lf 981886983952621706)) (node (lf 9371810785588751483038) (lf 1026915279751708712) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701855) (lf 8412670172889455689804) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 1071931485487562760) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3211601) (lf 792714904183635988) (lf 1204359)) (node (lf 10847144907794660253702) (lf 16644104312) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127557309112518) (lf 116559775957036) (lf 127557309112518) (lf 127557309112518)) (node (lf 131407143297191) (lf 1103472078054785036) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 7674737332057157451802) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 8412670144302153367576) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1117015860944044084) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 134703462531140) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 3489988619) (lf 7674737340853250474026) (lf 46732801155093)) (node (lf 16711622809) (lf 1035933474257109020) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 8265123235300205346880) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203706269886) (lf 6272640657369000624136) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112411) (lf 954865381221548043) (lf 8781587038866296668234) (lf 4228112411)) (node (lf 5033730115) (lf 12482723880) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 9371981929517390020684) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 8781316788803793485836) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 1071938082557329428) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 1116976278524887064) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698520779) (lf 9372062976718496792620) (lf 14698520779) (lf 14698520779)) (node (lf 13282128667113555558440) (lf 1103496267847827476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187979) (lf 83571943735320) (lf 792723698934480932) (lf 1187979)) (node (lf 11745452199) (lf 139648178307096) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 9371810782835944980538) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991349) (lf 1103512766159634536) (lf 991349) (lf 991349))) (node (node (lf 10256524826167014998022) (lf 1138728) (lf 936845485422542896) (lf 10256524826167014998022)) (node (lf 855787295844221082) (lf 981901273039798300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 8265060189303468556360) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 7010555456314998652936) (lf 3449251) (lf 3449251))) (node (node (lf 6510092317) (lf 1026926277485690944) (lf 6510092317) (lf 6510092317)) (node (lf 55531042086981) (lf 1026932871938015272) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668572) (lf 9371972926716181774420) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178801) (lf 738667310608580620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3424613) (lf 114361557975062) (lf 1122439)) (node (lf 12550758563) (lf 837753097467363352) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301387) (lf 12885426228) (lf 121510062301387) (lf 121510062301387)) (node (lf 15235375275) (lf 1103490771363348516) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 10201686040) (lf 891802892078989348) (lf 1140957193)) (node (lf 106114751766673) (lf 981879282806915100) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 9150539925943575281722) (lf 14698569875) (lf 14698569875)) (node (lf 140754200461544) (lf 6493920521460625080328) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10268868744) (lf 1035922481355735084) (lf 111063023157322) (lf 10268868744)) (node (lf 11732696719070832476190) (lf 1117015860944044060) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510321741) (lf 8412724213885960978504) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 891787497708224520) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 981901273039798283) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1117015860944044072) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 125359358771296) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 1044912086343778316) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 6125057704176870785044) (lf 155659)) (node (lf 94569074278532) (lf 15301640199) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745221) (lf 8412580083304722071596) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808365607) (lf 134699301388296) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 221195) (lf 3252619) (lf 7453250302382673575962) (lf 221195)) (node (lf 103915728511141) (lf 9150449835259330035736) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1035944469373550644) (lf 6375989319) (lf 6375989319)) (node (lf 1648378493358686254) (lf 1103496269726875696) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1812127763) (lf 119852807454731) (lf 891803991590617126) (lf 1812127763)) (node (lf 1387172460461588500) (lf 954865381221548060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1818834) (lf 9150485886046581620800) (lf 1818834) (lf 1818834)) (node (lf 1810621) (lf 7453178234893030866952) (lf 1810621) (lf 1810621))) (node (node (lf 1946378253) (lf 125353654517812) (lf 1044943972181000260) (lf 1946378253)) (node (lf 106115691421881) (lf 102258474123304) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913288357932668928030) (lf 9371900864724097204300) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 6124985642184786214924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3342673) (lf 936849887495585812) (lf 1335435)) (node (lf 15503581351) (lf 17046683659) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747592) (lf 119858310889516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071984270166769830) (lf 1103478675124649996) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 918813498284261508) (lf 3539325) (lf 1071941381092212762) (lf 918813498284261508)) (node (lf 7449485359) (lf 9371900836136794882072) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 1144039658134208564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007667) (lf 1103496271203270726) (lf 1007667) (lf 1007667))) (node (node (lf 46732801122309) (lf 105562444922920) (lf 891813893100847152) (lf 46732801122309)) (node (lf 34638576050203) (lf 954873077803057180) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987383320) (lf 8412724209487914467392) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249018081) (lf 747672309497905160) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375858207) (lf 1035930178205564986) (lf 1044957166320730200) (lf 6375858207)) (node (lf 14161600707) (lf 1008911876090232872) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 8265123246295321624660) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 76971719704588) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3162463) (lf 855768595756695574) (lf 4630814725)) (node (lf 1400875) (lf 864774695634141208) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 981886979388424244) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1044916485665652756) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 83572212269080) (lf 792723700276658212) (lf 1695889)) (node (lf 16040452263) (lf 102258474024988) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 109963645616186) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040053) (lf 6124949611188743929864) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 94567060111404) (lf 8560289146082511536176) (lf 1253401)) (node (lf 12953559227) (lf 14227767324) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 9371864833728054919240) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 792708307113869320) (lf 3211529) (lf 3211529))) (node (node (lf 10625612833327407104016) (lf 1144019866924613643) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 97926681115941660810297348) (lf 981901273039798312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 136353669906516) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 765688908372852748) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 1044939574134423574) (lf 40134926082057)) (node (lf 26941055131661) (lf 1008889885857579032) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 1008916274136809524) (lf 121510062301325) (lf 121510062301325)) (node (lf 129757540335786) (lf 1103503965503078436) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 139273) (lf 94560953008139) (lf 1044925280483475492) (lf 139273)) (node (lf 105564995960976) (lf 1116987273641295900) (lf 105564995960976) (lf 105564995960976)) (node (lf 51132995624981) (lf 119859250413626) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040507) (lf 666607517547266056) (lf 1040507) (lf 1040507))) (node (node (lf 101165338624136) (lf 1116987274648551468) (lf 1071971072872398928) (lf 101165338624136)) (node (lf 140200686117051) (lf 1144039658134208540) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241755165) (lf 9371954905720602493000) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 1044909887320522760) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 14228185172) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 1144039658134208552) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280612) (lf 9371981940512506298464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 8560289126291302236172) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 8560027921910960783380) (lf 548883)) (node (lf 1026915284114751620) (lf 1117018061242564708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 7822338316140471222316) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118798886) (lf 1103486371437723656) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 3449251) (lf 792718202718519322) (lf 1269899)) (node (lf 130304007577741) (lf 8265042148516679974936) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1008926169741606964) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 16443179076) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 125351036682247) (lf 7305703380186586021930) (lf 12013756563)) (node (lf 12819259559) (lf 12482723868) (lf 12819259559) (lf 12819259559)) (node (lf 53332287332425) (lf 112163071557696) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529118) (lf 6493992579054663139336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6241361933) (lf 425995) (lf 1044949469739221060) (lf 6241361933)) (node (lf 141300197695665) (lf 119852807651368) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202833862875) (lf 8412724216084984234060) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 7010429357724455305228) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3473749) (lf 8560145015501272629268) (lf 1597603)) (node (lf 57727112241189) (lf 837753097467166744) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 9371954890327439704108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 1103472078591655956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385041) (lf 3441023) (lf 8560036937906308562980) (lf 385041)) (node (lf 4228243495) (lf 8412724187497681911832) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 16643981364) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 1103503968455868496) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108257235077) (lf 116553870016523) (lf 1071957878195994672) (lf 117108257235077)) (node (lf 11585104751532957843482) (lf 1117002666804314140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 9371954901322555981888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 8191102041038283653128) (lf 3162371) (lf 3162371))) (node (node (lf 122058542669978) (lf 1116994971498381370) (lf 122058542669978) (lf 122058542669978)) (node (lf 1017928978064261315) (lf 954873077803057192) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 6510338129) (lf 8412724220483030745172) (lf 6510338129) (lf 6510338129)) (node (lf 3326251) (lf 7010456379322219577356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 792723697592205334) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 1026904284635398168) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 42336231399437) (lf 12482723892) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 16442392598) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302663) (lf 954846692946640920) (lf 936849888569327652) (lf 1302663)) (node (lf 35737416622121) (lf 119852807553052) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 8265060181606887161914) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 630578719186059272) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910025) (lf 900814492802809900) (lf 111063023042628) (lf 1677910025)) (node (lf 1564735) (lf 1026940568519524380) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 8486457146985404858440) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 936849886690279432) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207180632080) (lf 13422878792) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 98531217785703672605851654) (lf 14227767336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 8486511200076538052698) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 101164465553420) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 108857557303318) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 1116976278525083672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697804) (lf 1144024264971190324) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315693613) (lf 134702523793446) (lf 7315693613) (lf 7315693613))) (node (node (lf 663569) (lf 3489890315) (lf 8560081975002093977638) (lf 663569)) (node (lf 3557187619) (lf 109955995041820) (lf 3557187619) (lf 3557187619)) (node (lf 51132995510293) (lf 123157785346106) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007709) (lf 747672307484508168) (lf 1007709) (lf 1007709))) (node (node (lf 50031738740763) (lf 105557411659787) (lf 104459510775870) (lf 50031738740763)) (node (lf 140200686117023) (lf 17046683676) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 126457259802696) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 891787498916200456) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1144030862041055243) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1144050653250650152) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474425509) (lf 126459138850916) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 101165002047508) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 8560036929110215540756) (lf 1138821)) (node (lf 56627600613411) (lf 15435874315) (lf 56627600613411) (lf 56627600613411)) (node (lf 128107132035271) (lf 9150503889449974857772) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 134699301928968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 3187075) (lf 855768597501820954) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 8265060162915189489688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1144034160575987764) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 134705745166440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 229387) (lf 101166478983210) (lf 46731190509587)) (node (lf 12752191654) (lf 954868679756480540) (lf 12752191654) (lf 12752191654)) (node (lf 48933972287513) (lf 8412670166292385923136) (lf 48933972287513) (lf 48933972287513)) (node (lf 140203773386943) (lf 7305649318299359805448) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 253975) (lf 139647305891892) (lf 1071984262045827140) (lf 253975)) (node (lf 1153027620231119024) (lf 139646432870440) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140202833862863) (lf 125358016593996) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 7674512144379207122956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3227993) (lf 7674755343157132083220) (lf 1409359877)) (node (lf 26940786647049) (lf 981868287690506264) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 126455380754476) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 792714906532446228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 9328361479) (lf 8191120070829955956772) (lf 385055)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 7822284280641524072506) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 134705744511064) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 126453166161960) (lf 96762929381424) (lf 954846693886673028)) (node (lf 105015911276699) (lf 1026932871938015260) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 139650862661696) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3252619) (lf 7010528434717234380808) (lf 3252619) (lf 3252619))) (node (node (lf 4362313753) (lf 954868679756480523) (lf 4362313753) (lf 4362313753)) (node (lf 46734412161093) (lf 13422362664) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212113) (lf 9371954912317672259668) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 693631314334793740) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3490145) (lf 101166210138134) (lf 73735)) (node (lf 11611234467) (lf 7527046284777389129752) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 981890277923356724) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906463915) (lf 1103478676735262756) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695903) (lf 1008889888475185176) (lf 891802890871013412) (lf 1695903)) (node (lf 11215841098488869093392) (lf 139646432772124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 8043735281518988918842) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 666607513118081032) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5972893717) (lf 981879282806915083) (lf 936857586492899398) (lf 5972893717)) (node (lf 69823350956079) (lf 1144034160575987740) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869909) (lf 8265123239698251857992) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 7305766411889671651336) (lf 3326221) (lf 3326221))) (node (node (lf 6644080675) (lf 981896874993221643) (lf 6644080675) (lf 6644080675)) (node (lf 113812943986883) (lf 14630469672) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504007363) (lf 126458467762266) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 1044936278015803404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 6272631660065350516762) (lf 110511187435657)) (node (lf 11068532859376786243596) (lf 8043618169236979400728) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 1026932871938015284) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 134701315194918) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 105562444922908) (lf 909828290939273254) (lf 14026940557)) (node (lf 1466531) (lf 123151745187868) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 9150611983537613340730) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105581) (lf 891787497707847688) (lf 2105581) (lf 2105581))) (node (node (lf 120409073901723) (lf 116553870114827) (lf 909831584239665214) (lf 120409073901723)) (node (lf 140200551866543) (lf 918828887084204072) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 139651399532616) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 936823495189987336) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 14630871130) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 1008900880973856812) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229092) (lf 136354877866086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 6125012668180596998164) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7305604288900155785236) (lf 155653)) (node (lf 88255274378863047984037892) (lf 15033491552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 8043618180232095678508) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 1103458883646619656) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900803498022609030) (lf 3359091) (lf 747682206444732442) (lf 900803498022609030)) (node (lf 103915460059301) (lf 7822284261949826400280) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 981901273039798324) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1103486374122078256) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 116557561364508) (lf 1071957877524906022) (lf 1204243)) (node (lf 1387172460461703204) (lf 139646432870428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134155184283796) (lf 7822320312737077985344) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007229) (lf 6272586614173472079880) (lf 2007229) (lf 2007229))) (node (node (lf 981886983751221386) (lf 123151745187851) (lf 8560289153779092930622) (lf 981886983751221386)) (node (lf 1581121) (lf 11543085096) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 8486457149184428113996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 666609712141336588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3244369) (lf 8560081965106489327636) (lf 1335431)) (node (lf 10847144907794593103878) (lf 16643981323) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362699792520) (lf 9150539918246993887276) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071984270166999238) (lf 1103473177566429196) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112711552868493) (lf 3441021) (lf 891797394520850458) (lf 112711552868493)) (node (lf 3288719403) (lf 8486457120597125791768) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1144037459110920244) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 16442392644) (lf 974899) (lf 974899))) (node (node (lf 29139004465157) (lf 9328558120) (lf 1044928579018358826) (lf 29139004465157)) (node (lf 136902151184537) (lf 12885426204) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426767385) (lf 119859653066816) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067257) (lf 6494001586253917896712) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596059) (lf 981886979388424203) (lf 1044946171204403274) (lf 6375596059)) (node (lf 5570601027) (lf 1116994970222805032) (lf 5570601027) (lf 5570601027)) (node (lf 17114587343) (lf 136353133035596) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 738667307118805004) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 8560289130689348747284) (lf 4630618117)) (node (lf 10920940888539839889416) (lf 1143997876691763224) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698537163) (lf 864793387331960884) (lf 14698537163) (lf 14698537163)) (node (lf 136904835916005) (lf 134700107235348) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187975) (lf 774702707851493400) (lf 7305703376888051138596) (lf 1187975)) (node (lf 12819226795) (lf 9372062965723380514840) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 7822320309438543102010) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958565) (lf 5460866824533992112136) (lf 958565) (lf 958565))) (node (node (lf 1252013892092182534) (lf 136348770959400) (lf 999895880608448560) (lf 1252013892092182534)) (node (lf 855787295844155546) (lf 1008922871206674460) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 8412634141893413404744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 792708305771692040) (lf 3514795) (lf 3514795))) (node (node (lf 4362280977) (lf 1035933476740448320) (lf 4362280977) (lf 4362280977)) (node (lf 55531042021381) (lf 13690830888) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564942032) (lf 126458065109076) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 8560027917512914272268) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3457381) (lf 12348751894) (lf 1368199)) (node (lf 6862972516324592599178) (lf 864774695634239512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 1116998268757737524) (lf 130306155323595) (lf 130306155323595)) (node (lf 130857723248842) (lf 909817292937314340) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 139277) (lf 1116976279532273688) (lf 8560199067492894195748) (lf 139277)) (node (lf 864788446912544912) (lf 1008900880973791260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 9371900854828492554298) (lf 1744981) (lf 1744981)) (node (lf 140754200461496) (lf 828743704423596040) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12349284500) (lf 1035922481624170540) (lf 1044946176573243466) (lf 12349284500)) (node (lf 12953575611) (lf 1144037459110920220) (lf 12953575611) (lf 12953575611)) (node (lf 6510321693) (lf 8486511190180933402696) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 909801896486141960) (lf 3293455) (lf 3293455))) (node (node (lf 15235063971) (lf 1008922873824018516) (lf 15235063971) (lf 15235063971)) (node (lf 15503794375) (lf 1035953265466703912) (lf 15503794375) (lf 15503794375)) (node (lf 57731139018789) (lf 9150612004428334268512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 7674737324360576057356) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 6493992585651732906004) (lf 286731)) (node (lf 125355869642914) (lf 15301927012) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 105564659515436) (lf 48933166948361) (lf 48933166948361)) (node (lf 65428391780423) (lf 1103472077786349576) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 3375481) (lf 765696604954247194) (lf 352267)) (node (lf 97318390243469) (lf 9371810764144247308312) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 14227767348) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 134701986283568) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403094675) (lf 119856096296988) (lf 936839987864404006) (lf 10403094675)) (node (lf 12819308723) (lf 981886979388424220) (lf 12819308723) (lf 12819308723)) (node (lf 1720518) (lf 7822338327135587500096) (lf 1720518) (lf 1720518)) (node (lf 1153055660864929980) (lf 693629115311538184) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 15944730714125) (lf 126453166161972) (lf 1044946171204288580) (lf 15944730714125)) (node (lf 106115691389105) (lf 105557411659816) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382577569822) (lf 8265123241897275113548) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178785) (lf 6272559594774731063308) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3375445) (lf 101165002588180) (lf 1597579)) (node (lf 1035923583015338118) (lf 83565568294936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557309112456) (lf 8412724198492798189612) (lf 127557309112456) (lf 127557309112456)) (node (lf 1071983720075411622) (lf 909804098797781004) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 6494001601647080685604) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 119856968712216) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 15435874356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 134703462678598) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 109960491499560) (lf 936849889374634032) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 1008916274136809500) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 8486511185782886891584) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 7305658325498614562824) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 12482723851) (lf 1071984262045827160) (lf 12819095707)) (node (lf 15235342531) (lf 1026926274868150312) (lf 15235342531) (lf 15235342531)) (node (lf 6510338141) (lf 8412697198885266473044) (lf 6510338141) (lf 6510338141)) (node (lf 3244331) (lf 6051225687487578062860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 909811792090447894) (lf 9463472261)) (node (lf 32438747488291) (lf 900803493189976088) (lf 32438747488291) (lf 32438747488291)) (node (lf 44535388921925) (lf 1008908577555300404) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 1103512760522489876) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302667) (lf 837753102903230488) (lf 8560081973902582349860) (lf 1302667)) (node (lf 16040583343) (lf 105557411561500) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 9150485882748046737466) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 6272523563778688778248) (lf 2007269) (lf 2007269))) (node (node (lf 1677910037) (lf 94561490010123) (lf 936853188446388286) (lf 1677910037)) (node (lf 12685107373) (lf 1117009263874179100) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 8043735289215570313288) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 8560081958509419560968) (lf 3227913) (lf 3227913))) (node (node (lf 10625756948515482959888) (lf 918844280247222279) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 97926681115943860034904068) (lf 1008922871206674472) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 139652204838996) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 8560054939110678544396) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 5906137110) (lf 79790579942186610048679940)) (node (lf 59926672416811) (lf 1026904284635496472) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 1026930672914726964) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857051963562) (lf 1103509463061299236) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288473609) (lf 94567328481308) (lf 828755801064947750) (lf 3288473609)) (node (lf 105564995944592) (lf 1144008871808172060) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133264076869) (lf 9150566947541339553850) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 8559955857719852957704) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 1116987274916986924) (lf 127555697705048) (lf 1269787)) (node (lf 12953575583) (lf 15435874332) (lf 12953575583) (lf 12953575583)) (node (lf 15101305051) (lf 8486529204579442917448) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 1071931485487398920) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 14227767307) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 15435874344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 136354475212896) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 693635708220522516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 6494001592850987663380) (lf 548899)) (node (lf 125355869642884) (lf 1144039658134208523) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874249) (lf 8043699245025388494892) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214755541699262988326) (lf 134699301765128) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1400971) (lf 3473785) (lf 936849887898239002) (lf 1400971)) (node (lf 103915460010125) (lf 109961363914776) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 1026940568519524404) (lf 14966989007) (lf 14966989007)) (node (lf 16040911023) (lf 134703463465030) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 125351036682251) (lf 792726998811541546) (lf 14161240211)) (node (lf 104465954128038) (lf 1116994970222805020) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769429) (lf 9150503900445091135552) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 828752500516749320) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164980977407000588) (lf 1138740) (lf 122052099637316) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 123151745187880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321423) (lf 123158993305676) (lf 15101321423) (lf 15101321423)) (node (lf 3326241) (lf 666609715228344332) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 891794094777991188) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 864774695634042904) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175202411205714526218) (lf 125355869110316) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273498665) (lf 1103473178103300116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647185) (lf 3506559) (lf 6494019616045590200356) (lf 647185)) (node (lf 7449468967) (lf 123155503644696) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 17046683700) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 1103509466014089296) (lf 2007267) (lf 2007267))) (node (node (lf 83572884127876) (lf 119852807553035) (lf 7305766433879904206896) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 954875276826345500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 125357211287616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 8560036922513145774088) (lf 3187075) (lf 3187075))) (node (node (lf 4362330141) (lf 1144016569262653498) (lf 4362330141) (lf 4362330141)) (node (lf 46734143692867) (lf 1008916274136809512) (lf 46734143692867) (lf 46734143692867)) (node (lf 6510321753) (lf 8486511196778003169364) (lf 6510321753) (lf 6510321753)) (node (lf 3375405) (lf 693631312992616460) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 90165859352598) (lf 11074117765)) (node (lf 102816082665643) (lf 10200875032) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 1144016568389681204) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355080093896) (lf 134705744510998) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433735) (lf 954846693215076376) (lf 101166076330020) (lf 1433735)) (node (lf 35737416605737) (lf 123151745089564) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 112162668904506) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 7305541231908302716936) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 918828887084204043) (lf 114361557975108) (lf 5972893719)) (node (lf 35738356244527) (lf 1035947767908483100) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 116561655005256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 101164197281800) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 13422911560) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1144030862041055272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789635) (lf 123159932829786) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 909828289194442764) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 114355115524118) (lf 79791760605869320014209030)) (node (lf 11068262641749675245580) (lf 1143997876691959832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 954875276826345524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 134701315031078) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 9328558108) (lf 855785095410728998) (lf 5436219409)) (node (lf 3557187603) (lf 112155286732828) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 9150593969139103825978) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 893021) (lf 792708304429301768) (lf 893021) (lf 893021))) (node (node (lf 50031738707987) (lf 105562444922932) (lf 1044939574134472766) (lf 50031738707987)) (node (lf 12819325103) (lf 1144050653250650140) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 9150620998433449492552) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 8191246156226359771144) (lf 3227927) (lf 3227927))) (node (node (lf 29139809902627) (lf 1008926169741606923) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729259987013) (lf 864785690750517292) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497681061) (lf 9371981942711529554020) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506497) (lf 81369766215700) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 828755799856988180) (lf 1204357)) (node (lf 56628003282983) (lf 15436177510) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455614601) (lf 9371864818334892130348) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777063) (lf 1103509461182251016) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 8560145018799807512602) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 112160387203096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1026943867054456884) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712428351662) (lf 1103490773108179006) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46732801122323) (lf 136348770959388) (lf 1044936280029069354) (lf 46732801122323)) (node (lf 12752142502) (lf 981890277923356700) (lf 12752142502) (lf 12752142502)) (node (lf 66526426865689) (lf 116561118134336) (lf 66526426865689) (lf 66526426865689)) (node (lf 140754603065566) (lf 7674584199774221926408) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 516127) (lf 864793387331960843) (lf 936857580050448454) (lf 516127)) (node (lf 1153027620096901296) (lf 864793387331960872) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140202833862815) (lf 9150611993433217990732) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 666609716570521612) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 909808494495481876) (lf 2483101701)) (node (lf 57727649128485) (lf 1026904284635299864) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 9371981911925203976236) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 1103486372243030036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647199) (lf 9060024331) (lf 8560054952304818077732) (lf 647199)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 8265006138411358617658) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 127551604064344) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 327687) (lf 7674737344151785357360) (lf 116558232961156)) (node (lf 105015911211163) (lf 13690830876) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 9372062987713613070400) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 7305676339897124077576) (lf 3260675) (lf 3260675))) (node (node (lf 6509797401) (lf 954868683447631936) (lf 6509797401) (lf 6509797401)) (node (lf 55530505183301) (lf 1117002666804314152) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 8486529211176512684116) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 6493992581253686394892) (lf 3506477) (lf 3506477)))) (node (node (node (lf 188423) (lf 3514795) (lf 91265370996758) (lf 188423)) (node (lf 12550774955) (lf 7822194189957278826520) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 1008911876090232884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040878283) (lf 792723702625468452) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 1035911486239457304) (lf 90165859614756) (lf 1695919)) (node (lf 11215908654132681342992) (lf 94561490010140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 8265096210403906191418) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 5682263782215928414216) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945329673) (lf 1008900880973791243) (lf 108863999901766) (lf 48929945329673)) (node (lf 69823350956063) (lf 1026943867054456860) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241869901) (lf 8412697192288196706376) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 7674701293364533772296) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 13690830855) (lf 2886000675) (lf 2886000675)) (node (lf 13490512067) (lf 1026943867054456872) (lf 13490512067) (lf 13490512067)) (node (lf 15504007331) (lf 136354072559706) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 855760900920426508) (lf 3440955) (lf 3440955)))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 6493992588950267789338) (lf 684626317392527492)) (node (lf 97318390292645) (lf 8264979098121896673304) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1035940071326974004) (lf 5436465227) (lf 5436465227)) (node (lf 1941677) (lf 1103509463195516966) (lf 1941677) (lf 1941677))) (node (node (lf 11879456905) (lf 112155286536203) (lf 936849888703545382) (lf 11879456905)) (node (lf 1466515) (lf 125351036878876) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 126456320278586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105565) (lf 74772696449032) (lf 2105565) (lf 2105565))) (node (node (lf 120409073868947) (lf 116557561364532) (lf 936853182003937342) (lf 120409073868947)) (node (lf 140200551866527) (lf 954857684640038952) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034767) (lf 9372062992111659581512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 8560226073697495678984) (lf 3162395) (lf 3162395))) (node (node (lf 55528357437477) (lf 1117012563415990362) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 11543150636) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099005867797004452) (lf 139653412798566) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195205) (lf 6272586620770541846548) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 693635712381304852) (lf 286725)) (node (lf 125905692565667) (lf 15033171979) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 102266124582956) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 630578722877046792) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 3391859) (lf 6494019610548032061466) (lf 1138699)) (node (lf 95119232770189) (lf 8412580072309605793816) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1008922871206674484) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 134701986119728) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 119852807454727) (lf 891803990382641190) (lf 1543675923)) (node (lf 1387172460461703188) (lf 864793387331960860) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967005383) (lf 8265042170506912530496) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 693629113969360904) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539877081226) (lf 123154631229492) (lf 936857579513495620) (lf 8043618172539877081226)) (node (lf 4362592305) (lf 1116987273641295912) (lf 4362592305) (lf 4362592305)) (node (lf 69825364451359) (lf 116561923440716) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391773) (lf 5682263784414951669772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3260753) (lf 101165002424340) (lf 1597575)) (node (lf 11745419427) (lf 16644137080) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747592) (lf 9371900847131911159852) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071984270166999206) (lf 747674512212148236) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552835717) (lf 3473789) (lf 909811793030365210) (lf 112711552835717)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 15301640244) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007715) (lf 134705744511044) (lf 1007715) (lf 1007715))) (node (node (lf 46731190509573) (lf 102263909990440) (lf 855785096081817648) (lf 46731190509573)) (node (lf 136352328261784) (lf 1116998268757737500) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792317210304249880) (lf 9150566950839874437184) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067233) (lf 828753600028393480) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228112407) (lf 1008908580441292858) (lf 1044949469739286608) (lf 4228112407)) (node (lf 5033746499) (lf 918839882200645672) (lf 5033746499) (lf 5033746499)) (node (lf 17114587295) (lf 139651667968076) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 765688905285681164) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 8781695095570539806740) (lf 2483200005)) (node (lf 10920940892388331929608) (lf 774702701744554008) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14698504387) (lf 918836583665713204) (lf 14698504387) (lf 14698504387)) (node (lf 128108608659657) (lf 1103503964429336596) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302673) (lf 774702708119928856) (lf 7453277329477995986980) (lf 1302673)) (node (lf 16040452267) (lf 94560953106460) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 8265042167208377647162) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 5682227753418909384712) (lf 958549) (lf 958549))) (node (node (lf 1252017190694215686) (lf 139646432772107) (lf 1044931877553242160) (lf 1252017190694215686)) (node (lf 846779546229620890) (lf 1026937269984591900) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 112163608428616) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 7305703361494888349704) (lf 3383707) (lf 3383707))) (node (node (lf 6510092313) (lf 12886007872) (lf 6510092313) (lf 6510092313)) (node (lf 97926090784102505085681668) (lf 1117004865827602472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668560) (lf 9150621005030519259220) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244337) (lf 828753600296828940) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3506533) (lf 127555697704982) (lf 1630343)) (node (lf 1417261) (lf 954846689523826712) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1144019866924613684) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857723248810) (lf 1103496268921569316) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288473613) (lf 1143997877296545816) (lf 936838888352776228) (lf 3288473613)) (node (lf 105564995961004) (lf 1026915279751708700) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972369477) (lf 8265123232001670463546) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905574121656) (lf 666607516205088776) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 101165338624136) (lf 11543830572) (lf 114361558040656) (lf 101165338624136)) (node (lf 106115691405487) (lf 1035953265466703900) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 123158724870216) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 936823494653018120) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 1008922871206674443) (lf 11476983971) (lf 11476983971)) (node (lf 13893165251) (lf 15301640232) (lf 13893165251) (lf 13893165251)) (node (lf 59930162274341) (lf 9371972933313251541088) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 891789697939456012) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 828752501322055700) (lf 548875)) (node (lf 1026915284114751620) (lf 15301640203) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 9150449846254446313516) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808136231) (lf 1103473177297993736) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 3408249) (lf 828759098794573850) (lf 614411)) (node (lf 130304007577765) (lf 7527172385566955733016) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1117009263874179124) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 1103509463866605616) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 123151744991239) (lf 1044926379995103270) (lf 12013707411)) (node (lf 12416606375) (lf 1008908577555300380) (lf 12416606375) (lf 12416606375)) (node (lf 1818822) (lf 8265060184905422045248) (lf 1818822) (lf 1818822)) (node (lf 2089087) (lf 6125057697579801018376) (lf 2089087) (lf 2089087))) (node (node (lf 1946329101) (lf 425991) (lf 114355115524164) (lf 1946329101)) (node (lf 141300197744825) (lf 112155286732840) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321435) (lf 8412697194487219961932) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 6493920523659648335884) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1044936278552674324) (lf 1335443)) (node (lf 26940786663461) (lf 774702701744455704) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 8486511174787770613804) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 134699570364428) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3383707) (lf 828753601907441700) (lf 918828891447050372)) (node (lf 4228243499) (lf 9150566928849641881624) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 1117019159478976564) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 1103509465343000646) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 116553870016519) (lf 101166881636400) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 1026930672914726940) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905947) (lf 123158187999296) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 7453232278088559411208) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 12483387450) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 12885426216) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 119860995244116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 6272586616372495335436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3244383) (lf 84668301131798) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 954846689523728408) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1026922976333217844) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 134701180551190) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 900803497418096664) (lf 101166076166180) (lf 1433739)) (node (lf 1450033) (lf 112155286634524) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7822338323837052616762) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 6493884492663606050824) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 837764097751072812) (lf 104465953390654) (lf 13745439023113)) (node (lf 12953559213) (lf 1144030862041055260) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867162) (lf 8265096218100487585864) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 101164197117960) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207314882576) (lf 954873081225707592) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1630279) (lf 1026937269984591912) (lf 1630279) (lf 1630279)) (node (lf 6913024035) (lf 9372062998708729348180) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 792710506137124876) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760533807327459983364) (lf 3457383) (lf 127550328700950) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 1035911484024455192) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298815690) (lf 13422362676) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 1103512761596231716) (lf 1941613) (lf 1941613))) (node (node (lf 5435957257) (lf 3489890311) (lf 828759099599880230) (lf 5435957257)) (node (lf 1466419) (lf 102258474123292) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 9371927876426256826426) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007675) (lf 8781316786604770230280) (lf 1007675) (lf 1007675))) (node (node (lf 50029725442067) (lf 1144008871808172043) (lf 130854232637528) (lf 50029725442067)) (node (lf 17114341567) (lf 1144040757645852700) (lf 17114341567) (lf 17114341567)) (node (lf 14832853205) (lf 125357748158536) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 7453376393276635529224) (lf 3326229) (lf 3326229))) (node (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 16643981352) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 139653010145376) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 738671705165316116) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 828753600833699860) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1144039659006836836) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 8412634126500250615852) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608643271) (lf 1103490769484300296) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1663115) (lf 3506553) (lf 101165405241370) (lf 1663115)) (node (lf 6936768500368374268044) (lf 9150485864056349065240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 14630469684) (lf 16040730831) (lf 16040730831)) (node (lf 17114718415) (lf 134704134553680) (lf 17114718415) (lf 17114718415))) (node (node (lf 945853788618653843) (lf 125353654517788) (lf 8560081977201117233194) (lf 945853788618653843)) (node (lf 12752191666) (lf 1144016568389681180) (lf 12752191666) (lf 12752191666)) (node (lf 53332287332377) (lf 9371864829330008408128) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902398014) (lf 7010501413119470108680) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 136348770959412) (lf 127550328864836) (lf 1302559)) (node (lf 1153027620231151800) (lf 426024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 9150593979034708475980) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 7305577262904345001996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3539285) (lf 81369766592532) (lf 1089541)) (node (lf 57727649128487) (lf 900803493189877784) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175256455500821782538) (lf 9150611975841031946284) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66527500755017) (lf 1103475377126588436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253963) (lf 3539327) (lf 7453250307880231714852) (lf 253963)) (node (lf 7449600047) (lf 9150593950447406153752) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 1144050653250650164) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 134705073340504) (lf 2007251) (lf 2007251))) (node (node (lf 954846693886673028) (lf 123154362794024) (lf 891809487940780080) (lf 954846693886673028)) (node (lf 103916399583387) (lf 981896874993221660) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 126456722931776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 8781397851398063046664) (lf 3195139) (lf 3195139))) (node (node (lf 4362330137) (lf 900825487650652224) (lf 4362330137) (lf 4362330137)) (node (lf 55530236715075) (lf 1026930672914726952) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510288977) (lf 123159530176596) (lf 6510288977) (lf 6510288977)) (node (lf 3391789) (lf 7305604284502109274124) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 1044925280483049494) (lf 11074183301)) (node (lf 11745468587) (lf 774702702281457688) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 918839882200645684) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080077512) (lf 1103509462390210586) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695879) (lf 981868290710913048) (lf 1044936279626416164) (lf 1695879)) (node (lf 35737416572945) (lf 125351036780572) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916739) (lf 9150503897146556252218) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 630578720528236552) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 918828891312324652) (lf 12348751940) (lf 48929945346057)) (node (lf 35738356244511) (lf 14630469660) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 9150539933640156676168) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1044936277747367944) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 1117002668079775816) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1008926169741606952) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789603) (lf 9150593986731289870426) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 936849886958714892) (lf 3522869) (lf 3522869)))) (node (node (node (lf 84122371432581) (lf 3309933) (lf 127550328864790) (lf 84122371432581)) (node (lf 11068532859376786292772) (lf 7084387477402337886232) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062970472097464460) (lf 981896874993221684) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1639370194458083372) (lf 1103490771497566246) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 9731940489) (lf 102258473926667) (lf 101166210383910) (lf 9731940489)) (node (lf 3959840803) (lf 116553870114844) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632852) (lf 9371954898024021098554) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1711434936395595868) (lf 101164196741128) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 85231410240267290920763402) (lf 112155286732811) (lf 7674737351848366751806) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 864785690750451752) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 9371981927318366765128) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 8560181037701221892104) (lf 3277079) (lf 3277079))) (node (node (lf 55528088969251) (lf 1026940568519524363) (lf 55528088969251) (lf 55528088969251)) (node (lf 40136939708425) (lf 918828887084269612) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132901) (lf 136354743648356) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 1044916484389912596) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 765693306419363860) (lf 1335429)) (node (lf 10846892702916925472774) (lf 1117019160754192486) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 128106595147913) (lf 8043735273822407524396) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608413863) (lf 1103512759717183496) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 891797393312874522) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 8043735262827291246616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1035951066443415604) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 134702925807678) (lf 1007735) (lf 1007735))) (node (node (lf 29139004497941) (lf 139646432673803) (lf 855777393594843178) (lf 29139004497941)) (node (lf 12953526425) (lf 1008911876090232860) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769417) (lf 9150539929242110165056) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754603065534) (lf 738665111585325064) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 778271) (lf 864793392365174842) (lf 8560226107782356140102) (lf 778271)) (node (lf 1597507) (lf 954865381221548072) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 9371972922318135263308) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 8191020978444014092300) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 999880487445659668) (lf 4630585349)) (node (lf 57727112224777) (lf 1035911484024258584) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410282221763) (lf 136350985551916) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731139051561) (lf 134700107071508) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647215) (lf 83571943637016) (lf 828759099465662500) (lf 647215)) (node (lf 12819243183) (lf 9371981900930087698456) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 105565599039546) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 134706147213400) (lf 1728691) (lf 1728691))) (node (node (lf 116558434312324) (lf 1105960) (lf 891809489148756016) (lf 116558434312324)) (node (lf 102816351084699) (lf 1117004865827602460) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 7822338331533634011208) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 765686709349597192) (lf 3318163) (lf 3318163))) (node (node (lf 4362313745) (lf 981890277923356683) (lf 4362313745) (lf 4362313745)) (node (lf 55531042054213) (lf 954875276826345512) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 125358553464916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522861) (lf 828752500785184780) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3375461) (lf 792726996127137814) (lf 319495)) (node (lf 11745452195) (lf 8412490000317058220056) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 1026926274868150324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040878251) (lf 1103486373316771876) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 10201653272) (lf 1044925280483311652) (lf 7600842271574581133446)) (node (lf 11215908654132681310224) (lf 918828887084204060) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 8412670162993851039802) (lf 1728659) (lf 1728659)) (node (lf 1693419988130267224) (lf 6051198663690790535176) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5972893705) (lf 1008900883859898412) (lf 1044943977549987910) (lf 5972893705)) (node (lf 11732417495893935505438) (lf 1035951066443415580) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241869853) (lf 119860189937736) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 855758701897170952) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 13690830859) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1035951066443415592) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859779) (lf 139652607492186) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 8560145011103226118156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 738675007189975066) (lf 7379382255801213173892)) (node (lf 103915728511147) (lf 102264782405656) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465223) (lf 13690830900) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 1103478677137915946) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940553) (lf 116553869918215) (lf 101166210547750) (lf 14026940553)) (node (lf 12550824099) (lf 126450682724380) (lf 12550824099) (lf 12550824099)) (node (lf 134155184283858) (lf 136351925076026) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105533) (lf 1044909887320145928) (lf 2105533) (lf 2105533))) (node (node (lf 837756402512576650) (lf 119852807651339) (lf 8191291221909447508030) (lf 837756402512576650)) (node (lf 17114325167) (lf 981879282806915112) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 8043735291414593568844) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 999873890375893000) (lf 3195163) (lf 3195163))) (node (node (lf 55528894308389) (lf 1144034160575987723) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745223) (lf 1116987273641361452) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008066820260004) (lf 9372063008604333998182) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227973) (lf 828747003763834900) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p39604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2e076848526154c6e23e805b074e4c6a98ec05b26370ff41e95315a62a030298cc82109554c5e2508510a62b1d843a680708ecf1d9c06053138e2216320a1c05b02a6050a988c0c701b20ba2987c5b325cd4c363a68824a6170904201873b80b61cea3f4c0c10ec621f43f4835ea4cb054c93253098eba0302983c32b06c5085610a8220910f228c44386b2a60b0d4c18e530380b608c401e806ca6030cac1af52ff8e9a1f1a93bc05b00de49dc3a452fd82a603ac11a82a70f414bee02d803f081e01ba97cc38705bd4bde2d984aea4c3085c18e47a180b64a5442987a1043e00440039260a52b016c3a8877925294bd602d8153028d4bce43e87e8a4d7030493581d0a5e3031c06c82ea8f031dd43c0526f802e030493787368f63214c3d847ff91161ffa977c1e10539203e3f6880ea5db0e341755285a50a0302975c055050e4ba60f0820a8ebf1d7c06051d98182476425452e7818212bc8ecd1d90eb94b961c6831ca5c71d343ac52e182160502127c32b049d4b7e15f8382a5bb023412752dba586090c3d38894a5871b0c96152d986b20e2296bc8b10fb7228c3ed526580b603ac0cd9264a5ab1dd43c852d390fa1eba968c82b0fda1d6a967c2bd05d5498e04880f9051a498a39fc73f10554b362d4849f0a194b2e36d92c98dee223c45188a0a4cb072c9328790a58f1f4c3d3c8830f4d4b16342862c8dbb1b0c267851d0ab61b72961c6d10db5210e45188429123224c44847658eca0302417c8a3105d48be36482f1060d1f6691787d8a5830bc418248ad915e22b491b476b8ed622743a552bf892e037a3ccc0f70f31492e06380cd24954ab636482f125594af602f87630f3e03043438224a577094495cc0c124de1eaa3d4c89b0f514ade0ee860f04494ad6445879ca5671e443a6c88b0e994a9602f823525494ac602e8142a55f054c0e5528d80ba4a32956c305244e0cc2955c8af0fb14aa63648305246a1b6a953c7ab0f8a0b6a952c03b00d91d5e44e8756a487493c16d4717a4861c5a92ac6c3248648da3a3c747115a48aa42fc6b324aa217a951c89d0f554a6602f9298a51306640c580c1013e4a163ae889b0ea91e6604892848e83203c39fc0c10e821d9a39ac7990f421cd439f8749101a4a22950c76101811cee060875d0ec21cd439d874910124a269448070a53f03041e98761253b222c404529b8f42214c406529983ba088294bc3a707b14a56036800502814a4e02891e28f8b22743e25291812e124406f528fa51e03023bac88b0ee94a3e3ba888b0ec14a3606087610e761dd40a4528b892a144216ec2dd0f971cfc3e5528980120f4a943c09124951dc644d8770a50b0134054528383fe2ff2934c05d24d14a06036924d818249343a4527f90fa1e0a93ec41f0a19497692e8798a4f706840a052798c8e084293bc7350ee2050a93ac89b0f3149ce031807c8eff22743bf480591362012938c0c10ec21cec40483d0a4df22743af526d8f1a0732935d24d0f1949a6085926781821d84932c73b0eea050a931c05501511dde3bb887d0f3d49860a0806d24bf1dc492ec89b0e91496e3c79259913a1daa92bc41d0a114956457888491db062c47652538e7e1e8210ac7a101821cfc3b2420d841a007c10a41838126060a928c1dd043d493e06087c3249b226c3ae524b80a602a2041c063010549263688715236a1b62923c0210066082a922c715248722b43a3889f913e1bda0c3c093030d46de36891b6a483036c1c1523f863e0bec18b523d8d9e15dc27f5227a44e1f6291dc1e903d61b023a2c6cb0c921b8a36ec4f7106a1b743a28896a4731b4c31b86d8a46f1b44915521da43a1f6291ac88f0f9f228c3e7474391221d0c3f98388a4670b3c1c446e58d961cb419086e4a46347bc01a522f8e8e1fba916c055041d48ae3758716a45322b4913c8af0f9947c618387d18dee47c43e852258d861b72444c8890d6520c64498830908321044578784a447015c1075221908e21743ef521f915e210290ec8af1119486e44987d0a4330b1413248598cf615c4221846e8997224444988588983130406584caa42f078c0f08346a42b07841428264a427141c08b521180c603f403e520f821e04d28eac3a923a948366cd920b9b4a18c46d05209a4123dec1fd8f728dd31cac3745209a3fe3df41ff8f70a40f0b6c3cc889b0f8548161a683468fc7226c3f152038e5248061a7870ca3ff10441fc8f76a3fb202c8fdc87d0eed47e61f686170d8147de06880d7006947d636285f123e71bdc43191f1912622928f7c1e303ca1b028f6cc3f069a33fa8f5c4a301bd47a635d850aa3cf11f4256484b9136212a8f2c57508f1303e607834d1981478e03184210101478636586e8a3bf1b2c37251dd892a13228edc06301fa02028ecc89b1041475e160869ca3ab025c24c84488b7b16f42dd870ca3a7125426480c70b51473e24991cea3a3018c249841d07d9473e20e84c8a39b1bdc1c488a111461fc28e5c5330dee2104457889ea393079c13251c78d861b6c2f5888f10c3228c43051c58dee1eec44188a6a3871a0c8e0c5750e1946fe37685850a76122438951bd8ab214d28ddc4b7097e037a8dcc6c30da21bac314862d0c5e1a148dbc6db0e2a46d644691b3915e22b28d8c115030146be36186410a3e1b7a26cc4d709b200d236cc6c30db1) (ReplayFast.packedGroup 6 0x1a749ddc5d90cd54ee6269923ca76f0e841e853b58cfa0a7a9d9c1cd013e1e3e3ab878ea763088400a83d2a74f128c9d353af854e181c34551eb859a47aa9d6c5d30cd54eae3b68758a7531ddc11153a78e364e2a9d2c2f1065d4e8e22c809ea3c703fc8f153a18aee140a9cfc7f107114e762db81cca73747ec00b53998926130a9cbc0fb08d602aa9cac77524f54d169a28748a72321743b38749101e4e429c9c41300e94e46038800907a14b5696a92b0a71f1e8c40783d4a71b2174936531990ba4c629c5c2cd0d394e26278812ea70f05849395385804a082a9c1c5f704254e060bb878304a54dfe3a68070a6fb1d249bdd275043d4de60289272a6ef0e841e9446d88da02b29bac2cd0537128406f429785361c2414b5373841607943355371904212a29b7d1fb25614db633d870ca6d74cd43bb927aa6d31dc493d536782221b029a2c77102854d0e33e829ca54f0a940ec92a704a14ce6036925f24f54cb639291dea6571c9c2cb871ca64b01b498ec74926271dc4958530b883e4d22984c81f11094bf63cf91fb02914be695a9334a5ef054c93d47e5a5461f9295ec77502914ade94d83d2a55b042c0a4529780b64caa942c0892509085602f82148e2f1bac38b5289856a4af292ac0e5251147e603391f8a493023c9855209890a4ce239ac0610e691e7602f879c849f023412751ff81de4cb28dec48125ed46de15492f88873023c21c48af891e4c4a455c061256d22a62439296914f1bac92a48a58dd646da451c62f241105060cd81409143019c9a2489d80ce4d0a0a1c19b0285226e0cd92fc912711fc98e488b81124c92444c6ef2559220e02b820a91031bac924487f882647fa038c05b00e101b602d806c80e7016c039406f80b601ba03ac05b00e914ee376853a8a6f1bb429b45338dda14ca2f6c6c50bd917be36285ee82ef022c0bb421f80be087a050c08901410946046825082f3022c0bc43d580c20f521e9c06107a50276044809c886b023c21a43d180c20f421ecc06107b10f5e03083d6844b017c112422180be0882111c05f0445052602e8148828b01740a2414780ba051a219c08f086510de0478436813f022404f40a38112028a184c6c906110c1e364830686171b2418544f98d8e13e227ec6c709f913ee36384fa89ef1b1c27b43058d920c12129c08d04a51b6e36186da8e271bac389432f8dde0cba29cc6ed0a7114d6376853490f31bb48de43358dde0cd2199c6ef06650cc637783308dbf1b0c36f44f58d8e13d238ac6eb0e2917c636285f08bd31b142f445eb8d8a17aa43bc8931111218e449886290df228c43b481b9146206a3dbc8a30f6d1e1e45187868e73222c39c483b911620ea3b6c88b0ed9217644d93088e67226c3994813913621e23fcc89b10250ae63fc82b88fef1fe43fb47e18ff21f823ebc7f90fad1efe3fc87be8f171fe43c5485b90ba216a423c85d108d20d642e8834903f217440f478990ba1e22435c88310dd2076441881c90cb220c43246b3915e1aca42ac8af10d51fb63f6888090a71fb442a483f8fda20fa415c7ed1055200e3f688028cef214c33b487d90a621fa438c85310e11e5e429879690a321f4428483d90fa20f23c9c87d0f251f0644e87c08e6f227439b47fd913a1ff237bc8ab0ded221645486f690ef228437b4875914e1bda439c8a50ded1ace44286b28cef21dc33b47c190e619da39ec8750ced0ae63e082b8802f1cf400b47398e72005a39bc737002d1cce3998016a6cb0cac0d182af06bd4cd602f9334a4f7042c02e927aa6bb06649ae536381ee013493952c18d924b0290cc09524311ba636586e8a41f015c9075215812a48528e7c0ff239d112604b8448815f024405740ad812202b22fdc6cd0bf508b6032822c84cb025413251c9812a4722371c6cb0dc50fb603383ec80ff018c03f408580c60212055c091015502a604880a88bf31b342fc46018d9a18022fec6cd0bf917fe36685fe8a0b1b3c28245018d9e140227fc6cf09fd140e36785028103018c04046e78d961b9a8d8c09323610606049818082ff024c0bf4185812606129b0c05123b54a4e07f9292a6bf1c9c386535d811604240c48176a65716dc209932aa6b7177c01a53598fa61eee44187baa54b03b495247c5855203c41c382d88f571f143d551c38e5e0d3c8e152e18346017c970530180a604d2969c5a9252b136c2a94783a5a61e0a928d2950fd7214c3f5439b8566017c0d19301073649423cec2b303460cac928836307371e7444587e6872b0e6c37f839490331fb440c521180a248423bec89b0ef94d5e04480e704e2010c04e4141820e05340a0407d80ca03f403e82bd26a14d5614f935381f20baa9a8c31f05d54d3e20e850ca69b077c108476387ca1432060c0c10ec621f44288588a6974ae4129534980c6014404053478ec603029a2c41f01014d0e080849301bd4d06080849501bd4a1694280a0a67f0b04175533d870e072a99dc8050e914ce602d808f0e824c6a99bc44b09894cd61569250a667201c40ac89d1029202604a82bb01bd1d7602d80c10eba226c3a48071000e08523b0c0c10eba1d8444d888b0e922024037800907a14cc607c932f80ca0af406f532d881212a2995c07525660742994c0cb01ba0ba2993c2350f414c9601c80a0a64716ac2c5532181960baa98fc74d0f59)) (q (ReplayFast.packedGroup 6 0x1a7c361817106621f743ef87e11062211c37b85390b861b4c50c8a1d0d4615cc2ba8dc51b42114427a85190b8246ec6b9555f8d224caaaaec4bd0b89556ea9195592a43136ca905559aab2156c2af8b4aaab336bc2b48b56a92b0d2ca4a5555aaaa555c51e8123168d555e08f8129154555565368afd02423222aa9c06302c5240645f88d302522322478d55311e2048c48055538242047c4bc555180ca08b401580deaa9f223c43085e8aa9b0d2c386554b8da61b62aa4c4d30d8154fe338953ea4031cbc9005547809e020aaa2c6510dc5550e3578308aa0f1a8c3529506aa830dbca7e553f877a18ec2f4553d8da21b6290ac5d3275a4854332553b888611daa95c5d12a5554e62e982570ccd54de2ac857f0a6554d633981fd05aa09eaa99c097012a4eea3e8c6c90fa154c679390f707ee43e2a97c72d0dc554b6439921b06094fee9fd8070a23b44747ed826b226154ae32385f8aa53265c094891caa4f07f42f85525874e49baa91c4d32a43165c285551f89721722a8ec097012219ec23b551b906a13d2a8cc6850e29545e7ff818b1f21545644787cf245d544e96a81d0aa230c1c3eb88992449543e0488095053a0a5c34094f0aa1b17aca85c8650fa554260c58f888fa31f449605503911e262e3e792c09273262c0fd82031271262e49281fd13153ff67fe818b1ffa024404a81891f1951662b086c30a2a2214439883528b125f628b8905899e13da46ac097012615bca8148cb920a25f4465812911a925f6090811f12f9241646088f502462412a83c4f7060e54163eb8836aa0713542a95501803600ac10554ff807201b2a7ec7290e4153ee1758296a9f30d3c048801b012a00ac9019423053d53de43a88650bd13ff6048809501263ebc0c78ffca9eb0a7406780c305d553ce2e886c0a9e3006c0158210a9df1bbc43754e78c7a250a7d9c0910126539c7d950018fae4002a76c5970b8553ae17891f0a5c715fc29a488b807201bc971888aa9d351fc27a500191321b6a7d9d001031e3ecaa73c18903163e4aa72c2c303ce08b2a71c40f047e17945db531da63a4beaa70c2bd29b52ece5e78bbf077a2ecaa6fc1ed03de1b02a6ec08d054a1d92a6dc1df0459536608084c6a9af0acc0d592a0a9ab055c0a354d38b6e16cc8ca54d1835a0cf40bf54cf85760ba2a66c4930989532e15d827d2993078413254c78c7635caa62c6370c6235ba456c8ad1119530e2678534a98352cc06f8093068d52fe227844d1f295066a0c83d0a97b3e740ab8f84a97719b433d8448a97320fc3a954b780ce143aa16d42d07ad52d602b813a82ef06840858176a71301249c454b3812a0b1406f54b1a3aa52be33d86668ed71034278876b00dd52b6083810b1f0d1dae3b5812ea957044c0c354a98e6e1d2aa53c4f11845529602e9266a63f4c7c96e54a38e4e1c72a50c5db0d81527e171834f0d06029414e47ab854a0b643d592dca93b0a940ec826904a1526e246860507a5526606e80cb045a007c040548189325202947c19b251e051a176c33d243102b607c80ac85cf0bb406482e6a92f486c3f9549586ca0be41a05493996652465cb863d194d523e2e685eaa91b1cb4386548b8ae613fa09fc10d02fd04e609f801d0271522632586e2a90f135491e548589aa13fa90ac2c72429520e396832523bd52061d483eca8ff20d444254798ade51e2a3ec82f10c217a435684f4a8f7159c1e18460a8f31354281547786b20ccaa3ac4d30a0151ce35d85f8a8e315cc282546f8886502aa36c7dd28d7486c917546984ba4812a33c5d30cc951961a98342a8c715c4221854ca8c3215c2dc545f8afe14daa2ec6d12449516e1628382a8b3224427b86a32449515e2eb85d50069515626d854ea8a70d34386543b8ab650eaa28c1290329513e9558784a89b0974333544b8dee1a7c9125449913e0bc49558334a88f4b2436c544584ba0d02a21c2f1066951069649224a87f2114a1ec891244950ee2678538a873017c406929d24a64a840068220a86f023c244885ca86b007410554338ae2154aa18c057042150be1e9942da67601c2454c05d115247f40a4542b808201740729427028250a63b88754a84f063c04e542585520e1c1af54238d9a0842a10c03f01da09042078070a83f176433247e985520e1c3f4541d81ce114c02280a0a83700fc1fb83d328334cec0375417809a02aaa0ac59f2827136c2a654118d0611da2e3c547236117062e386fd0b81503e04e878f039950360d392b0a817136c2b6858f0a995026074804508b202829d6c6792759501e0bf8183022a1532a02c269254d500e08082e8a80300f4038535b8bc24d6a9ffc3ad07561b029fec80f07a14d2e04682af06564d2a9fdd25d04414fe608393350eee4ac29fbc8510b154fd615f838d27d14fce24983ec88db134c27f4293852611b29f8c4cf0a654fbe2d584c8a7db075c9be9302a7d713c454c53e982020baa9f3c48110b94f9607c9286a7c70e4438653e18e4e165c39053df80de4f76971809ea7b719ec33553d98d2e1c729c3c0fd270d49b63b8926ca7af174c2fc5387809e4e1a9eac775028d4f4e16082e4a7a30b0417453cfa77a19a29e6c2b125414f2e394871ea79315dc38653c78656068c0bb53c585f20d1a9e1c38d057e0baa1b4c36901bd4f0615f81b126814efe0d891eaa77b) (q (ReplayFast.packedGroup 6 0x4c7a796c06720e20194884913d22264c9a755c9e500ce104c8398fe11e5a3b9c4f28409213e104c0c780671d563f9a9a2d345254944d62b884749d57034c01181811fc227940628019015602a434191352ba615c40338eab0e7d44d62048067113644da889c06700460a9c15982ad226a5344889509f8312019c84f4fe187de035c06284c913ca3b9c0ac811900c63f840b188bea14b00649c24fe180ce3b9c4f290a5031e3f842068fe6a14b062406980c5004600640558467214a502c0c050a580ce427c20690a493cb019c0318ee713ca3dca4f7c18f13dd57f614380a89df702340ee873693df039404f49e580c6019c4f284f11ec5279603180670232034c01189e513de060478449ef80c6019c77d81510232058c0c488be93cb019ca3c850f0af6163c46789e50a3e27baafdc18f276557e602080e51efd57de35d8502ab8f0fecae353e384e20282777cee10c1e3bba27cc82f09f11cfeace839387264f8a256c73f095957d60eb821eabe70e34ace55f18d761442af7c7d7061557b635f8510abd757a47a8840d22a157a620083f31e9d579e2bd94b6abcb1b6c91a8306abc703b411a82a710ba52943a4800500d957861ff840b1ec5574e03395d32bc210041fe9166abc34574209915aa34346848c4841723154686206840f2341577e1fb84030802465a755ceab08123a8aaeec40107fa100c8d355db82d204d2aecc1dd0429575e88790771136451a94cc2ad25314fb611893ecabab22b496155d380ce018c7a88f5507f23d4a7bbcf7707e63daa1c8c39127d1574609e95cf89a6522a8cfc15503360742773d19f1dcd5736348871ea33f27440118019027924162ad8904a21708c486950398d4a0c1a796c06700ca442c7969108a06b40d42098415234140d68ce8417233d3b9e03180671dce3ba481c840d20693b9e77383f7080240da773c0632b9a0fcc77355cd80c63baaae5c80b253a47ec95095c980164ac2ae3c3f51ecd57162e885fa9e9b1aec2864f359e9a3cd2ae1c6570caa17442ff525581164952ae0c2b30f4156fe3e7830a9eff063c7bf4fb7831e06247db55bd82a63fd2addc4d3274156de3688712ab6b110c33255b1ab6a102420995b12b6d56e6159928eab6f019c8c455b58b6e56c403180671ee556ce3a083d8ab630fe41f883fd00c63da2ad7c359246d56a61d38432a4d3068493455a7911e549e3e78304a85f07fc96053abaa2a1b7a763cec71d8a3fc60c58edc9d8f063c0c48ec69eff027c9d5812e936f0054003942e93070f243fe874a92f319cca9349318d02480a494c2110d021c32467c6e512f23dfc4c188cf12621294033806312523fc421589b69fe3237c00c802520ba08c4ad982110c9626da7bfc98312f2233c06a80c500ca018c00c80251efe3cc4ad287250dc61b944db864b05d63d2c1088f1f045e24a649488c2930725e446789311306237c0318efd004600640a695b11dd5260e46f806707fa054c8394979a96e0c8cad348cf927e1b9449884a500ce018c00c80251306233c4bc842b2b5e192c10895a91fe216dc46d498380c60c8c0b449799192260c28b89d112f156be252806700c610ac3258a0cab5307fc06280d505d6018cad48f1320a642fc0ab832311bd56a603182351e2a3bc4191815511bd506e1d0941a9e5b019c032806307f2104c7964931ab520c8c49855ad80ce143249bd50b0609233e46789d1126d24c649888de919f236c46789d10a26234aad2c0d701a6019cad24931ab5e018c0118019126256b40af815502b656c476d55ada0ba56d40a9892920ea08e4ad69076ab6b417406a80c500c63decad689291f0208dc1758f4a926356bc06a8063003200941088ff1126256ccada8f7b125208bc9f48f4aab6b08c449455b380c641540a98f1e926303147f88019004a084406a8063004624c4ad989d102760bacada8edf02a23bc2adac23502ba4032498c9d1126156ce06a80c500c6008c00c8231045e274409d82eb1dea05447714ff18032008c82e95b11fe1417603280631e62054c82e55b193a204eaad6c0d7018a56b27f8c06500c656c4779815d1fe156c6032806302ae054477055af864256a24e8c067139f134c2864937926e146c28b89d0926f279429089ce926324dc28b8930ab5b192c26455ab8bb218a2ad4d4b72b4f035c069806723be1c94ad2c5a909b6143277bc14d1ded568e0a981591fe54bf697e8224925324dc0e389289e9b08bc7a649b793a2233c0e389b6ab43041ca52559f846e3c4aacec0d5018a0baaacdc34b073124064788900a04b4094771823920295666a82922eab2f0de4acac2f90639564e11a8231217d56462e88628ab1f08d4895558d8c1e3d1aac5c06506de0c6aa12c19d284956269ff91d0ab0f497c0a347358e6a0882ac2c3a107e60f42ac1c1d72b030ad4110557f87a602fc110537fa6fe2092abec04d01ee01faabdc7ff102d55e68fb83ecaaef12841f655758bb219b2ab9c61f29b50a0e161828305d155c615580e72541151e2a38186a55b0684956556f80ba06a43b2556d8a924752ab5c2ad044955a60d38148887715c421d9414aacf03dc040556584a21eccab1c7ed0d1533f602b85fe943b1b4c9958a1d19fa55861bc93e099fb1a4467e4a1d8da6557c5b693e126560b34369955f070254846ed955b06a6165c39386a50d46) (ReplayFast.packedGroup 6 0x14546b85621911e1b62543c1bd150d587e09484fd2a0a0c2ab0ec1c71461586e086813cac33070c69c55718b6e55c2b09c4f72c131ac418354498dde5122aefc6eb0da25102ae3d2c90dbd55c62d98eb6aacf144c28a8c70a81f0394a07534b83464d2a94bc0ef252d499607592649e5b03c479648e781ca239aaa4c4db0a1554ee0449570aa7303d416f54d780be535a454c1a911514c1e1579306a7f3069c9fc520981de48228f5c09123d5427e33e909ea7c7010c9f14efb80be3beaa8ec4032b8d4686aef91a092fb156c4be52158e124852a76c5712a7553363679548a98f18c4a6353a381d24e8aa33c1012999517e39394eca84f0104a1353978ab2517a127c2af049d46f607991bca36f03c48db48af835622ba455c2b11155229636188a4a54b11f49525123835e448a916c1af11ad27be02089eea39319f4a9c50bb8aea547285bc0fb01550a4e07d8292828301740a048a181fa228283dc7292c113f9e33c94668a8f06bc2a346198c323f9a732c7250dc538b639591de9c530134ab345c7835e171a4f3c053272d277e392871e8f7b0b0c8e447b593261b24337808f0112023433e867912d2283c10182790f7e1ef43da8e2d0ded1ed63de8679141e264c4ef808f011a19f44b4820308961ed485b8055015d1ed63de8679141e264c044808f0cde023433e8969040609e43da92ab2c2a26b43df86c904c648b473286f68f7b19e45078993011219bc046867d12d2080c13c87bf0d92196c3de8e290ded1ef632d8679141e264c044808f0cde023433e8969040609e43da92ab2c2a26b490f870901161ef42bd853713f2152483d921724591ef604780890cde277c046896904f21ef440f845f094a112cb0989e7011a02bc02a85b32175585e3078734ac2b022c0469442ac271c1c37d85beac23128c16380deac1f1bac37689feac1b080c13c49e793be1c1c337808f0112023433e867912ba280410182790f721ed43de921b243e207c23083c313ce5834281811906155836045808f099a135429c89f493bf19ec4ef560b86d61c7ab04c36f0e3d581e31a81fd0ce6523ab02c63503fa19ccb01c245291e21843d25419805e007410847618ec2000c0079418ac034ffc9f954bba976199aaffc1532b8157ee35f8318abe7497c03755e987420f524dbc2690f891cd64db8734abcf128c0d8871b0b5155ae0ee956aabbb136c2d08508a8ab1684a2a55d38e4e1c82ad8c057027956062ad85690ace2cda51cca39146e146452155138ae6140a81ac1010b81228e81a88a2a98b03f4175487fa06a3df443f8f8098db31b46a88129165d40d6aee90349db33b6477f942b1dd92ec61e183bf176135b66b894c51ad9151e08a8546a3d7018c07b91eaa82f1ddc0a3540b809a1084ab3538583ae0acc10f534581ee505a107c1e1041d4c9e26a854e827f06bc09f531f8bba00d2952c3a3089a10ca933c61b2aed49960d0815324da4bda8cac04b080e17941e45123893615242d451138cf6177c2208664a21344248898add03fe2b9a889c1fb03fa2bf2884cac715ae080c56450a3804204d284fc25d05313f9e35a86bb24760af41164f6d880a116402280e908fe0e84ac28807253a1ff441283c70a2e12a27b2c08b021606849374ef98ce217a24f2c60f2b01016602c89e51df210041fb906c9df3018c77e83f31df13cb60c78f2c9e0f156c26784f4829f156c267814e9dcf1c4c8da922491cf0104afd48dd823251c246dc7430dbd235e2a4818091a31adc28848b983364422416c19b2a25173e8fe83d8829f20bc27a405991b63b9c468814f13ca0fdc01d8401020e0464031805902c622e4af388dd28e2165c2c788d311ce235c36384cf0dd6156c27a882d243e14cc29a8485074e068495887730ef61dfc39b880f07b21b542e786b305ee4d72769c18f03123eea46ec9e508020fdc8ca48cfabce233a46dc3ef01ae031426488d113ca0ff41fb8401231d23464f2806311a20fe41f98f671dce23444f28151020e0464031816303364ac43b9877b0eea1d5c40787911e0e019c28783f302320fbc06b80d500ca018ca3a8f2b11a6144c46d85971da62374307869d1ed93b4e06b80c500c6180c1ec84c500120e9c22589ef1eca119c7694f0780ce143c1f980d300c602d44e888d30a1a144c0e681890b8e3c1a468cee7020e279408c8063213e058c0cd8fe708fe12147bd92b11ef227443b988d30eae3da41dd804911a227bc2338ed69fcf427c0318ee70232058c7f390a313c9442607894a4a14722e40cd806300ca3cc408380d5018a01640a087732146499c07280f11dae3d2c7b483a100923bec79f828105d1428e03280631e620a9c1598f4b2be63d7a84fc14d1dcd41c635f831c9fcf018c7f389e52bd23d527f3c9e507ee10048ab4fe5820e4ac27f0c1a925613cb6138809c9d570a2c85249e593ca019c7f08eab1e5a3f940cd9071082641ca7f2c9e51dce056403380651fca4424838913d020e4d127f2c9e51dce0564075806700ca1024ad881cd0f221d347f292a5220d3f9603391369e5b3b9c4f28eab1fca104c796806720e53f967558fe113ca3b9c03390711e5b041cace838524c93aae7f089e51dce056407580d3018a019c03280230032063c0c48eab221241c47f290a3033602a40bf826706523cb4931828121c2448c98181d7055a)))) (q (q (ReplayFast.packedGroup 6 0x9eabc8c72b0e895e3e395951e896b12f425a80deaf1b14546df4937926e17aabc5c6c1263f176c98f57898d6214d2bc3c4cf28cb223c44688432366519429a57858a2a3232b19c6d12c655e0e2178532a9431374a5052d1a5a212a2bc0c0f509555d1690f9744aeff1fe43aa577d8b4a1c72bbdc523154d5de6318863d17bd09de1258276aeef541427d5759aeb21f32bbac3c3077e351ab72c2032dc95dce5e0855d17ad5ace10196b2aee318bc37156b3ad663002bb7c75f102a4a92bb6c32323bd5dae3df8868aed307f452457678b4a0f8428756658966599214dc06705355d963178e64a59b4b3428557638c9639928dad225236a1c52bb0c5211aad274e16393ca80b301644e9575f89ba0f741d955df8d86577aa30c55928c214cabaec4dd0d815d6e217846eaeb3487c29a575786461b9ab46c2ef2d195d5626d86c0aea712942bd85b892fb048c4be442b87ca10aab5dc51d2d755d462e885fcae9f0c7c18b574d87ca1892ba5c5352e9315ec39054fda9fa14ca419c5130776129c27a845d103a20caba3c51f1aa95d162678878ae871a8ca7454f38d9a53ca971c4cf25c55d063558304ae7f19542fc4d699ad22a5ab9ec5150a321474549573b9e0e325a6b4c5170a3635a26accdbb0a3e3562b9ccdbb0a462aaa682cd051a31559e3698cb099470b541c44c6b9bae133c6dc4c6998d231c46518513191d31a663595670a3e31a2635cc6b0a32321a682c51f1a092a5e55b8a970a262aa2b9bd1a70b6646aab9ad72706815cce361886eae63126c24e9708ae5f18e465655c78d86571ab96c343068a0254b9354fd8af653f2b95c093012a0d128bfc5b10b6e45fa8a1c5b322855ca68be85b323015c9e17f830100695c962eb81f0a3e31b248f8572386d60e5aa25c89928955c8623b80fb09915c7e37d871eae3b0d0432f86c0ae3704bc92d81ccae331b3417f85d70d815c5e3518538ae2b19143735667899a1ac4b33571385de0c12b88c1fb06095c3e33f952aaccf599c281570d85f20de41a1570b85f20de41a056c18dda5b02b84c7250e395c1e9619705a38e223c3579526926f1a9449b570382321412b80d50b291d5bfe10181ff17015bf690d9542adf7080c0ff8b86adf35be46eb855f16c55be62ac856516b15bc635d96f0ad735ae40868346adef5bdc57d855f19255bde2ac856515f151063619440adeb129c2dc56f3963a156458f56f1845218b2a23c6c3288d5bbea0c93c4addb1af41a056eb85f25332b74c56f29095a0eb4186d316dd368e36886d31b455b9e0fd8bdcadcb07f45ca550daa1a0c2ab71c2f906ea0d02b70d6e1167e158c5b156e18ad615946cb56ddadba158c2b28b3aadbf15ac56a56dd9b2615ac5ae56dbadb631e42b58afaadb7158c2b28af495fb31ec2b58afcadb315bc26a80570a05519691b816d28c95b5eb6b85590abe2d12b6bcdab0aca2d0a3a1c7430db55b5617c8348ada719cc437551baa36219ab68c70b03020d1a5bbc20303fe2ddab62c5692d895b3e2ad85671b1d5b362ad856718ed5b2e43e880ca8b304a4a2c56c9824613dab63c7d72d795b162ad856116a11fce43187f2ad871b4cb4156c1899e53a2b5fc3c328f95af63528304ad77048cb2856b985f20d1cb408180ad4715a4b5156b7824229d2a96c6c92a595ad60fd8bce90e321c440656b383fe2e22b58c56710e9215642a888ca4670d4c91956af83fe2df2b56d50b06155aae37586d12d055aa617c8318ad4f152c36054e98d8e53a245cc1071171593eb278308ad131b4cb4456a58a2a5a0aaf7d5ef0ded5a8eb4e8de6ad430d2c17c836506855a7e8e28278ad3b1454b4dc1292ca15a66b4c969b166a158c5a2569b8aca15ac6c056998ace15842b48b38ad2f015405556959a1a15ac58d568f90ce21a43eb88352d1e0c22b49c5152ca3541cb28569189b61442b47c6b109f548d691a86d8ad1b07cc182568b83fe523ab44c6310db55a1e3ea87d7106a1bdc35484faad0b0de43905609ac1213eab41c6c928814f160c093c4ad030be4b3fc377068159f6902967b868206b40c05679a3e617aa5f2c6410c6e2f92b3bc1c303762acab3ad647244959ce31d8b30950f2a1c59044cb89961b62a1ec7dd0da250f2a46c34f291959c636186c5195159be3928720acdb05c4a21546190865182b35c0ff010159a628a86deaccf046418356658976037ab31c6cb0e561c32b30c4dd0069597e1bc8722acbb1ca438e565b825258aab2cd2272749595e37794eb8d9253aa90ec359258648749d25645906a219ab15d22f246a4b0aa1fc6d10a2a50fcb2248b3ac5622cab2ac4df0069594e28a85191acd59469129613911e1f3c4179612ac9f1ac427b55a7ab4e1b7aa7ec36b29f9589e3759626ac9b223c36f503990de21cc447921b20721b6ab25c129061551fea3f84fa864b0c941cb56498252048c5225647ab7e223ab22c4cf2a6d228e26f86c090ff228c43f56438252048c51a56418d76045ab1fc4df022d58f62bf95d4a63303d498c563b8da250fab1cc1210db958de0108210a91b1b2ca465635a886489c9605633915a4892b18c1e10bfd58be06a8034ac5b08242ff562b91224b0a726cb711c8f04a46e54e3d9c8e38f43888e4cac531b0c3638c8eac4f21bc44792c2a51f0174947562586b22222b11c6eb10de223ca9e4d718a26) (q (ReplayFast.packedGroup 6 0x2fba5c3cbe91732080c5c34ca983f607f46544bedb1262f9c3188becb12718e431e8df2b12337dc31a8dfa932f18fc6fb478f942625b4101899683a703940c789ef0f1e074ac3cc03d30f160c612080749deb3bd40af815320c13bd6c488ef49de33bc40af9830b12305547a54ef19e3e0554778580f846a603ac47d23b0459623601c809cb11747bca18425f8d2a097c3335889a9be0992a03c1ad067a501ac43c40108064102c42c1e70c3a08b2c41c589020a62062968180b0ff09ac15282d8b0fb537c90c52ffa5fe0b62c3dc6d70cad49ae154926aa09706748255879847601b2c3bc74f107a149ac3ac3a7090a0f4ac39c03900dd61c606380db098961be0d7817eb0db1f2c8db5307a44e0cc27d7c08d01163eba927c2ab249e4c1a3d5c1d904d21eaac35c1d7044161a6401875ab0cf0144108820b0d0217e2c32c0ff0842132471484c1092211dab94c72b0b914e76079939ca2ff45fcb9452cf81fa4b3ac31c41d01010856a1c83d3002b003c00a8214b0c361846998a8d037a2ca2c30d86116ca06ec55c5861838e070c522585f85824c848eb585dad961a2ac19c6793065616e2219432ae0b15b42c9854e926f5c143508936ae0b5c1436d5859825215a4b28585788fa12aac2ac42f0d0a614e1258668b0a31afc285584f89be1432c26c6c30ad6589ac25c72b0dc561269108534a347121c240848f2345005e1d1804b002d611e28394dea62b016c98a5845812a024414b89208dd31ba426457eb807604240c480eb02f25fac0375195889a46527f2c1a91fc9610e2459584b08311fcac2583f812a0b0c06f583d890a0e9c1e853df881a114c9ef41ef84ca07bc332476b80761daac1dc1a9029160e61d083f3306f13c41e3542993de50a40a0583581f6124423380ab00421122c19c5d30ccd4c9e2b79326b063054c82a582f86a65d22c16c0ed00e160ae340952ab0531764a2658278ac25a4a914d229245d609624681d7256d608e2178664b0430bc419852b3a56601bac0fc0d3004655340bf51f3a3e63be2aeec0672bb9607637782f10d65606e3e786ef05e21acc43785572ccd6066793860f1ea152a6a548070a88b0d34a22544d8cfa5132bc7c31d2a731afc286472d8c462a4a192c72d06493cb60208f2ca60f0aaca9c41a383464c1ab91c7292e455b5e2ba978ead8b5b14b6b58178d0658b2c0ac67f0bfd47ae0d891eaa13f0d3484f53e381ce4f8aa76c67b29d9519e20d9466a84f0394a1357e78d025f9a677c6eb19dd59c63649670ab971cacbb655b980be56e23f4c19d0fd13dfe02e95ca88e701047bf447188e61c1c2385813a536088a95bc60f256e2792c08c409007e01bac07c79f0e9e01b40038220b01b022c934580b80a248c2b69c6c52da50b8e17182e101bd60262ae8872b00f013c03f58058d361c7ac01c129245d60061b9837101bd5c8e1a59722915b22b4a9e57ffa92a0d9413e8398affb199cbfdc7bd0c595fe6048809708ed5fde04980970aa55f0e8d08f692f863e02bfac50d2302142abf9d76111455fc628597ef8d7e0c5abf6c5d50bf15b062ad96c0ac5f033cb1757eb8efe1d2abf4c1b107055f9e2eb82070bf5331690e8cc4afcb4c143a156cda1d63e04118910eab475b34642855d18e93bdead18ef71dc95f8e17897dcafc3163c2e153098dde3152677c6ed0dde33ba915c6a52455254e12593a49067024c04a834688bb129c2b0883308ba1aa498448c7918e24840358952afbf06c41a157dd86b20cc2bedc0c3019e0b92becd7612ea95f5e9698550afa70374be957d585760b0433357d381960b929d1c04527455f2e35e85f8a86b00bca1a4cc5998a331c28c8cdc998b145466256238d86588aaded7cb2b7a3baabe8d2b12f9f002c42e57cd8a2a29e2be5c14d02b23bf21d7c3af08915f267aa912f046a43fa297c7db110e14bc19856298d9258a2be3c319062e5f16164822cabaf0e1c8495181893e0fb28a2d5d71f0144f62238fe6a27346041c391449e933d2489c83f722795f0e1fa8f729173023c24488b8af835d8436055938cea09ea8c2d1851e2a564c85757bf85aa09d2662c51f19895ef60fd92c0af6f06c428757ad8192031c1c1576185f65d828c2d1852f6d46b68d691830e2246aabb0c2fd0069130e24a84c295270b2c1164a9195262a442918d4e9527147428a8a92a36b1b448da55e3a24a460c19590a89dcf1b447734d6980be578a54bcd69152e5d846dc5185847608bc793514b9eae44c411a91029afb137cbd64d6ba2960e1c8c24d599afa35ac6ac57bb8a16143c26e83eca8930bc4ad343158d7e0c52685c6c9289134166828d0b1a3e144c6984d059a0a146428a8d069afb35f46e785131be135ae28c85151ad5453e8a78387225d5ee61ac832eaf6f43bcac98f408ec301843b057b59af6129c6d35367821e4d9abd4d7a921de08e47a057b389ba0ecabd8d2c106b25962bd7d50325855eb617e86c0af57146464855678db64b0cab357a9846e090479357a798fe129c63748b3916656da1b4c5990b810d9e1b38368af4b304428d8a60aa1b080ca8657a388ca1c32bd0c63119595c1e1019706978f2f1c60d46338c6637eabcfc63b0c7a2eeabcec6d11bbd5e6e31e8baead5f080cb57579986d64f825e3c1fd178d5e5e61f820319655e562cb9684af271edc13c576baed6) (ReplayFast.packedGroup 6 0xd641168f28909f233476a80cf00360254015809305f24814109884f0c1224844b08939045a3c3a490ced50c12006c0158213119a18d4067802b045a249449082031e1d213e00d802b012a024c17c92050426525406780c3141226344b28203045a24ec172959f1e1d16360498f030342025c79783a7090a14c42c6884f253a0f441fa8f2a919b275c4cf862f119a57c431248cd8c5e3ce4ad589b51199275e04b809332363ce44668ed10c5e3b5406880cf019a030c04b809501264b4c38386fd0ae23cf426393bd2a3a18ac4eb831123c13b4604b80930c5e15b42a986bb0c4a18a44dac31101a2033c04b80950c5e4ef437d91e1144d267e79c862f133e289a4d3c18b0399233679c88cd144d268694e83d2933f0344066984b0b51266e37f86e2919b18bc46691e10df654ca466c093012a5b54317952f06463b444cd892b1352249c466899f0c7e2684bc881c7134d24ae00d802b042202540498359138625d479d892a9337006c0158211012a024c50b89b51292266c79dc1ff2ec93b4600d802b042202540488ed11e763c5c13797db1e2e033c061823d05d63d0abedc0cf01860bacc2257659e020cac7884f39aeca289a766cecd1e2209c479c54fb8bb262ea79ec0d1018615b42b884c7084d3b565138091019e030c00d8095005618bca9782111e3653ec0488ed5012a3cf413797db124208f47a3591b89b61552c8cc63d03fe591c96158158cfe17e2afbc5772bee6052c8bd917161e158458559178aca15a466e543380621384a19986f0a99645668c85651635644e1a68281057e0d1c0d680deb2232d342b08b62b21f1bd4c5ac63d316964362b28561168d642ec85855f0ab62c2ac85cb0d0ad2336a673d90b19ce1594586590b8abe156458756f3ade615942af8d228603174c018825d060251349d69205093a05f42245909812a025c9d6562d8d0258b2c83c25d069a427cc82c29f01f202aac81c5d7040e6052c80c33f0d8163fe2d0871cb1fb539430c8666b1f71c0c37c85c8b1e712749c558d588123a9ab8dc8612a4f549c35785ecadff19c449b54658d9a1b2c35b94650a195b9e03787490ee205129a7c6571d3549665b581ff15b52fee5ca8c9d03fa2fea616d6ff2dce30b2733c6af060916fe36686cb0c9d11ce20d8656808f16fc08c816331aa011c2788ea7025f1adc93e8e22808f011c09798f30b6e16fc0a598d50d6e14342858e671c52388c7188eb51caa039407f84c3020e112c2394e67883e107475a4e238d9a1b2c32b412f8b7e052cc6a934f1cda393c08381410ee61dec92c883f1cce38a47118041031e04ba733c3ef0842149c2db8e66a69f16fc0a598d50d6e63e41f7971b1caa05043bd883f0a4e16dc9a78eb4ae371b34028821103c20834b8d98d8b1f31b34028821103c2083438287011c524d8414e58f7900a20e2b8dc7050e02107c4508e290539011e38186f90b56172402380ff0b7e052cc7b93491c520204711803701ca063cb8d8e4e808f1c0c37c85c90b5616fcc6a86cd0d96011cc7b8e290cae052c71880e5031e5c6c72a58f78b7e052cc6a83ef0842149c41c8771028239522dfc15b0b7d63ce36686cf1b662f340ff8c86a8cb0f9432745bf8b7e1b2c56045bf94e21b3c5538519152a145455a812909de13a427898f731aa1ae438298f30b7e15ec2c78a2d148a28ecc6792c328ca28cac7bc6cd0d9e55522dfc7030df21adc28498e50b7d4cee99d983cb1eb119c07d849109894b269649688ac4319ccb1058f38e06517ac78c25d292963be35b85a30a15217e42f85e8b1db075cc75c2a7044163a63ab89ee9a9f353c0948b2cb1cf20143fd4eb38b6216dc75958e588363a9ac71c5cd29ed638607798109b8316642e14d719b8235c46f258dd8a3263726b1cd631ae23542c6ec51f1b65636e5a68123160554a628a851d156927c636586cf2a5227c2c6ad8db31aa1b343658ad90252524ac6dd8db0c7a18fcc6e98df8d9a1b2c35b8763173163763658d78b1b7635436686cb31b614646fb58dbb1b2636c1f298d6b1b71b343678c6cb1b31adc28658d78d9a1b2c5cc58d58d9a1b3cc6a8dbf0d961b3c31e8dcab1ab1b3c5e95839809260e2927c0f5249d634e33e98d18bb2199ac67c1ff2f5d633619f85c72e39632e2ec86910ccd6326086922cb18f15a48f858c58dde4732c61d36700696306a1998bf827e1532b10c203126d51f6a3e9620b17b096490258bb8d221892c5cc053015d62de0b88888b16b07fc49b58b38d2241eabf9d7f3006962c63489708b15f169c39057df835e5f7a879c6910c4d3cd626d83ae9e4342cc79a8f20a16742cc11a8231219942ce859823b21e5073e2d981ceb15b0a949a358ab83be50c297fd87904764bfab83c6d10ce65c1ac54c6cf0ade1c32c53c57f2b6d5c6e083819b2e3562962b68180b1471c1c385829caaf70e8c21a957b07916286269850aad4f5a9c1a343458cfa09741a283410d7a044c916866aa40f09c40739206b13f19fc3004bed831e2fb2c4dc2b30445585e2469616930700fc1d184531306626ac4ec26f08a63062c4dc0e300e1626639498010e41625e363856910dd6256304860f208d3ed60c4818f1f693fee7fd8f96b1273ec47c5589180420202802cf9d0316401a801c18b20053fee0c590049f63062c7fd4bed83123ec25cccbed3122))) (q (ReplayFast.packedGroup 6 0x4762b9ec41f0c3e52641f656e58036025c06181a31f323e8404084211f36107c49c8f96ad6f018c07e80deac933e1c194817eabe3023415792a0a4bb497411155d9807e3e5249cd4dd01e624e44128f031f3956ae15182a5054e0aac7c68f8b310a3e8aacfcf8f047603d415594e505b609a47c641e983ce077c14b8f9b08fe018413380f32b3e0d3c0f48edd871a3e420f4c1e71f1a02340f481d5005e3e4c1a09509055e05fc3af8edd1f0d567e0f381df259e0a5aabac4831f45559601581df1f122e040f3801f0102107c7d081eb0bfa1634ab1932f083a3e6c7ce85b706d22f72ab1cf8d1f123e3c14b82692ac52e060f581e71f1a07cc06580ff01fa3e3c14b82691702107c7d085fd0b1a558e11e8b829703079c7c682691f3a3e6c2db80331c420fb47ab861f0b823e8411e8b80aa671084042552581de01c2a8ec0f5095d53761fc8f9c90fb4b4c7c580f510f64a7443e848d00c2539c30194e529b63e3416494dd2a2f3e4ca84c1a71f09539e1fe8871891a0f5a321c6051f2a16341fa949b10e2190aa36c2b12ac950fe1888f90a7f70e8c7ca539f811a57629bfc08d011e3e347cc849129654d3611b822f046a3e847c48ec525a64a4c7cd52d38c1e123407a8f9d1e060fe4957cffd1049481607a82b5046a47861fe9616a29703c40cf9004a18f06c424a806301fe52cc166871b277e025c0d18fa108424ef433d84c4a0fb066c7c250058c0e08dc1539005001a0884ab187a2a00b0a9c02f90050ec93b26303907d1d9143067cf90b583523e12856c103033a4efc7c9507d800600349fd475d811e11f43ae503b9f0a52f43d05025870e3e4a80dc2ab0c0a0fec23f985d07ad401643e868a9ffb4a741eb4ffb88023e727fcc32925b93fce01091e29f6f183c1d0848d07b11e06a36982082ef4ab43c081769f533ea47b483fd231d3ea61f883f71ef52a5e54b8a9195225cf4292851f15413076339867118393e9628e85231b652fb65f69516993b5b945ee4c9583fa32a40fd8c9519563274a1f8c889eaf141c91d4f4382b605547f94f3d9a4234cc28a8d3c9887310c6198515184d3cee07592ae94230d345084f399e7209bc1348fa89e733e9413590529e6f145462e8f338a2a04a458f4f2f9a3e2c9c0948c649e5726d45554a5d94ba3cac570812315b93cae08f812117f1297652e8a2f0252295a794cf292076114c7cd4f2988b211347cc4f2381de4dfc7654f21a3f6005a78bc0f302aa16dc20884af272a209278ac3a129353c46366934c9e0711fc2db83f9095d3c0601083ec9ddb120c5a44edda546093a76ac19b028d222e071888a9da3014c09e4ecf889a3b2c766c823102a10d2765c44d30ad352e3888d4a9d930ad411c875c975b07fc5164b4981de104c257930d00dd29460238eba94975394a70829e947f52947bf8a1f80260f4250bca1321ae440c1188f569427284c11c82331e29284e857823f1e4d284690281ad0681275e51f8b4902462bfa4e2d7a92295270e0d7853d030526d6b2496b71609130ebe5820c88d703ec23584c2935726ac4da81c7037a2b324dacbab03762b524d5ca511496070c51648c18b52230406f48cda04a2334776823520352586089817e919b233411b8ee092233c844b0894912223c844b089491e2526a607f9806933f17946a8499b971a2ddc5d649619e4208f411f82331e49244611b8f0e91f719d413c48ed81fa02120d1d9090345235609498c6918f19fc46348cb9da64012463c5772ff1068e50894e70346289a460c0d1019a025c04997d6834703440678097012a18bc0d186e31cca1bec34e8668834718bcbab899f019a18bc0d188d509a6399496641a392c2030c06782eb12c2267c00d8029026e232c46081a3005618bc463820b1336543a466c23904824052463c01b018601fc0488095052e233446389a90fc923067fe88c111f6071c48848cd812a024414b80931dba23344768ec483470f940d149a984de09ac806499f8c5e612c5134833869620ca4b2c36f27c1250e33e95328e83488429c42e5812e0254aba41a38346033c0618a2712c2267c17282eb2a1d0b964a189610186033c172823f0482016c04b8091010e006c04a802b0126082c4b290bf218e41f48628fbd216a08b41888485074e100c071860320a643041e981a1055e1d024cfc6ff2ee12636a848ff892cb033c061801b00560b94105894892c318bca9749498472090411f90ac928b1214a924939a53a60f2495c2f91065249e04a809305f248120d1d9090345249696392c092433edc7fd48cd81220254427cecd109e3b241348ece909f09ac1378f128fcb024404a8f8d1f1209a47c7458d9f1217947ca41a3834618bc51380c300365d5c93941a3812a024c42781a306f25b520d1c84f119a3b5449086050c121c3c0678091003602540158093045a08447878f231e063b2c79b81d904de163479481a30fca093a2c6c70f0e363bcc2c68f329243033c00d80950056024c3178a09143e26aca9789c5045a24ec108898d03fe4b047808f111e1e1f3c1958237273d213e46680cf019a18bc4278921143e28844d5952f070627141ac80cf003600ac116893b04223ca41198f169243213c4668ed50c5e18244908635128a033c066802b2a5e0e0c1168949124e24ac7944921819e03340158a13142e26a4a9783831386) (q (ReplayFast.packedGroup 6 0x65c06c95c1270a4cd40768f8917433e347c789b784fa500a10ac0eb1742173c7c58239032e26dc7cb86090806085415987e39f2652f43f1925f00e926dea5e89b71f32023c5d08f9d0b9e3e2c11c93251f3e105c03a87490e9a1dc4a6b87e31f2526de2e78f8b04722e840cb95ff07de3b247d189b7325b0ab4c93c6611f193b2611c82b51d9157fe2e78f8b047218bca4086031f2a00fc20780710e9249d494c8f8d0bb219843134ba18b9e3e2c11c8ba0aacb1d249dad4bd00e94c962e78f8b032e06c47c295ff1f252e8605a80bf136f173c7c5819720751f8e0cb81ad325a3e1216fc2ab05bd1d8607698788b9f26dc7c287613266173a3b0c7611f2e64c45d047618ec24c9406d80d92aca08b403e86211f1e3e447d182ab264a065c7108311061e3e4c3608387236e1f0c3f183610e22141c7cf4ba18b9e1d847d18f85174201f47c780f1324e64825d0c0c7003e2e822e7c7611f463e1406380d9326e3e5c2e78603045a007c01993b5010164de99280db01b25594c9ac61f045926de7c29325032e036476294bd01d63e74a6a91fb0e9e01d40368417080200f47d08f972ae63e223b0c761136e64c6c998f848ec3031c00f876117432e8493947619d8a3e140a98760b25b52b49584ba182963e14992819701b638840b28311061e3e4c5d0956527fe26dcb9e8fa300fa0adc7c780f1070e0b7c9ea87c6974305940a58f851daa1dcc3bc877f0fd6143c7cb830f06224c940d794ad1742079ca7289b70c0617647d185cf0c492e860d78f871f263e341a4832b26ca4f1c0e1859917414c967c2992d1d8a52f4992592db25a180cc98861d0c3e3e8c7cb85cf326705547ce45cf891a031c7ca80d932663e6c21080850b9e3e4cc9380f11f223e3c18f93e8b26712341d080f307e2649c1e98f93101606b40d891fb295a60ec7cf593184523e8403e8f8f047a3e24c97c05104221744c33592d818e0364a6d822d1f12007c01992730102052c9da8fa1047a3e447c7831f259d5f3e2468fa2a76b5cf42108f9d1f2a3e5c7cd8ed523fa6102992cf851f220c44be749b781b208b430e8fa10e5a3e5c30181971f3a0ffc7c281470ef6203caf48f948ec33b140cb81df1f1200f4c9687611f2606b47c294ad01d64c923b0c1e71f1a0d4c76281df325a3e2401e80eb00da1d443e589b71f1e4ed47d087611f0964b67c4823f04763e849da8f8eb257610c2c5885110155f3e3b08fa11d8a03ac7c980d91c425f3c7c4823b1f1e4ed47d182b7324e3e5c30f822d29ca3e347ab808d1f3e123c94753b5818e036430e93d105d653941a793b4b24f065c15b848d324b3dfc947808d001e3e341ec860329c95f3e3b08fa11d8a03ac06c957329b63e5c301861d1f46123498ed41b1f291d8676280eb1f26065c98e8fa32f9e08fc7c4992b1f2e1d847cf81af295a6492be7cec501d6065cbe78f89007a611403657cfa63a3e8c76280eb1f2664ac7cb84030ec201d47cf8749035e1dc497b8f86a75f61e47c4531d9d8a03acc938f87035e3e7c24793af032e016c7ca92fb263a5f3c3a4525181d60e1c120925106c164ae06c862329b51d860758197018e0364201848b0ec20aa41578f8f1f1a64a613e82e8b24f042c0cb8ec5324b4c747ca53af9d8a02cc15882b705563e347c98f8f035a3e147c38153275e3e2401e823f26714ebe1bb94caa6eb019c0d180df29660a8c16482bf1f1a3e2c7c781dd26ea08843d187ed275d160e15a823908f6127c24984990d1a3e7c7cd8f99082a03bc3ae8583095d648e0d18f17324350fc7c9591f83ce01f278bc2a9056e3e3c7d18101092e4cba03ec0fd057a08b478b927300fa05929a8cf0310561dea78bcf8501fa0af47d080510b1a5d447c8991f26a203f415e80851f363e840d180651f3a108c2db81550c460f8c5598fa301be170424181af1e2e3e1ac8fcf950c0603f47d08f9d08160554c8f8085083a3e5c76a91fd2bd1647e07e9350b23b0e8c21a558588fe209494e95848c873e541d086428b9f0b2407f819b01023e5400f83a1045a180c2e78146b2371074c4891d0b18f1e8c40795e8a7534ea40a358bb881e3e528cac3a323294dd60d186090c0e3e5c9ba8fa28023069c02e92fd25424a3495a801104494bf6005800d25f962167d180dd0192120c246848f1f363e5c7cf83e907ca1764a5d858f099161ae118986ab0af0a9416dc26905b5611692f92f4b00f0b3c25281032fb63e12987c481261d4ade03392b6aff3188436057db81fa3e3c20f936f1f4208dcbebd43f1f154dbe03d8f9d02aa295295bd2b7067a151c710809529a2007401885d92f814ade8c0803129a13fce07f92b726de3e5ca0b97d70c06181c8e88ff31f415f5eac193491f114dbe15a860f26de3edc7ca536f901620348fd92532562004411052b787de10747cb8f95074212347db92b7101600449b757a99f0a066c7ca97d1083a5ea2be8cf9501fe02048ec97a99f2e3edcbb8c80b23f6051a8ecc0511f1208bc7c78f8501fa02140cd814b04663e840eb805f1f2a00849338fa3056a47647cd93f30c06505c11251d99f0a066c042814b1f3a03cc8ec84050b6e120c7cc8499301a3e1cbb284a9089655b479a850aaecb209441087752fa1476623e808f01e6107c0408f95297e00849338fa32e7a3e2c02f82b51f3a3e142db84050336) (ReplayFast.packedGroup 6 0xb3c0f987c9083e3e548cf8095012e1f9414b84711e52255a8cfc4a5059e42b494b47c99f4208f40d180670f923e4cc0393be8f9316dc0798387236e1f243c9919f1f094a5e25282cf1d8a040c11d815f277e409494b52698942004416096b70036068c4508fa0a18f055402f808f033e12042db80f300220a9c3b39269294a214cc418f869dab14b42c449e588420404042814b07fe3e7c0cf801100c65b9495f8fa3091e02047ca92931f12180c9a58f8b03ae0ad44f28f97113a473c8ec82bf0b5608847c9879f0e224fda4f2c14b07fe3e7c0cf8ed5218e27929a5c10108420214967831f1f214afe16092bea64b08bc11b8f8925263e82970c3a1091a0fcc30183d3101e1d4c95bc03f253703ac0af806ea18f4a6c7db4a1f833e0ff4079848d00c20ac404693470ece47ec4078f85143e60ea5dcc2b104a12de63018b791f160af417582e9069e292c340864f06423e425bccb791d8a180c23f80f300c200443078fa309460b048eb93a70e1e3e4c5dc880901be3e3404981dd26963e1a5dcc2b31f0a069cace838502a60d843f392f30eea57249a34b7980225b9449c8f9909364cbcb5b8f8b0582183c7d14643a9ca3e2a1ffcf9d01fe12543f18f9700c600445bc8fa103460ffc06f8bb91f1e03c432190c705960b1c7c98f8b1f1a06741c38d410c124a643cf879327de0742321cf8f1f4203fc7cb8fa326923e2411e86429773018c24a80ff00223e840d180df1f2e4cbc1608f8b312a18ac6a08bb896f303fc24a87e31f2e018c00892931f122de47c796e51f2a037c99793c107420fcc1608f8b1f263e8c0ce98251dab5f447c24b79a52603fc24a87e31f2e018c0088f9507420fcc76a8f99012e037cad580f1059e3e247c2819b1fe612347d182cb058e3e2c7c68297045e2de27f9cf7f07a13b563f18f971f2a0fccad580f1011e12147c2819b147d2de61348b788fc71f8c0108ed51f42478c4e6c02111423e3cad580f107523e640478f951f3611c4794847d1f3a16dc20284a9139a208483e885c9dab1f8c1d48f951daa11c47948f9b080e351a76ac7e301fe62423f1c49f23023e747c287e31f16188c30f8fa31f42068c9448ed51fe63e6a76ac4831da94a2600882a305564a227f9cfa10346018c00880ff269260fc99797510b1a558a76ac19b00ba03cc2db84112eca12ba3f1cf850a0e46040318e210fc63e6c76a80f3256e3e8430b861b1f460ad4c068ff31f0e476404997c0a56f3b543f18f9b093e00440d18d411fe60a8c1539289ad6e3e3a7f9d1810c063e140cd8ec91f2603cc9cf980d1f1a4adc7c34ed58fc63e6c7c2819b2302180c05f84831f46499c7d08d4127513b26a0b989a9a8308cc11b8f8926c23e3a3f1c49f1f0a066c8c0860300c6004407f81431f46499c7d081a301be051c16387791f1a173e929956a82873e140cd97a91fe5004600881431f363e742028f948757104c7ce421db0223e52008cf9d02863e6c00884811f3e06c47c98f85035e52b407985b702aa0874416401182863e6c0cb80111f2606b40d88f85295a3e7cc9992b10ef6085641591bc8023050c7cd80f3042a00447c2421d818e03641c2838705d63e3a008c5cf1f16050c7cd80f30566004210ac603042a3e5c0a18f9b0b9e3e2c10e8ec50756107c7d08f951f3a181c2db8fa31d9208547cb81431f36173c7c5805f032e1f8c6a0934710ba214441084a90896475429685a30b123e7a6a0c5cf325a3e2a3f1c1431f363e6479483a31d9a12a21d5c2151f2e050c7cd85cf1f16036c06383ed290200841d58f9908e201fc04794bf02963e14adc8f93035a06c47c385551f3e14c46a0421d9daa173c7c582b3043a1f8a76acf95297a050c7cd85cf1f16017c0cb98110e921dc442e800b25623e12764c08d011e3e343308f989ad30fc49db42159f0a3e740a18f9b01e64d4476a41438b9e3e2c06381431d8a08547d08d6904663e249a48f9d1d923e148e1c80b23f63b526b4cf9d1ad21dec7c28ed582aa3b526b4c80f1ad23b2610a8fa102863b142e78f8b07de10747cb8f950c1257a26b4c1431d8a031c9a482151f421634c38989f17cd08560a18ec50b9e3e2c7108ba11f1e0a9c07882149743108406d80c701b20ba49f484c9238661c210ac1431d8a10840638215064b052c042421582863b142108d691f3e0e445d0808b00163e1c0d68f85064a08526b4cf85035e3e1c0d88f930b9e3e2c97083258eee0c921c8c48b25123e5a192cf930b9e3e2c0a18ec525263e240eb8421018e03649c28225045e180c7c880851f1e0e449f483250ca92e862e78f8b00be065c9a391fb1f0a173c7c58215295a06b4adc8f92842b065c95841439d923e4c0d68f85295a08548fd8142842b08547d08ec91f2606c47cf94bd1f0a06b4a5680eb264a35a47cb92891f0e022c2e78f8b00be065c3a793031f122e849a35289891e121c7d192891f312e862e78f8b01b20ab41538ba09ad33b247c981ad1f0e022c07581b11f3e3e14a5694bd0b9e3e2c0cb80d909163f846b4926923f63e3c156874f1f1a4c0c4db8f88a64b0fbc7ca803f2be63f82764cec91f094a261d492669d9352f40cb81470b9e3e2c159819701b603643bc91fb0fd6494c7648231046a3e247c7940327d209f41c28f8d06c203ac04681dd2ad61c3c944860323ae3e8a764c5cf1f16))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8400893651f3a3e841eb8f8f264a478c76282a700be03c424b801102be467c03a87510f963e5401f93ed236e3e4c46180df2502024c0cc8f869187058c4615281892e004406f937f1daa4a029f6c2cd2959478e8f18421010a00840a5926707fe143a992c49700224afc7c58235264a3b129b2cf8b257f0b2c30e9550a33f10347ca43d79f42125c710810105820f5c8cf84c5016a3e4408093e907261a0c174519f8c3a3e2c4f28ec50c060fbc7ce8f95007e3e449fa8f9325360acc3a4919f24ea61ac7c443d7858204047d08497002238848eb95511f163e449f493f51f260ba40ce82b30cfa480c7ce80b507de10847628f9501d6057c01f806f233e3e24118903a816b13142ba84c8816352f47c281a301e23e3c0798f9b002201a4764889d1f2e100c05a80b12ee21f941eb80650c123e2a764cec51f0a52f40788f8f057a3e2c15f8f9304720b047d1860701623b223f2c01101c203cc7cd81a301e23e3c95f8fa3113a037c7cb84910fca0e9c7cc52f58cfa0a8295ec80530793aae0c38f868fcb100ca4d439189163e5c20d83908e7f040495f465f9d8a054c32f87e51f1e019c7cb84851f3202d405f80651f163e4406a80c508f638849f68f8905d23aac147873f0b7a118c263465f9daa004432f82c126813b56003802b003600b404b81a31f323e842428f970c36106cabc47e580ca1f9232fcec51f1e3b540a980b5017a11ec00880df11363e2c9f78f93070e1f9c32f85ab105a07447ce869d000a1e44311861d0e9a3e5cc43929a8cbf0e1c7628ed5017a11ec0088e210b524af47c392f50ef21fac9b28f8d0cbe5d54a1cc30f1f214af671092bca7df3b1444d97d6a57b448c7cc84851f2e188c7ab822c9dab0b2c3f2c89b1f150056307934d287200541ec4007800e613a3bbc4931f35052608981152ff1051601f80f31e4612ac7cc844b2ad9001e7c293ef020a001c23d849f0932124c7cf8f991f3606a404780f32519001e00e8149000e3e6c0a2966b1d8905163bb8f8f01e200c40a483ed0c064fbc7ce94bd028a47ec3a7980f1f16187c7d0841730611dde0038f9b006205241f68023005200443bb8101113a4afc4049884800f00c40a483ed0c063e149f780f30fca3e7c7ce92fb1d8a3b540a294bd08263e3c3bc91fb257a494c3a78f8b00de001c11252fb82aa1f8a76ac14523f652f43a794d68fcb03cc018814907da180c26f8f8527de041471081a909024a3404592fd1f0e3e2c08997f8829305248fd874f0fca3b1476a8f8b257a3e3c07892fb1f3652f4a6bc0f104394bee20d94bd1f424bec7ca52bd805e00443bb82bd29ad3b563f28ec5029247ec3a7877924a60fbc9f7940d257a3e3c05a87768fcb05243bd882b07de00a420e8f9b1f2a3e742db87e51daa3e3c3bb92692ae94af61f793ef257a08e47d0841b297a08747cd52bda57a01c2a06c235215a4af6003821e82933e140cd8148828b3e1408294bd028905267c2810502911dde7c2805d27de0414018958505820af415f82bb1f463e2c7c98f8d034e023495e92a101e63e6c3bb841b1f42181cab59253083a1de476294bd28191dde1f686032ad21ddcab555859f0a4fbc0828031004600a40088e2101be2274b5b80e11f363b140a9819b256252948fd808b00061d3c7c3806f022604541f7841523f23e82a6bd2511f46188c11654ada36e3e4aa0bd5d92629500e9fa8f90a7ef004411b82391f1e5adc76253efa7de648417e8e21056e0abc7d18f8d0cbe228a454c8a91f094fbe7c582ad1f1a0ad47d18e210cbe35f29d7c3ef0b5e1204415951c8183016c2d7848101e6217441091ff0fca112c8ea852d01814ea67108f571f3e07ac7ce85af1f46079c01993a907da0fbc7ca8ecd2962136c91d4ecd890612947cc8f290fca0e8c76653a9893219b23f6c19f261d160e30382b5047208843d1882b0fda160a9c2c64f17323e82928c483091a12247cd8f971f32025c44e48938582037c17584a32a811f9e387819b01c2030c7c782cb002201a40a981031f220c447c98f17070e49441b08fa10fce18743a694db275d01f60d3874d00ba03ccaf88f8d0e922014005801310ba0acc1548f8b1f1e01f476294e50c06188c4498f9680fb079ca72861d00f94d460d381532696611407983ab875601ba9a5c1a700ba03cc0018009000a00f49588f890ef61dd4a70880f0c06224c7cb86231f464a5e24182b7254146f602f8f8d011a1d24a8b885ca33f1d24402874b07de4fd420d8f931f2e3e5415983a1136e3e340ee8efb020a467c1608fa3091a183c1e9519f936e3e349fa8f930e921ea4008940304ce4b741279648936f0aec4db50ad846a60b2812cf9707de3e74ac291bc9ddb3e547cb83a108fe018404b83ef01e6004424d8eed1f46409403180fd2d6e4cbc40482bf1f163e347c9860f033a2684af85025894a1092776c49b094a004416096b708493b56429880f1f2a3b54c208f969dab0fbc2db80f30f923e7c240819f0952112c4abced523a91f267ca85b70f92107c4ab8ec51f4600fc0af8eec8f930ea41f785b701e61294216951d0962120c2258fa30cba47543e48f8900a2019c71097d892af0fbc2db80f3094a019c167841f1d8a040c7ca815f30221d3c3a9879310561f9404b90ad277e40940e847e581e612947cc8f2908fa12a23e4c4a500ce) (q (ReplayFast.packedGroup 6 0x3cc3038f8b29ca3e3415881a3002208941f78f951f3a16dc2578ecd105212643e5932f1f1e08f416d422581025264780422381fe646a110c2251f3608847cb848d001e3e847ca83f507420f4c406925306c63e2c15a80ff001e3e84111956b046e08cc7c684399f1e3e241ffc2bb32510d8e1ff8a1b04423e5c246800f1f4208947cd8f9507ea0e841e9880f01fe0184a728f8d056241f43b380f11f1e0af4a70822d06c65f9c17443ff8442003c7d086850346018c003862b07fe01440ef80350bb618921ffc685001e08843158f97091a3e847ca83f507420f4c94e80611f125d441b1991f1f1e03c411e894120fa0e6e15592a086c7003c7d082251f3616347c482211f2e12347ca83f507420f4c40392a301fe3e34ab181d9057a0d7e1748267177108967ce82211f2e003c7d083fb01e612349578f028443003c7d08221092612647cd8f99044a3e3c1af83e326c23e5423894bf2ea216342038d4486bf08842498f9b093e3e7c2d985c11bd1089611084991f32023c24f8f9f033e124c7cd85b301e611ec1558225127a52fc2564225859e032c06e800f1f4208dc11e8f8b1f124d941f193488443003c7d081a300c6001c11082251f1e08dc11e8f8b1f1201440ef8035075a619a112c221001e3e840d1928900c6004407e88092d6e4cbc7c682bf1f1602340ee8f9300be35040ce841d1f36089407992b5252d08860078fa1034600441108f8b06be3e3c07e932e86bf08847c5835f1f3e50fc7c9819d070e0e6c7cd848306c50e6e07f841d010a052c1ff43639f36250449e924e86bf003c7d081a3251264842478711236e1a3440987c28443003c7d081a325120d7c7cf819f06c63e4c1cd8f8f01e208848db439b86be3e7c1b18f930e22067c247800f1f42068c9448063002203f44048f8d25324e7c3cf80f310a23e6c20e932309910d8e247800f1f42068c008914b1f1e0afcb5b435fa0fa003c7d0835f1f1e03c47c2900509063e6c7ce841d25f5088602f800f1f42068c03180070f8e1f0c95a94370442560c7cc81d51f120ea4028803486bf003c7d081a32512018c00880fd10125adc7c682bf1f264a643cf92f30f362054003801106be0e6c3ce843906c50e6e1c292990f364a8c0ee835925ba099c173435f800e00441cd835f08733e1c19481870a5a15247cc848927f610e2192d32502fd050e153847f07f61824a8e8825253a4ad49d840b98172066c153805f001e3e8407881a300c610449878f9f25f64dbc0a1848308fa3e8c7cc93bf0f923e4cc36882882870a9c02f92e68173066c153805f01e2003c7d080b91f3a10440aa97652a39003e0a187e31f46003c7cb841f139a499a007c3251f1e56ac0a18f9b01e63e147ce847f033605541fc88a1001e28fa3f1c3251f1e56ac0a18f9b01e63e140cd805d09061f8c7cb8f9d02aa5d9478148a182aa0fe49d447e3864a3e3cad58f850336107c7c887e31f1622840478f992902180c97e48a1883e3e144508f9f25f63e72450c1431f3603cc2418f8500ba0c947c795ab03361d9c4298f910fc63e2c2d984ad089622844ab8f9891430c947c781431f363e148638f9c8fc73884b9e830f27fd0c96b7287e3064a3e8a3f1c1431f36004493493ed1f2e24e47cc43259f2a03f4b7281431f362794040832500423e742db840511423e5c3f1973d0b822ed2450c1431f363e74202848301e63e140cd83cf12720e847f988a10a1d27967ca81431f36107c7cb902512723e7c7768f9891433e6424d9288828703fc210832507fe050c7c788a10a1d050e4f2862f07223e8c21080ff064a0204010973d02852796ad580f10c5e0e447d184211f0a03fc19283ff1f3e123c0cd8f971efe3e547db99251f152286249842113ca3c044504bb5976a47647c553ed893a0b04b5b53af8b6e3e729d4c19b1fe54dde23f83f126ed4b4e23f84a31f3e53742d9951ca4e33e5c7c582a700c203cc23d92d31f4612742518f991f3e023c1d394dd033e49c29bfcfa3093a3e642518f9f29ba0e9c047806101e611ec0f38f8d054a42d493853659f1e03c411681df03ce3e247c6823d280949767ab8f9f090203cca708f89007a497425093511f42105411f80710ea620ac25785af1f394d469d49934a4bb497400895509eaf004424f8f57057a4974aa84f579c423e3c7ab8f85297a535c3a48771045a0b240a381a71f254d36008925d265d4c961949424a50310347ce525d8202467e7cd903b9f220c447c293511f253c8e153874d256a50320a2cf95007e104c11a8f231f321d4c41587490ee2104c11a94811f2a4ebc7cf8f8529aa02f40d081451f0d29367c281a72075190e2468f9d055603c420086431f1a02344618f8b269a585a461cf9d08020c447c98f85297a069c51f4643855603c432194e5269a3e2a0a1c1431f151f9e2e985fe8f5300f415580f12c2e01c47c5874900ca1ea400882ab293a585c7c6983f1f15190e20096170c850f5e30d92670c9a0eb433c85fe87230e447ce8fa10c06230c07f8ec507ae3e3c24b87e71f1608d415380f102be467c92e80748723230c07f8ec507ae3e3c7d084971f221f9c7c58235019203c434e870f23c63e740af80750ea21f2c526841b1f2e3e548db8f93274e3e7c1c8819f0b6264aa526c655064629328f1d19f1f391f9e064861d0d3a1f9c7c248c3892e) (ReplayFast.packedGroup 6 0x6aca4082051f36519c24982e7016a5042102c0b11f42050c99f8fa301723e2c3078f970c0606aca408f99001e3b147ca81e9894a122401f84091e5255ec2f1865083570fbc05c8f8b01623e840a1933f1f460ad420d8f9b1f2a06ac00880671012003c762803f1f3603cc7ce80b91f16120c0f4809701be0afca5e91bd00dd07a67cd85b71d9906ae24f84991f3e3e6404780c0828702e47c5860301623e840078ec502864f441748fa301ba0a8c15f82bb0c1e3e5c7ca803f035619441f69481073e3e640f48f9b28ce02d433f847683d312240078ec501e6102476741ab81623e840078ec507de106c7cd8f9d01e6120c8de929a828702e47c580b1001e3b1402d801105c207a47cd80f3028606ac7cb80671f2a00fc1028f8d011a0ab40ee80c11f3e127c06f8093012e3e1c7cc847d07463d947c240c19f2a3e741f7800f1d8a42d4060420580ce00441f088088357050c1f780b101723e2c17081e91f3603cc1338fa1001e3b14307847f16f23e8c0d58f8d0cc209f47cc8f89046200f499d807083573e7c079800f1d8a016c04682ad03ba3b747c981ab2575050e05880b91f160b840f48f9b04ce180c7d0800f1d8a195432885e302863e5c30783fd16f23e8c1028f8904fa3b74b3791d7093a4eb2102c23103ae00f4a9282050f2e1d420a1c0b10c0602e47c581e91f360044a408143093e08842508fa284433e7c7cc847d011e03cc1c2800f1d8a016c15a8edd1f261c440d587650fd60d820a1c0670286037a0f4c6031f4200441c88fa30c1e3e5c249889d0836050e01683ec8173180c15e94e129ca02e47cd93e905d20d3c14f86810dca4e1205cc60301623e84a728f8d002202e47d182bd2aa207a47cb800f1d8a287c5bc8f9e81730af49e882eb069e19f452540b1801e3b140d180b10c06050c05c8f8b269a53841b18f89007a07a47cb860508063e8c038849d0e924af47cc41e9857a003c762925d0eed02e605881a30022181c3048fa31f2e0b0414d40b19f2202e405880d525d902c60078ec500ca3e2c11c80b11f260acc52640b98346003c7628011017207a411c81431f163e44997831108f602c47ca840f04423e5ca5e941a84433e547c98fa3093e126424983e31f3e1c8c2388f291a9507a605c8fa30346003c762801104463e2c0f4880901be3e34764929924ea1d2411042238446068c008932f08f60fac7cb82331f36124424a99231f323e7c0078ec5011e100c85a80b10e7508ce0078ec508063e549bb803f101e1d4ca9242238346003c762801104463e2c9a682bd29c23e241b182331f2e227492e8f9a86c7003c0588ec48467003c7628403007a11eca16422381723e8c0d1800f002207a440480df1f1a3b2494c92750e92003c7628221b176003c9da8ec483d30ad40d1800f1d8a004406e847b03d208847cb889d093e12647cd8f9f1f3210543ae8583034a06ac0ee8f871f263e3419e94cb03ae3e22110c4030e6907a60078ec530261f9205cc1a300220b0405c80de8287003c7628239047e3e2ca708f88817300440d1873f1f36003c762849d1f3212847cb931b101e1d4c2518f9f082a03cc05c94bd00dd02e600288a8801f050c30181e9001e0d8c7c7400f83d2050c30180b91f2e08847d1800f1f42068c031801104463e6c24b80df1f2a0b2c16383f507423e2c7c68237271e4a62111c1e90286180c05c8f9704423e8c0078fa10346018c008847f07f608cc16580df093a4b4c7cc8825074e26820f4c143001e3e8407e8f8f01fe3e6c05c8f9707f611fc30193af255e54720a1c0b91f2e003c7d081a303d23e2c11180c9019603f407f93f71f1e3e6c9d78142844702e47cb800f1f4207a47c5860904423e8c0d18063002208cc1118f8e84673e2c05c82211f46003c7d081a300c6004411980df092e49c47cd4233801e3e8411b80b91f2e18241108fa3058e0b347c68f9304664a621b1c0b91f2e08847d1800f1f42068c031801104471cfc16093ed1f36037c7cc80f308fe0fec25183a71f3e0f4c2d9929d104a52fc25441e981723e5c1108fa3001e3e840d1806300220b2ca728a9329b641f47c6801f1f12088c06f92730102125c0a583ef03d208847d184971f36128c7cf85b301e611ec04680b91f2e0184257930f104e0a943c98f8f03a20e14be94223811a02e47cb8061001e3e8407080fd01fe3e3c7cd82a504d208f423f9242817308847d1822306c616347c480b91f162e0454940b9801e3e841108fa324d202e47c7458d86c6003c7d082211f4649a47c7822301fe3e6c06480f100a2536c7c5805f054e08dc2c688290f9646dc7c98f8503365f6ca4080831f32052c23e97648b1b0d8c0078fa104423e8c9348f8f044603fc7cd80f1094216341f6936f1f0916361d48f951f32101c765436384423e8c9348f8f001e3e843118f8b017308dc11180ff1f363e147ce85b701710b6e02892e8844708847d184a1001e3e840d180630022088c06f4233a56a1f1c8db422384423e8c1668f93058e3e349348f8f001e3e841658f8b046e46dc97c87c68443003c7d081a300c6001c11086030c0e18147c58f9704463e6c079848304663e2402881df29b600d4064839f075208947ca8f9907de3b3a119c00f1f4208843028f970c0e3e2c301823301922e041164233801e3e8411086030c0a3e5c1118f9b0906))) (q (ReplayFast.packedGroup 6 0x21ec303937505be1a341ae8f9281733e8c058802d1f160a9c0078ec5046a03c405c8a4d1f2502e600a8f97092602d4033800f1d8a02c40168f8b046a0044a5993751f1a3e8420d94810c064a647ca9275007e1d2494090ac816b00547cb8067016200b47c582a7001e3b1411a80f1002211ec52694bd1f2652cc7c680b51f3602e40608fa309123e547cc803f290201b420d87491f4249d43039298816b02d47cf80b1005a3e2c15380f1001e3b1411a8a4d1f2600547cb8067090611f47d18f99012e4efa060c011002a3e5c03380b91f4612247cc929108f602c40168f8b054e03c40078ec5046a29347c994b3310902e605a8f9f016200b47c582a701e2003c7628235149a3e4c00a8f9700ce3b549df40b5816200b47c582a701e2003c7628235149a3e4c00a8f9700ce0044240848f090e3e6c7d18f99059a4a4200ac0b5017a005205ac02d1f1602d47cd80b901620a9c0078ec5046a03c47fd87348173183c30483911f450056058802d1f160a9c07880b91f46123400a40b9816a3e6c058802d1f160a9c0078ec5046a03c41c88609080649247cc86611f1a4a6493a9564816b0f3c058802d1f160a9c0078ec5046a03c4008920524e20ff423f8fa30e6a180c05a8f8d012a0b1c06f8f85018222f405c40c1834e3e4c0d493a71f3d02e602d9390816b00b47c581dd08fe003c76283fd016200b47c582a7046a087c3d192750e9242b400493fc805b003c76280b101e200b415182cb1f460b0c7c680b51f3602e47cb8483011a230c7c840b9817202d47cd802d05963e8c0078ec50182187c7ca948103d23e62060c0b9016202d47cd800f1d8a3e841208415177502e601682cb1f4602c405a8f9b05863e3404682c91f260a8c06083ef090603c40078ec50172003caec8ec48183003c76280b1005a0a8c1618f8d016a3e6c04682411f4203041028f968183003c762861f01823d5c7cf4205801e02d41e78424816b00b41658fa30162003c76280b5040a09047d08f9108363e5c7ce8f9525c2190a102c2c91f26003c76280f107de3e5401f807130da1d420d5c03d047601c43a887cb30ad050e3a68142816b02c405a8fa1001e3b141208f95081e2eea0a1d4211f2902d671080b51f2e187c9f983ad28725d7205ac00f1d8a02d401682cb1f4602c43218f908173542498a40b5805a0b2c7d1800f1d8a3e549708f9c805b019405880f1001e3b1402d8011016a3e6c9488f99011e00b47cb80b9090a0e9c120823b07223e247c88fa329b60c4415586031f263e140d395b2805b02d47cd80650022124c06f802d03463e8430f841b27e502e605a8f9b00ca02c40078ec5002202e47cf849501be068c1c88fa302860fbc3d48f8905ca536a0a1c00f1d8a3fec49640b9801e3b147fd8485011e02d47cd8065016203c40078ec501720e447d182ab216a1cec98a8603007a536c7c440b98162003c76280110346037c24b8fa30c0a0aac85a9248816b019405882cf002202d47d081a301be4d940078ec51f421054058824101723e5c1f18bba817302c480d86931f4502d6058800f1d8a02d47cb847f0172180c30e8fa3055606ac0a1823b1f1221f43454143801e3b14aec81428357003c7628749100a539a05cc0b51f2e02c4167800f1d8a0044a6d8f89007a08ec0a187510f96567c116937f2aa102d630f93510c3e004425095508163003c7628f8f01623e8410280b51f3602e47c582bd0c3e497205cc0b51f363e3c10280670022088405c848308fa3e8c7cc82c1012e037a05cc22303563e34156808d001e3b1405a8f9b01e63e3c05c805b04664a82111cf911f1e4f0ca8b422183563e340ee82ad001e3b1405a8f9b01e63e3c102805b01ba11ec24f84a11f3e3e8c85a808d0eca1ec41af41ab801e3b140d58231087106ae05a8f9b01e63e3c1028067017200441108809035611ec24f849909423e247cf8f991f46023cac182b524a60a6a110c0b51f3603cc7c7820500ce02e40588fa100223e3404682ad25324ad492982230442037c23d849f1f3e0a6eab78f848443025c110893a84473e3404680f3001e3b1402d82c1057e3e8c7c99517252d088630b861b0cd906ae1ff8f8e816b3e3c00880b11f42081424981ab1f1602d403388091f1a07741c88fa301720b9c133956b0f364a8c5dc41ab857a187caa840b581623e84102849308360e447d1801100ce20247c680b528ce112c05c81ab08ca3e647ca8489074610d41198816840b3e5c058820507223e8c24680b9001e3b14a018f931f3a3e547c283a1034e0f648fe94d4840b08147cb80b900223e6c1108f9906c23e3404a932f1f160a6c7c2800f1d8a066c90482b304450d867cb80b9001e3b147cd82211f324c6c406925306c255ac7c543618496088410280b11f42004430c92bf0cd908867cb8f9b08fe003c76283fd01e6081405c805b04420a6c7c682eb057e3e4ca8b8ffd2be10a6e008959d101108861028011012e4cbc7c58f97017208847d1992708fe003c76280f300b63e441c68f932a2e57c4119d2b52ad5088623f800f1d8a03cc02d82b5044208c47c48f91071a3e4c0ce83ff1f1a57c495a88aa840b08147cb42239dba3e4a110c00f1d8a03cc8f04205817211ec0078ec501d652f498e41ab9c420e4c7c8414387fa549205cc0b91f16180c0588fa102864cfc7d1860f1f2e) (q (ReplayFast.packedGroup 6 0x24ee02283c730d2027a496c6c910ea1bdc43287d7125924e6339820310c21f3c496ce670bd5230e2e586a12a32199a2d6c3592bbe16b4b1948bd86b216b42da96329157540ca2e48a99a3e5db454248a18ac25a9244ed0131f8a415c87290e9089e50a243ed7751aaa0ef46c3487b8ac65bd2428c19b039920a60ad9388902f0564bf54813823e048c58d47eba5820c2c08f812316151f9636698172fb11f8e2e980c10cfe1f9c05fd4ed00aa0a1c05f47c98c621b4c95447c78e520e5a3e1d23711621f6c421978906611ec68118ff51dd6226c80c47ab82fe06140d7854c8f471224c8e47a18f421e8c5e147a981323ce4828827120bd1e8e5d987a107762eda3d0cbb117651e7e4eb879f024204a4537479f954a047c645479d8ad2587a3cdc72f2a990b6e13e82da8f2f122c2d883d131ee149a3c1d1d50eca10923bbc70b0dfe170a3b5c0f1070e0cac3d54765892211223aec15b273a496c9c4473b82121daa39ac08f12891a3643986a70bd11a2e08896608cbf16542e084930a1d190e1a6825d060259f2319c67d291918aec5f92948c33014c85b460980a602aa00ac0150c1218ec5f246098c6637da303c67b2b69176e0198265058e444a1cdc1ff07360c2a2c6c5e10181160e028808289975dac2f544af8cfa09741a6829e88cb21843e795430bd510e636491cc886f52541b294e5063910d61e18ef888071a9c8e343ff8ba2191c2fe43fb8dfa11e21ecc307075704640b1439f84960cba1cdd50b0bd90e4637f870b1b810d8e02b805102cd0d7e1af979c86c31664287435f943a3752192c55928c216e435184ca85cb00c485142df8242048c57d42c3858604840918b0085872d2c08f8c8c85370a6c5a1811f19090a6e090812315f101f603e8fd11f8a09a47e6428189724792129cd910ce23762119c34b072d088e549866684433ea42048f72843f15a4094959909f9087633a809b0ad65a7a102c27526b20c120f4c6810bfd06a60789242828b1e0c0bc41438cfa097433540c188864f6a05fc0a901f6216205ed9110ad215946dc40bb829604e477b40b9821a0602058c0f1073501f603e911704de433203ec27104d642f2016c0f327cd00566b694c71af1004634e849d0cd5003e07c8281299d003621e80078cf6507a001c02d000e3e2cc90800d02023e6c0038f8b00223e140078ec502a6000c05f80bb01c20adc9a58fa300da1d2403e9312800f3e447c2800f1d8a054c00680e1002a3e2401e800305663e4c1568f8d0022001c99c94d11f0d005600182b31f260a9c7c7838d055a00547c640118006003c76280111f160a9c15982ad04623e3c7c98f8d1f123e441c680148023000c00680c3001e3b14008943f1f260aa478b919f1f1d00b67c7800305523e4c15397d68007000c05e8f85001a03840078ec5005a3e2c05881531f2a6114c0840b19f0a00340078ec51f36040444d8f8e805b02f47c2800d01c2003c762802d1f1202c47cd81011f1e054cac39878816302c47cb800f1d8a12042418f9f1f46188c7ab402d805a003c76294bd02c62952058cf85001e11fc246848b1f363e8c32f8f9e805b077c00680c9001e3b14116802d1f1e09047d095730c3a5f3c7cb402d801a0324008810124a23e6c7d1847f0c463e5a001c02d1f1650fc001402d801e3b14a5e802d1f0a0034070800f1d8a066c3d0402d9f0a0034070800f1d8a016c11a8f8f02023e6c0a9819b005a21743a480b1000a5292016cf850336003c7628153005902c600680e1001e0eac76240039f2602c47c580031f2902d6958925f30f1000e05a800b00063e140d3800d01c2003c76280b91f1e04047cd840902a649da05cc0b501163e1c0058f85034e003c76280070022054c95887790fd60c9205acf85034e003407080c9001e3b1402d885d25421d2494e8775017202d47c78f950182508411d8fa11f1255cca6d8f970c064dda05ccf85001a03840078ec500b6001c0088f9b02023e3c97b96490fd102d6007903b1d8902c67c28f93034e0034070800f1d8a016cc9895c1046a3e3c0808f9b005a21743a4821c805b00340808f9b1f0a03840078ec500164ac48fd8f950e9e604200ac27d05cd003600a8f97001a00b424f90c0805b02e47cd80151f2e019c0078ec5016200b47c5823501e2004405a8f9329663e340a18603253249d43a48f9d297a4e4a0a1c0b91f3600547cb800f1d8a02c40168f8b046a03c47ce94bd0826051403a40b5aa12003605c8f9b016a02c40168f8b054e003c762823501e23e5401f840901824c543a4800d26f5030601f84092a4902e605a80151f2e019c058802d1f160a9c0078ec501e2016c008849301720e440d180df058e3e3404680c102864a82060c0b9002a3e5c033849300220e440d180df059a545a05cc0151f2e124c033800f1d8a02c40168f8b046a00440d4951729663e3405c92f9102d02e606080151f2e124c0f4860307da0e7c05c8f99016a4cdc21a41e981723e6400a8f970926004403380c10352545ca598f8d005a3e2c0ee80b501620a9c0078ec5046a001c94c879b254620541298329098a112c21b852d02e63aaa0d4c0b1005a3e2c15380f101723e64047800f1d8a02d411a91e3282d030605c8f99011e3e8c00a8f97092602d4058802d1f160a9c0078ec5046a03c400883ef08363c8ca0b8fa10f8e) (ReplayFast.packedGroup 6 0x524286834f069a5ba4aa4843f0dfe5db482f858f0af60514c2d9051151e360c6a28cf11b3a364c6cf8d110a2641f2547d2071b2a361c28a8da48a43520438285d92ea910fe2d1870512c25d549ff85d923010526aa485a309b60d341a787050dfe10fc4b0817f0a1a5d549ff91810292185c18c86e3064d10feaa4858f0af60d3482f96e9028a136c1a7870b0dfe4a54290843f205a1b8c32287e5a902143221fc5210e164a541a6905f2a92163cad284db2fee10fc3f285d129023d32290c4db30b655242c796e9028a49c45478d811a7e148454c4a8fa502350c28b8a8ea503144c28d8a9aa4e30d340a296e924e140b609c8327152e497c84b81892059497e5848b1915ea2d0459f82f124bd49de26d85d930b62584baa5271a40e366a934d24f24bf1b4483e9511199e04a4584525d988e41f46415005a00a32aa92dcca530b236ea928c1f30bfd493e6cc8b411efe362a456cc57188e320c6408359115949266868c5730b22c62918d43d2fc548a638297f9063948260ff9624a40f21f463f8d8719aa087c59e52058dea2a7463f82c31b0e59446d251e39a825174797505f89b61c2c38286ff0b4263fc85e905ea3c336ec0e18b4ea3b304a451a51cd962e33947bf8d02a38f59448e2d1c51616048c51951c58252047c53c51bd99c246de589812918a5467e2c79548a33b11f49465189967e34540e18d96a30f0acc15790eca297174c6be51178a0a43ce4e88130a1cb2ad454481c3148142d66f6961916e1051626d870b09fe0512812cba32c562fc20a2c34f216a051467dcc63154b2c04440c1c3194105161a7834d19f6051437a8881154a1bfc38587052912112c26091df21e643946db8d67204a2d82879cd1d1a12409459250e5a18e43942e984db20be1b04186917d06b22dcc8128d7aa1cb115c253821f1661431e0e18b4a954b1bfca4490b5154a36dc6aa85212eda2a9a552d489154a43066848b310386359a552c5130a362a9285ac70b0dfe5f82552c4db2eda2a9455a48818dfe522426d870518a633845898ccb0ba604a41dd86c105de0c1c3ea883509fa146cbb68a7e828b136c1a68145216a22046708cff0a2a2a9467950b589b632cc6468515154a3282440c145069e1c2c37f888116e234e40e197e11bd922061a788810a2a55242bd858f0b4234bc5b08def0252428e91495ae9103136c1a78d1d1696142c2c781c31b6d051667d852d069a0d3c38587050dfe428c4408dcb1a3a33842e9905105e2417c31786df1b9a569c447888d113258ac3ed91b30fee0512440d0a30dea0d344408cff2d362c4a440d0b5214622046bc902516e1220685a90a319f60d341a7826705e21c2c38286ff30b2174c8288ad9164a417c317865516e6569c3018359243a07d4b198881091e51b285ec65d0a99051617897dd03120bc41ac97dd25b256bc0d28144a16b42d47cb8cfaa16b33ec32384db0e165fdc1a687050dfe174c3f3905f04120a1490a9833088a111c34e80d52fb142cea828308a14732cc67d86ff0e0a1c2c1a685d320be0d3caa4857b18a6318c65a907d86b258ca82fc4db0b42515439086c1035a2582626cc4d18ba56bc65250518ba61c242fc4d1b964204a468d503b96d2329c6df969b1bed40961dd821ea03756bc802cdc32d462daa67dc6ff0e165f843388de316d20d3c0e18d3499e3313c66f8cf116223dfc67d4ffdace62da23d5c7ab0aa53fee91e8b389fe7044c0c24131826204cc01a49a78332269a5dcc5d917713b763388edc886f0bf421b48178332205a21fc43f28653f96073987e868b0d341a24fd18c7a633a4a4c94921653cee0cd8f3a9f9b120cbc04fb78ad251427d7c4852b513ea60808d509d971cbc7654fa7897e17026b4c47f1ad13e8e2d5835e88d716ec2354fa182024f4a7cfc09126613e762ec90f284bf177412f4f9b81c661ca0a8c1511fc93e66032983e9ee315d47b84f978cf24f5a7cac0891f5d14be377852e9f27018cc05445d8d8e11727c8c6c328953e3e36396868fd303c43f44f8d869e5ffa7c5c6732c19274e1b889d29f1315b4b684f878aea547a7c2c55b25c53dfe2b4969c9ee31cbcaae4f65841a08440f098a29ec71b0c3648c989eaf015c91849a781ca269a4d4c16113513ce6135988c9e2b06b4a5943f587ea3c52110c2211f5210041fc83f31ecd08861108f39081a10147b84f39a30e104c7b1422184424622794c56307861454a3e48638d8621cca2388630d4254fa791c5e30c9d3c5ea2386d90d4e553a781d4e506813c0611481f09ddb15d49af4edd8ace5afa76ac6c32c4d3b3634194529d9715cc2e14ec986fe1c7a110c22123393b1632486e69d5707942f994309ccf5a24447981b111938862f5950b149935b66ef817116e5354624b84c89a9708bc9034d419a4204a45944c8b813615ac8e2827a97cb07ec0fe8ca697731a44a0f866d176f19f43de4bb58d8a1b1c6a84bb38cd619945d8c2c70d392e0604692ba8f531ea479c8fa696f31354552c58f0a1529be13181f0949b0bc41844a3fad5a523a50fc7252ed9279618b83190592623a4ebc42f27e127361b282f9062d268636192ca8fcf19e43f3495783fe24b24a2c1e1243125069e58667073f0d4c1cf493d8b425522181c5a109b6518a0a2c3032fba04249d297dd028a52723a3c6d1258222ac3e685b10e8d)))) (q (q (ReplayFast.packedGroup 6 0x15ec07f907d160654ccc2547eb828a0d341a7870b0dfe2904453870f0eee15ec3f583532f5a17244509633162a293454c48a18e161bfc3bb834f069a0514453870f0fd65eb42e4857b1482235483e8a4d28e2228454cd84b2a6656f2526d5cf027123561a781451482573c46a47eb869a05143bb86ff0e160d3c4538a4104ce1724ae787ea917b0af418e47eb8b32060c09c88bd027223541ac87eb206222840ac984b1ebe272e07f953291ab2c7458d88130b5922f68e28ff502ee401a453c8bd114e517c58b48bda8be2d6a453c5c30b2e229cae78b4e914f26d42d648a196b207045a685ad16291fae3689225111e1f3c3f588a13216471c58548a18da2489444c87f7111e1f6c3e782f106b248bc918907d25b20cbc8da8123053605cc0e285850556076447f8b8090630d643ed97dd06660bde17b82508e2f20bc48245adab322412290c123148113be1788171245e0d4c98341c18382636c090811f191d07065548a43025229ca0a2d19f0a420d3c1a6905f028a136c38581c10a9e15ec27787171a0658a482f87090b5a329458281c318cd16b62d68b6519ee350c6dd45ada39a1bbc2d69459038634822d6cb1716522d3c37785610a2a228443787d12b8e5b0c35188b103e618bc5b794e92b8a3c1227ec11f1e5513be27784fc8b3f1c2c23644fd869e148485a44ef8dd60d3c0a287090d8613bc38b859f10e6486c41885ad2c46215c3178d1d18c62c9409484fd149a07cc2f286011a6916b61a784ef0e2e16b428a8d1c90af0d341a78cbe8e2f1c2ca4245ad869e34bc277c4ef194213bc375870b09b607042a7857b069a051446a95af06b222c44538a992db615949dc8af689df0d342d684ef0aca158c2b088bd16164ee458444ef8b5a1c2c26d81c10a9e15ec38b95af05e23b6483e88b10f9e0c1c08c84ef031251e45a24717869a33ca2d6c70b09b607042a7857b069a0514453835919e6136c38581c10a9e05142bd86eb114e1b4445083590e160d342368ce083830d3c1a6905f028a05b4aa4857b027e34f436181c10dd6215c43788b10b5a1c5c4e596ab28f2338428a8cf29397313446ac1c315dd16b60a28d3d0d860d3c1a6905f03821bac0b695490af604fc42b886f1162272c46a8c4d0b5a1454a3c8c5893972c7caef851528f22c6a46ac34f069a0514aa4813f1a7a07040b6857b0a92215c46a86c30dd621bc45895b70da21c24a3c94410d0a145465d98531a1523563758cbd05e2235468c4857869e0d344e585650ad22c3c42b8d19a8f23462587d479190d215e76c88569397272c57d8b0f163e3b66ad792d72fc5272e4e594790b3d272e45e8857a8f2645a0e0c34d2a9204fc82f81c110ae2d942b09479169d215e2b2856928f236ea0e0c34d2a9204fc290905f0382315467b94792399070669e86c3069a55242d1817f020a152409f857b02da14841a7905f028a1bbc44f92ab1db2319c6859821055e272c6998b290d8621bc42b94791e7a35047fa85b9207a06740e0919c9db30d3482f8ed9194a3d0e0e18b049e0b179480d4ed98dde05141a6905f1a7a1b0c44f92ab02da60841a982f12a92168c4b0813f09b61434a3c8ed916ca2d3c28a92292d053b6646a91e09a7b0d34290834f20be3b645ba8df1038634f276cc34d2a9204fc2bd816d0a420d3c0a282671db11c5e1ac86eb113e1c5c95586a52fb93b66a3c86eb2c5202f44378873113e22c490d92ab1a9233d460781c3162935266a483591b4748acbee4d499e5e48bc6324d0396ea32dc6818dcf1a871bbc4564d3fa8b60a5a687c5630ad62d82678c0e5014116b6aef856515de16b45784521a33e0d3c37f852095331b1c43798970ac22bea4f2c6bd13c922b62b4812929d5167ec8a85690ac22c7a290d76d087f43940a4c149038e06f459241499a5e06ec5b04145869e1bfc0a295490b1e052421f86e30a42344c6ca81c3167910fe0a495490b1e15ec1a6905f2dd2051426d834f153210fc2cf91890ec6368c67888ad1a1a145468748ad8c5e1b6c44691b3115a56bc9274cf1999e145466948ad988e56bc641459fa312167c4568d0d03862cd22cfcd0f0b3e334a456c62f115a3dfc92f443f8e0a1c2421f97cb0ba65d52460c7092a55167e92e907d249d10fe54c81492a92167c2c796e9028a136c21f84c729b203ec07f870504ce14341f2920d19e2058cc4588c1178933c609c9205153a057c76c443f8292136c28683e509b614340a484db0e161c141ee8cf1087e10b2460c29729ca244221fc14907ba019c54c81452a92168c2cf858f069a417cb7484db0e165fdc1a78705268a34fcbec97610bc2279401a832702c2484c03d8549118210fc12b82969a7f01e40279205064e3d0c54e4cf1afee50647c9842c95331c141a7834d2a92168c93b84db19e22a64c2d4d11a10e4204824889b1e092a6609f896115320c9c0b195890a1933c6382834d2a92168c93b84db0e165fdc384985b088625840bf9135005e008c14480a50cd24efc662ca930639148626d84430a42143254cc96113c92a3e6f685171b9514863858709083611ba21fc70904fe475c334414989b60524286870b069e0d34b749549087e4a54a408a8f0c3618bc2bd858f0a420bbc37f976d20be0514c2d98d304962a64456918924d2492254ccd0518d235646628d971b12144c6a44a8f89b6) (q (ReplayFast.packedGroup 6 0xa4425a88a898cb0d341a7873f15260a5ca2d831c989b16542bd8145069a1c245ce84b5237622a4a0f868511665e7c67c4b9d8d2a0a425b7c5d32b9e35f4ad887e6950314347a684df2b6207a253dc031004204f253cc34f064e05ba519c6bd2c810a5666a867119f10a4612b94ba8513193c488416f8e161bfc6e095cf0dfe1c2c5b78017069a05140c183ad027228cc3d88fff173a3b942e4805b01160d3451987b1027206fc0dd818b14f22a0453d80030a3205bcc1a8289052a0a44814901d201e408481383a303b2012c11d94a8973b04e41a6814503061ec47ff8b9d009a062c0014b9d8e161bfc2e480ff24e528ce5198b0b0a3a2c525b7c34d069e1c2c1c895cf16372c6c17e8b588ec3006401180630ec12d660b28169163b013c09e4b1b862e0c64164945f07050eb6ae783ac962f0d7caf24b0fa3023d3254cc34f18c50eb61d6877694c71a54a0f49bda8ae08243004877883617e21d6c017028a0d341a7857b0b32060c1d68d25027221dc65d8c5916362a1446ac1711173047c0aa8fec90ef2c9465f84cf0ab6298a42bc17115310eb62cb834f1a760d3c0a28d25069e0eb42af855b16350eb642b86ff2eda15ec1a78877099a1ac4267850d1a3e2c6c0b887c306a62c3c29b842f069e26f437f976d1a3e215c1a685990b2e13f445c857b0e12235419a87e1116e56dc34286690cca507c12b83ad23764fca46ac42f0b2a165c125866911aa4ef2587c34f18b21bfcbb68d1f10ae22e40a285950af61c2442488470fc222d4a2195b704961a14c698669306a22a4140948090ef215c37f976d2c5205141a6859719de15ec1a78709161e347c62c8b1b0da20bc40b88535108a212442388770fc222d42e594432b6e092c3428666961f215c1a7857b164a298e631817114c52a7e2af8171099e2a66bac922e950705c43e14a638a6a04a4a358844929305c42af87c291ab19ac33486bd05960c7245cc6ff0e161722454d1d5075e14323d7c8a918ca349c79785ac89fb019403380d50a1a0e0c83840178dfe1c2c00b85c885bb424c1959114855f1434bf782c92bf50a2e1a691bc802f0b7413f834d028a13f41c88183002e4234145834f0e16099c827907f03b2052ca2f92df0336426c0a382af0ee64a8c1284761827a059a16ec34d028a13f41c88183002e413c849814b0b560d3c13390970f5e1d8445c8f0d01da4bfc46a81a7028e0b743bc48d5a12e426c1889085046a2e744448b8c9173052c0b0900701e2041c41647af85520a9c84d831121091d861a6814509fa0e440c18017209e1c2c37f82670ec23c340b085c32bae401ca15909b1f7660d48f588a68ec30d340a283910306005c82790930ec2426c188889b21091d861a681450722060caeb80178dfe1c2c00b85c2850b106c93341a1a3d210bc33540179172005c7ec84fd002e1bfc46a8168802f16ac27e85990b2e22e400b814b069a0d3c133819901d606847d5927b0ee61de43ba91fb2546494c3c8874f03a20a147e7827f05163f2c7e181d92606093c7e48fdd057a0e0a142c761070e3f0c7ee828506223f2c7e482352669068627e801700d216ac2cc859502c603ac0cc805b2b9e052c0a286ff0e12099c048983505120a5414886191da203ec7c38023020a037c15187af0342298c164976d2b862524c4f9145150642e482a936b21612a0e05a94e320d9298e02d808b20d245ec88f90d922e649ec1d181d9007a4e6a3d7c08b222a432c8a0913b20c20764790927a834303ac0cc838703a24bfc3c8939520a9005e45c84fd029616ac00b8a63034247ec93d87ae94c713f445c814b0f221dd493d86ff1dfa23547d541a18b5613f445c8017029606843d7c199031207340788fab052241820d0c7af023222e42cb859909fa052c2d586ff0342058c53188d502da0d341a78267119607340788fcf04fe3f2c12792df1fb9298e0d0811902da052c2d58a63119607340788fcf04fe0a2c7e581d91f85298e08c81630dfe23569a28f871c51005e0a5814511aa49ec3ba91fb0f22005c53181611dae0a2414a8f3f03b23c7a531c00305120a5480f81d92021005e53188d50342042c02e808b0296005c0b08a8301e2073200bced7306a0a547bc8f1f002e3da2541c08b02da232cc1a8295207a404400b903694c7298c0b080030522408a531ced705223d2a45cc4fd029616ac13388b9031606644d3940f0f22010401c877524f623567fa81611df922e60a59065114349ec3ba87eb8f22269a3b5c0e329fd13f6ae784fc85370a6c54f812914d113f61a681450eee16640c1813909fa1c3c3f5834f0e161bfc384876b0706516c16685c9119660d4334476b8eee16642ca87eb0e161bfc3b585c88f6322848e28a628ed70d340a2818302721c244658091306a0a2414a829101f61ec406f876b059619a2453d04f214e424c855814d11711dae3b58189209e426c846907f212642140a6822f27f11dae80390312022407c8119019045e1daa3d8c13900c6019448087b09143047c0908c4889fb1c2c37f85c311421fac0a2834d069e16642cb8183114e235455881712b9e04e427e900691ab06ec08f8d2902e2293480348a7869a165c3f5834f198606ec54148a18fd60d3c3bb859718ce06ec53a47eb869a0d3c38587eb1142517c58248a18dfe1c2c52685c915de2bc451885c32b7a) (ReplayFast.packedGroup 6 0xbc43618017028a099c0bc8581121e2d941ac86d120fa51742c288ab2462066444788990fb614bc3fb832f03b64b6415280f1170116061458145002e05e43f78b7282f30bc4483890b16a22d6c1ac907d28ba160491881b90392223c44c810902f21f6c3fb927f065e62b496c46378c6e04a439e814516ad1cf631b8129025604743cf8145002e1c2c08c85052d8a0a2c17886ef0dae133c45a86df2b4e571c44781f30fb620bcb0a8f070bce26bc1da83bb0e7a26f481d85d103d10e7e37f86910e3e0e7cc69473d8dbe07cc44786c304ce1b4c44385cb03b607a448987390e7926f63f38b66935f1f9c63648b59662190456c47ef8afe41f231bc70b023214145a581c30e160464282828b002e051431b87ef1b5605c45a247ef802e1c2c08c85051a9e1e7c0a296c505160bc4377812916a21f0c36f95c7111e20bc78395a703e6179c3f38b5c8f87190456a4637802e1c2c08c86370a0a353c3cf81452d8a052c14586ff0e1248c43f78353116a04a45a88b65099e1c842bd8535108a486c44892c10dbe48e40f9862f0f863ff245ac28b028a005c31b814b0e16046428296c50f3e353c3f7835324620bc437f8dab1b761c842bd8bcd0c821b7cad3888f03fe1f6c4218db3066a14dc444c24b109b10bc9d647efa462099c44498210fba1f7c3ed88910f12211c3f886df244a0e2411e86a306be03c429a8539033e121c2c5884d10a61d5c3ca9427039a3edc5e6479f8f3e1c2c08c8505002e353c28c80171b6d1e7e38581190a0a1454ba3463782321b5c00b870b0c6e141454b46378c6e071c3f74637916a0a2c17881190e1628dc4d78a3d0a0a18dc3cf85d1145a1904ad381f303d118de31b95a7136b07cc3f349af946e18ec5d695a6916b070c3f7c017156a005c08f8b608fd707fc56a47c3ab8a2d7a145c70b0232141414547838e165c0a30ccb2518c6047c54444fd82e22f2a1d6cc870afe321214dc49d08910a4642488470fc222d46d141918b32142a0b7c51d0a4a2caa0adc15f02b6055476d4017ab9e1c2ca2f801705221bfcbb6816f075a05141a7829b0eee15ec27e92d90c3206240c887831c8e32ca3c1c3591db21f0c64b461986b22dc491b95d511621f3c5808ad9047a4b0227ec7f10fde1f3c3ed91b32b5e35245b881711b6204a464c429b96e632d400b81291b99005e0a2816f0eee15ec2cb801716e6377c2af8171053648bc65a429b8f9a487c29a84cf1b99005e1a7834d05220e443bb859709fa1bfcbb6857b028a060c0b783ad0b561c2c38483590b922c6c14d80170d7e0bf4186850d0c321e0cad889b50836570a3c1c1632066107c94995c28537006c01480cf034604f41c195d51f66247200bc145075a05bc37f82912eda1ddc2bd834f0b2e1c2c1a68017072213f458d85c906b2060c2d5829b0c3257544d78783136a058c4de841d0fd526d60b095b11da226d48358f61213a3f7c0c59264936b0d341a789b4937b0d341a78163206603fc7149349136b4b7c69f47eb829616ac1f78f87085214ac9a281611076000c3f590088f070d3c1a682910722165c27e85950dfe5db40a287050f06195c3278f4d237652845ce49af8e161bfc2e485950e1226bc3c18f4d150207a494981628c331c243178619292626be4de85f88c330bc485183070f9a4aacbf18ddd02e22dc214dc6ff0b2e1c2c1c884fd163617241ac859503061c1401884df1afa143408b878305365db42ec8b6f17310a6e0b0870b0dfe17240c187090c325eb414d46198b561bfc914906b1ec242741f6926503163e1c30c8fde8537516c9df85d907da3e1c8ea8668852305bc1d68017028a1c2c37f82912b9e0a6c4d785c30af6165c4da8a45169e14745ba49b583762ac45558a9f14e926be3bb859711ab26d47958b4f023e324214dc145002e0eb40b782912b9e23540e087770af60d640ad8a41053606240c887c291ab05bc1d68145002e0a44ae7870b0dfe23542bd85c291ab0d6446a89af14e6299c5188a690ad22a0a539c51d03762bda4d7cb03037629ca46ad0a311aa2aa45218aaf0ad205c426798492fc5235685181bb16e10a46ae78290917300a409a4291869a051437f870b002e170c2cc81830b2e05bc09c8291158635b45b988b919690a461a68145002e612c0b783ad11aa26bc09c829114f3323428d8c6e85230a440dd8b4a935f2a9c5388aad14820bc40b89803244e5f7246ac6ff291223545388aad14aa290455d81712411235637f81390e16170c2cc8183309626bc6468daf11aa2d2a4d7c29103762c02148c70b0dfe048c0af81550b92272c76d416f869a2c4c1d6816f0dfe5db41a682908f071c14283841b27fe47e2148c1bb14fd05be1a689af04ce47b453c834f069a0e443bb859709fa1c2c37f85c90b2a05bc0b180ff01be1c2c37f85c901fe0514384825705225f54335983511520a5c7c3934885231c1435e8f4d0bb256220b7d5cf0e0a1c2c37f85c9069e0d341c887770b2e13f453c859502de2dbc0b081450e1229ec148802f09be35f417e94190a1a17641f684b923761e0c30c825718ca19a2148c70b069a1ddc2cb816f14f21c1437f85c9069e0e4427e859516de340453d8161028a1c2409e8ed12b62007c14886bd1e9a176463283ed097246ec3c182570cd10a462ca857b028a1c2462682910d0a2e6445942918cca))) (q (ReplayFast.packedGroup 6 0x5d2a199c70b0e124f5ca08862f085e5c5caf2432584320a2c17886ef0236005c0a2834f0dfe0c946958b5d1ba2157c0b8922f23e21f343ea921f25561e2419897e3032a0d4c6f387210af614d429b84cf08aa36cc9dc8d92864b005c1a78d2f064a19c437a821905160bc408d8017028a099c91787d30f9a1f543eb87a725561e2444c968906662d7c6e981712ef22f7c0dd8331032a07fc1c3888b04910cce10c811b051648bc3e692ab002e05145b0833302e23752199c2f12fc60e7c6f7432584320a2c17886ef0236005c0a283252cae5b1426995e506be157c2ae8ffa864b18f48f896c527725dca15cc6c320710a2e1a6801719e60d342cf81450236086400b8ce705160ae428a8ce085730d34b2881c316150a2e2cf8145069a005c673821902360d3cb498cba849b19c466a4219802e328458081c3153106e62bd98a08257145448241278d22507a08dc01702560d3c08d898712ea070c47a411b8f06005c095834f0236049c0dc81bd038629920dcc34f2c3a2bc208dc34d028a046c15c80170dae1e0c0958c692dee0d3c14581190e161bfc384814b02c609347148ed315e223cc57b8af315f623bc5648641235e06e40e487ef111e2264582882f06663c1c0848049076a0eec0968af50ed2504423c8733085e129410c83248573061408a803108ad093662d852f192508662bd857d0e421c7442e83530d0a0b4c12682190571046e3c181190236018c0b1890082370eb400b812b0f06046c093834f18b2071c53343ad802e04ac3c1811b024e0d3c1d68a65038628c21d6c12b002e1e0c08d8127069e04840e38af0824f321c16f8a6a82371e0c00b814502565bdc1a7828b0dfe099c08d83ad024e5e146438afb172a13a40b8863704fe327c46083e52922143c36d857b0d4a14d4910839e8c6f223c44a87db108621ac29a857b0a1e1c8438e83cf07ca0d4c3428c9f06621b4c31c85818d5e18421d6cc930a2a3212093c1270a2a316457b8c9106b20eb44a4412798ba261457d8b95130232940b88359129215ec2c385850a1e0f9464f8639114a4b0c344888f037e4ae4418411b8f060d3c00b812b051605141a68127190e317457d8c9302e2046c92d835920fa51748da857b111e2264342850b0fb6210c3fb84df28ee50ec96c8185056210bc16788a6824f04ac0a2834f024e16041a78145051604ac3c186370cba2bc463381712c763e1232ec28b02561fbc7a14637990a31643f78c90824f1e0c095834f0c6e049c62c81c315ed18de0a2812b069e160662d852f83862be2093c1190296005c0a2812b2dee0a2c37f87090236049c36f8333111e042441781631e0e01240968769100a1dc493d90770842107c83a8d6920e5049e0958ac9292218e44608afe82375d9c00b814502565bdc145834d0dfe1c24093811b02e20ccc31794912fce2304be5852f198a1c7a297c14b07de0dfc1c080df0306038403d904f2dce3c32199c4cf0dbe223c3ed88430a6a50ec2bd842f0e4247a41a98333049619aa22bcff30306036c0d78511035a48a41f64357aec200d42f094cc834318ec3388862825704643858505069e04ac68e81a1136a0d3c0a2812b0252005c79b81a10bc65bcc14586d725821f5c44c86df244a22d4369852f16450686095828b002e0d3c0d084e51e6e04a468d8acd0c7a07fca2441a18f060d3c68e812b82560464385850502522f4c0a2801702320a2c31b870b0a0a04ac09483571b6e36bc0a280170e1206840ff8dbe83434b043eb88990342133435187630db618f431c8dbc83434b043e6921f02e258d412596c510f214e42bd81a086af04ac094870b023218dc282828b0fce07cc96087d71132070c00b8bcd118236d413fc6d30c721b6a0bcc6472b8904ae38581190a0a2d2c00b8b61069a05140bc86ff08ae0d4cc5781830a2a0a2c36b812b04fd0b7686a912f045e43fa13fc353069e0c9c8a7909704fe0cac88d412b95b218dc0bc85150246115c16e86ff06a61c7cc57872102560474145811906ae18e40d185a502c6018c03d80df0d362db21abc4cf0dfe0d4c390857b06ae0d5428a856105e21b7cad3888f112a225c0e481f5070e1f6c41788430f4e216c0b196151e0e14cc2dc8069074611f4123805f24dd0b761a681450dfe0d4cc5781830e42169438f828b023224344848a3b070e058c03d889301be0b1c16e445795b205145ab85150ac2139431b828b05e21b5c22b95a70c7a18e45b6852f8e1254ac81d4457899e04ac28a856102f218dc1f7828b0d86099c0ff852f0b0208f4c6283890fe21fd4417884310b63c1c29985b908ae465433b88008b03133c28a85610dde1b7cae3888f112e20bc421885b1e0e14cc2dc845708fa55ea297c6ff0af61c7439081f30a2a139408c86d7028a0d341a78381030614bcaaa8327212e14c48b1865d03d114be37f857b0e4207cc28a87090a16143c8f484dd07ca14bc36f88990b661fdc0b2816307120c448e8822f221914be31786390bf62d9a0bcc119002e1c2c0bc85050a5e2d9428a8b4e8a5f04643858505051605141ac852f0a2a1d1c56885810afe2d0a2c0c3592b5e575445b87f7047a4b62297c6d105160d6400b81190e16141431b82f10d861c245a284e915aa3f445ae852f258618e44608b5e8a5f1bbc447888d0fb6221c8d9832f03b7092c46141798516) (q (ReplayFast.packedGroup 6 0x2fba423c3231c520584611889d187e524c7fe884730b122766118a63187e211e28c8c108fd31bec7148a648f6b3f8ca15906e8f4341e47f5942b208914d62db91a88507126479a41d38d6e1c345db86b70e1a0a0c311871f0a0a5d4435f84cd06520d0c0b685c70b86074c29a8837050619ec32d93992d32524c8d187b50f421fa461690d91226432a3f4d17f130a450c02e87e88f4316c439ecded2ca636da29ac5c30cde14d433d865b2732227434d873d185a31a229ac5c304ce3b3453193992d3231a46ac869b1daa1bac6f2895717c5074e2e1850514ce0a0c33796710cf64e64b4c81d310de221444788470a6a1e82533c6eb1ab23ae20e9cd6b03a51e86a498a672a9229ac20587a11ac262d46ae4a6b9baa534c8c84a67a07e44e48f1430f94ce0c3cbfc4a698136000a533c6210c461c043338e290e0a1ae4380811706220074311831f14ce1ef41a1941f245a142a533c7050e0229964a481efa59e0a8208bce2902c2188c4a482252ea2018c04080c30192031c06580ff01fa299c26f83110a165d8418f83232452045cbfc87010df21c0cc7d82a10e3e11e42d4912302fa07bc53280471d3e3aec4898e8c94cf02040618063045200d2532ce371c82000c71f989d1c6528c600b82a0929301440ef894901020324a6d8a31044a64ba531d0771fd250ac8204a3183be01444a4808101863c440318a30948b1d5ca044a3b8112023c7dc45458a8a126c1d74a3798820b5469d4a318a1a3d3435f89ae9293252402881df04222a4ca729832945b0b5461f49bd89b2140a4c3c3a1130d26bebae97f29293077c02892791291261e030848d253d04c60988500879713c402483ca930b16c42d9907493031c9cc02497589c625d24bec76309ba59524bac4e10069258628a8bd29293077cc9742818d060a02489c3871a6a5e6c69c490dafde1432484c16122d1241e028821091eb4fa406e84e882230444ad848c18ba6298c5d948b7ab6217fa24ec143093a513245ac055042122ae2b196de914f600c6df489399f234d4ad78df8910f19c4685487983ba0ab412848638cfa178412d86669097066c0cc904a871f0e3cbd64837869a09749a148318d9215a409495ee9003192c37347f583020d223f7cd0f167a15946ca4225883e5cf430f8033044a032411647c3812a584219dc1ad067625823d7c0c701b6132208dc5cd03fe046a3cfc8592ea6518a3c1c6cf27911d561a583408e8f2c3c8f4473da35a3fa4b9b8c3316ca026c6cc471780c6013cc61469b8b625cda0e9d045235646647f591a90b6e11640e94677ad662e6c32ec1fd03fe300231bc2c3148204a4538459f89064c622c5cdcf0a2e37c2297d1fd24f501b601d80eb02b201b2274c1010991132e7d793333079115e963824888ab0974c1943ad8ce60b540fe84ca86670ccc6ce8675186d0cce339867118350a2e3398671183108666388ccd1aea2ef40f8c1ff285e18d4b8041458b26574a08dc6350bd9026612d85e103e1005e04c833316e2005c04c81450666046c10c834d075a33d4b7c870b051611b46dc428b9bae05c437f84e530061f3490f92ab05150cce08d833303861bfcbb6811b0666071c52043ad8386046a199c145002e1c2c1a6846d2d8a046c10c82671baa1c2c2368cf316c20ccc37f976d03762a82199c171099e04a4c0181b50f9a1f5490f92ab0f1220d4a1d85352fc63edc27d848708a60114678858b10961d5208dc017069e34bc08d8145069e349208dc70b069e046c1a78219069a0ccc65f8b2502e2600c2d897450f990cce133834f069a051404c821909ca1bfc199814b2eda1ebc6074333866620dc3eb9643245e2c1c0de8a76866725f48ec890486631bb43778c4a85176084bf181c306a637c46eb8c6b2e95046e2368d1c8133005c1a7811b04320a2c04c833306622c7c22a8acc86630ccc04c82190516046c198851f075a4eaa22ad515235d0eb6320834f175d0cc619980990516086408d8017028a0d3c6918171066219045d543319a465bcc1f786d70e160eb422a82f10dfe48bc22b87cd0d46487c9558535305e0cc222bd235245d11562368d04875b58ac699439f8e2e223a199c21905160bc408d8017028a1bfc384922f0f9a487c955833303860e7cb1595e50d461b4c1af855f02e20cc4a2185350a720d4c125857b085e1c849dd8dea873f026419981c3002e19045f043338432046c145922f0fae226404c8017028a167cb628333235e5a4c56843338f862d1428c86de81331c2c236811b043202641998145002e5b14b4990c68667026410c811b002e05141a796f32d26167c68e432582ca2d6401784df021e1d8cbe34099802e0d3c19280991a0e0d3c00b828b0432046c4608d2d0da60bc41a795e50c722eaa04cc325002e0864145811b028a48bc3eb889901320ccc0b88d5b1182374c13f8bd68667086408d828b245e1f5c44c8325002e2cb44608b5f04fe2b5204cc21902360a2c91787cd2556487c1788017028a1c2c37f83312fc60d4c199809916ca11b439096c5168a15eca614333802e05146ea40998432046c145922f0f9a4aac178833106a65f8c3ea8789243e0c9437780170e161bfc2af91f1032a0264236833308aa50ec29b97491b750cce10c811b051648bc3e692ab05e20cc41a997e3243e005c38586ff08da0ccc6c0924f099e) (ReplayFast.packedGroup 6 0x213c336864d002a1ea45da80d5099e332c6bc8d731ade21f436985cd21424484196885e8cdb157400a87a901aa198c427864d002a1ea45da80d5099e35e46b98d6f10fa17343698ea710be10c617786c085070a0c218860d00cd10c61418d470c1a10c46af460d8bb21a4433644318aba1ea45da80d5002a19346b7884f0e1e035426783c3224220b4850918d086222fc195832d22ea1c6c336919b0b96177c158885f2302462c306868f30e922fe6668cc90da629942cb8cc6913b1a44b8f8126909f355c6a986d313411a3eb65868e909703544d0428384962cc46a38d5f0f5215ac665828318dd20b68cc918d0a6242823d4c6711add1d8612e96ed0285140e67e85028b5b02bc02a87e687270e4c19e985a872719ec22180c10cd217649d3438ba8c61aec1c540d58dd603546bd438b8ae2110c06094070aa1035649e80d485131b040f4c01926b505e62c994a2826f15c49b640d58dda357a069c6910e39031633e870c816b19fc8f240678ca23992032c6ed2395018e07680b480b3176433e97fb0cd9006600c805903d20c847164059919e0062013c3a1078d006600c893e804b457487f860f22dd006602c8019004a0c7c0f4401991be2644013806500c6274400c8557140a27ac28b81232d2626c42d689fc80cb009caee95a500cd018e0f480650511009644e80270032155c50289d10ec2232446988e50a2a5a6c45f401993a20062011c22f1c1d0066a5b802703d203540628065004600640698137120205e4ad2872906de009418e80630d720e4c33e82e882f307a4ac595a481a707a4032831f2bf656b2033c0672d21009600c802501a6082a06bc67d0ccd018e032806314d6035c770822f1dc5035e118823b2029009e013891881a707a41a78019004a508c4944027931a07a418f88df004e26340f4831f01ae0064011813500c605e40698fef02a63b7a0bcd47111e1034e00c81e9063e008c09a80c500ca018c069817901561a0c9008e09046238d20bcc01903d20c7c011813501a619f40bc428985f2074e1b2831c82f307a41a7806524020a8435c92e481a7034c062806500c6008c00c98a50aea02ac001989304623fc206bc019131a07a418f8023026a009c012942304221a04a3892010aae237c51189eb13221474b4d402781aa0314032806305d242948c290a5004e288c032806301aa031417489110c5e259c50696211321009e032806301aa031417490a5122218bc0e98019015207a439785ab07de00943668179004e1c34aa6981f07160994425828901ae25aa144c1e9070a018c42787a9051203ac41681d1000a4aca06bc1e91296258c4a7831f0da60bc4462811f2bc9009e06a81e901ae034c0138023004a15b4c52857508925a8413293ac94d70194031900b1dbe08d480641d381aa031417480250032082c5358709015207a4397839914ea0c7c0f480d300ca018c0118019026a0d94001817f1fe23ec411881d294eb0464aa99471120129ae0328063003200948c29383138928a680a8ee30462403250cc5790e190a2603187a902a6213a0f4c1e914ee24fc0318a191e3e0a24ace8f4a9433286449f82352b3a28a250cca7720ba28620f4c02500b200641088a6b03d229d44c64a7780b229ac50c81e9131a018c0128a8114ee056a540d59d143224fc03280631dea057c0aa8ef1045e3bca53bd43114eb192c1934a29943224fc0328a2902ae432c11890f094530194829823120b128660f488de938f192cc254847a4ea1d2485643d98a5a11221d5c08f011641320f4c1e9127d0a260328063047608bc79841e9804a00644c681e90422211c19180d5018a019403182eb051107a64c683231446211c50c893f00c609fc44787cf132207a40f983ab061507a649f89c707b20b544b38a2903d10f664e38a6b132224fc13f888f0f9e18bc0318a7507b129ae535805894531aecad64847931a29dc191806700ca288c42385d9237228a253bc06506a60c7435f95ac94eb019417786a52fc929ce376980894d7019c031842894cf17341cd4a658ce23ca24cbc6710b9a47ca4c6c06700ca2616afd850c913b052c03180230032274409d8ef6908f019c03285d90d2218b2303c6070d76518a3f4c263068d0cfe360833f31111ed6332866b058e62223d0cf8f060e1aac358947e8bf7175c0ef85fa8e2f005c97a4391809e0202187cc2d17f5074e0e9898c850705c468541d3831e06247d6407d845201f43108949044a5d4414181d30dce0a5e4898e9a850701f40b241ef831e3f6a0e9c04f0e2e030c04041178e5e170a03ec30f062205840a5831f0646045c714862312920894ba892cf12260a5c03e8a6328ea141c3d094a70f69045e187811700ee38a431181d30e121c2ca0f849905063e6423c83910f5d074e191831f061e045c18880771c5205844a482252ea2074c38387e903de211a3d0c00301121e8481990471fee123c15b80e5251d211e489947511391fa631186fd0e3e1c1c35f975104ce1ef41a1941f0a8210bc141891328ea112c2ba898483a70c8c18f83111c5205840a5862312920894ba8850503a61bec3f4941f0506112c4cb8846930b26148848c9514ca070c64e4997922626144cb8be517dd29964cd81fb03fa317a4cbcbe5172e58845f34985a026415ca148fc49227244cbcf8d6f0c822f9a489cd79132e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c2ae8b3a9927157c6c747158da21c52647c6cd0cfe3bb2645d3e10b2e3dc449f4c878ad2159c59e46a98d5213d2638c5250a322a8a0bcc6bb0b2642f40bc4c6db0664eb434b84489837539460d4bad975a564231ccbd30c723712635c2e3069e0e62634d72f172d319626f97f498bb1684a0944f98df613e262dc68124013136a94977b1b6d17f6a5a85fc981f2efc2b58ad09803159c5674961980225845f04c018c722f5e6f485151b8910ae5eb842a97c72f8c60086391bd22db46568f7f1b8930066078c009897246418c4c1b845a0af414c4c198da637f2600cc0117a5303e60786391b8a15846f44c0f97c215845e94c0197c22e5cb4e8ad897f7032406e84c68e7b147c39e4be3885619e42e8862f0bf106462698190979b11b42b78bcd0a152f7e366914a97b306c42d44223a9ca088a5ebc62f1f2d2f360d892cc977308b454991c8976f0ddc18d4bb5ad2e0a723a3c5d50e8d27ae1c089ea975b25242144103815e040a559cab30a2a2a8a5cec2f917392eae2b6870c973b3c0c18e4b6fa9ca536c14c4b678ad6360a5afd7bd17b12d66bf7988e968b05940b4804f2cd518ae26a856f0c552cb635d854c9647031c06585a8963f1b3c26a86c096371b3c26c8962961f153438186c0960f493c6414af386fe037a56ac05305410dd61ba837701bd2abe2bb84ff0aee135c88b4981853222d414e46418c8218ec5f544f98e0e1722215c6d7173210ac31e86d712260f9427c89cf17a513e6215863d13021b5c4898ad517e21b445578a550a3a13e4a4946258a1e3d3426d97ef2bce18924c0c6d7122610ac31e8ad917c22a0c5798bd28b3b26042ce44f982464894b3a9511111e179435884f895f75504251907a95e73dfca494a978dde5b4a215c6d717321b5c4898a9707ca10ac56a8ab1157637e46ec86d116d258e44e78dbe95ab0f942cb850e9563163cb484aaf922610ae0d1862f0ec60f9435d850f0c5216642ca822b01be21f403d842a955719d464548578abe215a2cec7270b3a2a8643e85c884670d941194a9f8ad2156c5a94a99a582525c96c47a986de1ea254bc6d712262a0436b8b9915070f944e74a819b7e2a0c5408de2950764342b48b5c95031b5c53bc5152075263626e898c83530aac0d44a758ab6133cbbb922e94d715d42e4439d8e5e0e72532c6930d2a037a3e3c6c529ed1c8e1b5834b2a8241ecc6694948b3b16742e140678b9a1b4c0334219823251d2033c6c31ccd01660338059290635bc5988a9518de1c8c08f832106de41eca9797230f8e18bc665834f1822080c71085cd0431016602c8a65166215942af8d67141a357a532c0671af235bc39186c501aa41ec34892c91ae51ea618f87c68e47019c391834f00ce1ca402c866f0f061ea2033c0672181288e17895e4941b15cc39385930b8520b6b8e871e8f531ea44168d44940b169406f49fd93fa2814227844d1fa528168a984591fa927f67eb916108a645524f5c59d0e4126061bf89808507110c141485fa6aa0a62033d52300b30164033885f06425c8a42fc85f1aa926f64898eba803300644de47c380321f0a4bac01912e926be00c89ae82630064098497d803225f21abc01906ad274600c8f569363006478a468b80321a2a4c8c019263d263600c978a92d70064948473f80321cfa4b3c0193225258e00c97c0929f0064a2b494b803262624a0c0192e690b8e00c82e2927f0064c00492980325f621b3c01906cd12d600c84b492330064bb0490180325992478c0192e4d239600c972c9013006440448df803252ca469c0192981233e00c93be919300649e048c580324d0206fc01901bd21f600c91ba806b006401a44d980321362033cd551a12217c392887d1ace071c033484f869a213a45fc57528bd22762ef975c90fb016442f87252f29217e6bc885f2ac2016242fcb311ace3dfc637484f84ba5c2a416c6711a8d1c8e3398c1080b324f402c468f8b425502306c5670786299435086a32a363be21d8c51d10590cb62ad84cf024642ccb64414f8a0e6222032c5d92ff901666aa814f00ca01646b7948319960cb460886730e4a2a5463782f10246080c37183090c5e1f3471092ab0b9617346b9867b0d222502196c6cb069e1a0c7768b311ace06f4a418a94829f053c03242838cf6049a0a7c7251a122cc40dd8067aeda2a52032cd551abe35bc6658065122635e463782f100ce594c36f95a7111e179c0a74067943a57940948b3080cb244c2ad84cf176a01646b78ccb0cf6035437b87e100ce0cb46ba85d9024e1a44333842f049601942bd872306a60a0c197432d8ab6133c5da80d504320cb4b2995c6865b006433d87270aea42ec38f871d06fe0e042bd84b52eb6019210cc6911ae5019e301806704310a0e1788c7080cf156c06a92c880b3016419680670d9662c42ec8547035e52ac360405985061adc196872507621a3cc588691024e227430680590cfa611c90c484b82e2026c7d6468f80ce0cb619686570d1d20b676e964c8d1f53ec7ce91d517710cb66a380150f520cb46a68d571aa61b4c2ae884a8cdb05c404d819487630ebc2a293d8865b159c00a87a9176a35bc1e180d531c635ca141c28323aa0cb4b9884490762019c36586c10d2218b418989de865b351c14191d5065a195ca7d464d869e0e72196c2831abe00543d480d50aba) (ReplayFast.packedGroup 6 0x4b0c60c4f6b863e0c92396d23f06365fbc396850c9ed34d9c45b4d7582ca35d40b449cd863e2732780c2fb1e013d9e269850505ca5fd27b0cc1b06393d5e18f8166844f089c0084f498e5e0dbc57d89eb18d52e6e76a8b9a9e873ce464b8a7318fd3cfeb9d8c8c9e7b571c79ccbfd0cea31fa79bc1292a0e584c36c4c49a9de312279ac0fd05413cbe34082a09e5732344828c9694b7296c08f8bf688c315ac23046a98d5221ba55cc51515713ca6a72822710bd3c8630d91d51fcd3c1e561851d1b993bf62b58acc97571cbc5d54b838a323c1a145c28b17052dee36886eb258626844478b832da619c45bd4b83970619d45e14ecf9dfa301a213c87f084e0162516ca2d17dd35ae6c78d6b1d9e5e3278fc69130653c5e9b1921105393c565fd93e89e235204abb866897bb46c42854ad795ae294c0de8bdc945b28b469c4f0d8d321a5c06f40ad80aa02b2782c5232f993c0e6c3867518453bf633a8cd4978b2f145f343718e520dc4c024a7d8a3a29f26d0cda10ce237ca5fac335111250ea0bcc4d502f22fd277cc6711b0d3bde4808470932f0f0c4cb4bc58ce22f1277acb850cea2f126d8d10f21d65b341179387228d1a9e36d89a1111e1bb435386ef1b62218466d843519a1399e76c8c3e93a7274ca644d6b9cce378a6a2cf491ad63512779c25d2d71371e4428875106a21942f786ad0b9a13ec6e34ee58cd6199434c94c89b1330946c4809b16993b867da900300053b6e0c181ad035e1c8276cc6751b4937c66648053095d36566f186711b2930764ba8df0964f30745934ed78d4236ea769c4a3176534c669885690abe307a767ce670ce614546114d9f99f219cc6034d3195c2156c5714b63981a19cc69a4a8b9a622a2c0e38b62964f367c33a8c3895172a2c6988b26887710ec2218bb29d73029c01a4d8f9b1e30fa55bcab71485399e3398c309c8f1a7c78b4e379bca37da2edc5df0bb63672710c6a1248935c606480cb0d39358e6b198dd1ae1360e6c186710ce6304a6f8c44707650f6e1d483db176537963388da49baf641414c4d83984219d46c14dd38cf64f6c6a586649ba312e433d91e49a6306f40dd8d30956f2adc0e18a8a9b932a743388aba9b7b45f47af83fd22f136362af85651b1936ee36296788f5700c42b784470f5536e630e86669b6b1a5cbbe4ced8dda1bbc6764db394c22ba40de8c309b631bb43778ce89b5b14546e14dab9b9a14546f74da39b2a14546c34d9d88824f6a562c49b0cd12ae628e8ab88ecb1d948ea84228b17162c5624a8f951e2b026ccc4452829364e1458c350cea366a6c0cd8114c1363e3398df69b0319cc55d4d75809e476a6b9c4412759356e3f79446882b026cac944119ab6105420b840b08223d9a69fd7c32342578469f48a38bb2228a4c6c40d1d8d228e451898d006935b6a4095771fcd35ae20483fd226d35862ec94cc9abb3b7c1178ee09ab710546ad840d080a3df26adcf6b0826464a6abc1652af9105620a8d57080e10247c04d579ef6103c8d344778cf615dc23b4d538ae648026a7d0ff02ae416a699d5eb1a6535368b4915908b23f6a008c0110ccd352e16382649a933e040a99076882b465c8c784151ed109be8578fc704de43b26a2cf4507e23d1a6a1c0eb03a134fe8d08f768f0719fc3c14d339a66455a69ec4a71b4934ce7aa83f722b9343ebe28318990b1e94124473daca61cf46aa485590aa1b6a5a8c5630aba15ac5a84c7795c215ac6094c159a1e15ac63b4af995f215ac2ae8ae295f32b7c2af8c1495ef321457c855b15ed32162b4855f190905161bc8144953f2a7c6d6855f168d34b65b481711bb134aebf18189245d34a63388ed49a4f1b6c346c88f112221843464d23812a0244a7a4d219c520a8268fc6ad09f5346e04a8091053d34667148f269a1f2bd42ae8af897eb164c3604b778cfe570cc4f4b3980ae083a59bca07150b070c48d4813ac86204c5424a0596ee266c0fe8bf48c6f18dc1618aa68b4f169c5024b2196722cda543cb212cee2a1c6954ce781c6339a3a3c5d10e8d341e364981c8c1b14543064d0581c63ce2201c69f0805073e07981ce8ec30d343b049eb8e4e27aa681c5d5302928ee0458a3a99ef1b24964433d867a633267ac2a71a951a36362868c99df11f4767473580c21cd22cfc2ab0b3d259e048896699cf01149ef445d87761172201c6f108051cee0ae873a805b067c0164ccd882a6352664c67d320d331e2b898c0839f067c0e747d18dde1f424a0d72b12812c865908a3d038e2d7263bc55f18ed324e1f497b28b271afc2c997048e7b1b5c39e45c5896a1712469c37d06f6234a49fc731315116969e585a5127d0a3637d86ff053102b614680ac96a72d4c2b58c928b931cbc2e44cc58e5e3e1a59cc5591671327664e8af70ace2bd264ec5690ad631d2643cc871939330e56b856b178532f665e8b4b0aca36da65ec5610ad22d8265dd785194132766c3856b169532661f287630d7e5f7c2874c0fad9e360c2ae8dac96cf303c5b38b469783372428a8dea95673e945594b4f97822d3c2b38b40978315a42b58d8a959f5a542b48567163122ae4558bc10aca2b3a607c5690ace2cea600cc0f0ad230020bcc56d02f12ed65da8298956b351c2b58b308c5718aca3c45938b262ad264ad52317e12ad619d95d28a4b149428f8ab496a7)) (q (ReplayFast.packedGroup 6 0xef45ad8b55243a0d6412588a50d0a634a1dec55729090cc62ec896283b748741ac81da865f15ac5654251969e2c2c47f89030da248741ac8743054a0944aea88a501e24a8c247819f0ebd0bde33898b508560ae408c94750ce210ac61383c31daa2f520d4c17904ce2e3421581a905ee0cbc5768fca865f10ac5c6817904ce06a417b867d0ce21f9c3618c2707860ef402c8c8d06621bbc4d086f70d4a1f84a91865d0d22632c125832f06a61c7c2a7c6fd08d90cc6198842b13421b4c5418c5085ef19c45778b27158e155c2b58c1511e623bc58284d525860d6444788992baa22943ed87f70af6123c0cf92d90a9e0b5c169816d0ebe5f74a3b92a305ed2b1e76a8b052b9e070c65241a982f22e3421581a9188a2bb45c68179035210ac6228b8b0dde19c436189a10dee1a943f096e92a46197434898d304960cd45648171172519763698aff0386327a198d6e9066106a6133867108562bbc32e856b11e623bc58292c306b22264aea88a50fee123c0cf81a925b11976338842b173505e6338842b02f262d432e8ac715ca2bb6b6d8a0d18292b9633898b519852b1e3388fcb15ba309c0fe83c317f1197633898b517522c1432e856b15b905e62158b972c422b1c57686cf18aa158c2b58af902f22b9262ac67118d52bb621596210ce22c8461383c316f92b1e21586712c422bb4635856b158d31163388c9d184e0f0c5c84ba98ce261345804b278ce2327476a8b27184d2bbe577984d18a92e361cb87e7171a19c421598b515e23114c26856b0dde319c61389a107860ef43698c5900b22a0c6304b8d97520e5c2158efd0ce22e34635c21905712ea61cb8acf0ce210ac61383c317512eb633883c3184d18f631e8bf7175a3242632c52d23a9312612597b8984f1b0c69386a10d3e53da0d0c51f0ce206841de8e46979b588456f468dad321b0c447868d18912d166a98ca6873b3dac5a28d750b921c2c1ce4bad8ce619c45fb4b9582520ae2576caed164331dc2b3856915bd2bb676a82b9184e04a457642b985721a7c35595e495fb1b2cbae4a6f8bc229ba3d5c4d50f552b5e5a88b20949300c4632469b8cf21a6a2eec5dd1e01259e2ef8d9c89af135c91e48c18ab65e1a19ec4d317990cde19b833c8fdb030c63546478c8e2eb23e4c0f30fd91c8e1d18cee87271c8cb50438b87260e2a34dc0dd118117a62bd869a835703b40d5446581f2259a1cbc42b072e1f9c3618afd069e1f245e2846511562b5c52498f11b0621d44d095c70572219435081190bd213c4a3a8bd294932e5456481bd0f52292256bc7a915ad1f261cb907b15fa1f9c6d198f10f9262d41cb8afd08ca0d3c6d0cca116021ea40de8a708f93354c14a869103fe0bc43e48da09b470e5c57e834f0fce2594b6e98f11b4637c434f95c71bc61ea42918aba9be326843778cf89b4736545b487a9037a37226c1c6ef17451a3636196db111e311c30696db18f20f0c3464b7b96f6378a623d4ef188d354e3388c7e9a53146479b4345868a1c8257ec7e715fa11946c98d29316a34b6b108b849a535b6c5cb8d9319872ff4648c1fd15b92bf61cb87e708ca2bf45f387e71b265b746538cf90fa2300e0fd8c3495fb550483d834b292a5a843d4833d0d9e2acc09c95551c8911964b28397885611941cb8afd171262d45f84b898ce2369a232c3970fce37e21cbcafd0fce0e5c2328b89198632443388c031789330e961888d2366223c42187db0f9e5b7476a8d950cde0a54917811928f2094c69698a7288661549cb4465b1e21192648ced51f8a22aa63dd6990ce2368c59e8f371b0d2f0e6f8947496f72da47bf8dbe872f119452d839715fa1f9c5e18b7b0c6e64625e1c7e716ce1b4437589a11b925aec6df43978e5e2bf4232834f0fce2f0c5c48ecb0af657541a9831f072d2e264538b8916f6300e7e88cd4914f4b0c44787cf16ce3b5414a88a716d12dee5e28b7a97871cbc1194b898ce22deec5a8c011da92c9e1e18c9095fb2bf465a4233863e08ca57ec7e70dae524c57e8465164e31fcb6d8d28964f2c9c52dc6cf14b52c9e64e8d2918fd2bf63f38ca694b719f46a944658fce2bf42328a5b164e10acb1098b517112b762018ed71341296e65a846595fa2b745bd87e708ca10acb838fc91fa22f0c56f8c0305f20d94c8c974f14b52f0e21586711f8911966c9842b2e0e2e14961888f03fe23742324b7b95ba10ac96188910d865ba47a14add95fa1f9c2158fd515ba5c1c7da8b3b8ce2360cc8c812915bd2b767e5842b2586223c37596d317ee2fe456e8671312d2bf63f38df90fce30d421592c3111e1f3c36886eb0d862cec6c98fbb1342330c5e18afc96772cec5bd4bc383f623741854b3ba586223c3e786d10dd62d9c4d08d830cea31ec59d81fb2c952dee5e18bcf0ace2dea7eacc0116f53f4e1e18c8c9f9f0f0c2f84fcbb21e32727e4c8ab16f53f1676a98b52db53eeeb6e886e9f73147c43d4fb5b16a3b5456e856b17ed3ece79b8caa9f63555452e96d3111d3ebe16683989f5708ac31646a98ace14641dd86a889bf137c9664f299e52306a7d2c68530453e6633a8d909f1f134c09846d999aa31fc6958b3c8d531b0c354888f0db21a7cba146a9905e1aa27c0cdaf049659b26a0cd4118cd3df62a286649ef703749204f7984520c724f2c6bb13c93dde4478c198db6) (q (ReplayFast.packedGroup 6 0x272cb944b8da6c63cd40424b8b8cfe47025bec2e518952dee24b869c96d719e45a14b67a1f2122c8804b61885622920eec05f03b90a76a2d92df05392d6e5f382d518692aae16a8aaa96a72d4c26c948a96b312d405291e484b309642ee48b7916e05920eec1dd055a2e021a0d4e52f8a0d025aad7e7006a0824c4f4a0d840e28325a9c6810bae081c2ff44d98d7658b426c4b51939e0f748794b4f8e4e05e227fc57309b213fa584c2fd2c7d2a862b98aa0817b2c2405e4aef89b62bba5a1c5d300212bbe36685d315dd2cee2e996ea8f57077c11144d589aa15bc33c85d3163e1eac2818918966b17643de8db8965f2dac65581291b852cb65cc864f21992c9e1738b268be35a3c2f84b279226195c866439dab9e0e72590c62f1732189448946d997e618d46ff429186b215fc36c817105212c66612812915d52c26b7c94872dc12c1e16a8bfc960b2c149418b84960b07f41018b9695ff1afc27f4ad78ce62e1252bc6cb16b20c6a523cad7148e07fc52b4af982e2608243ad7971bca1b1443a8dc71b960f0c9054af596e2157c6ee43b38bb20fa422083b2932f1b142b3899695e70be4a224aef88861ed2576cda90786373a572cb710ad6369256fcded1a7a35e2567c34d1de5234e5a88ace90eb1b1443a8865291e234c6574ad784065da2396d07b06de1cb2567cd8d15ad234e36288d2940b178c5024ac794ca52ba013d8e7004d2ae64b38441050e095c77b428f8d060a3c0334a819c524d2453ec0ff08f118961f286250ec529be053828094475064ad84a0d8bba0bec0f3809894131afc4d749179da6199247fc441006923be55c97388f3f136c3cf48d390e65bf46dd443b8882324a1efc67b08750f6e1ef83da87c7195c32783e3084922ae3fc89d0914f444ca578263006920b632b8eba8ff300ccb1b47619e0a29f466e46f3841a0e5a315c4430c551b660b88f848d532c042b48c8c8d4f07cc346c67b069a097425780a7014a259c04888f1128259fc4698f0d087a19a232ec24b319513f60f984fc8c7b0dac1a245e78e5e36d464545918ce62ff22acc7f926e113ae05394ec88cb629c7d295368717110c0a187610d760e2a222c4450ab2157c5b044459baa15945ab412b9602325c6468ca1025606247c2439f877e2e0a17bcb4515b9019e03381a90fce366a14ac2ff14dd076e44787cf0fb634aa0d4c1a900ce1f9c14a96dd08ca0bdc1cf82950fce076c2224295835251c408c87e700ce0a54232842b0572467c5a944658fce019c6534295835251c408c95230fce019c5a2842b1b2637e45e1962b19f106a60d487e700ce2a020d4c1a90fce019c5b3842b233e3b5414a84eb2ac24cac2cb955f0e4e1a9c34b97bb1f4e1b4c5048178852b10ac48b8b4716d61aa42cb872702f23e9c59741a983521192145c2f909f906a621587e700ce11140d48d931b7e0a2c0948295114e0bc46fc8a1d2bc913ae76a8dc3172a32aa232c0670fce2dec5a2444580ce1f9c5b4439f872e1f9c0338d34865f005c1a84251873e54f20bcc9eb1e1a1c7438f859b15e505161e184fa80cf05140bc825100ce62d445582f680cf019c63f425180ce05e459e8067072e1f9c68981db838636520d4c7e7168905e6ae7814583525a64033842b0fce0514583817905f20de4a22846482f306a4b4c8067085605e4613832f03b631d463c868d2cd105e60d4842b0fce31ec5a2414583525a64033842b072e1f9c36892c31daa226433987f704a24b0c44787db0f9e05140bc84451a56333c7bf8cd2888b070c63c41dbb16a0ae40948bbe8353019c2158397035232745679621164219f414581db169e11142af85692a4235fa222cb352a425602145c2f90889076e961888f0fb61f3c0ed85691a56333a0edd2c3111a46cc36886f30d862c2459a82f12c56076c27586b28353019c21587e703520a2c17c844508cb364c23285912c420ae40948c128b2318f45c74465979a2bd2222c4af199251a4a22909f08ca00740d68181314a12742c8844516590a2e215828b184e0cbc2f382b90252362c66786ef19ee557c6c245e78d86320c623888f2d12557c63e432f96122bd459a86ef057213c4ae3428b88562cf45a28d8719aa369c50e8129144506a6033842b072e1f9c3688ed5258619cc44c87f70352094617c8251065e13f41458b3b17ed13f6a229233213d0ef6094830b0bce5822197cd0d18ae04a4c8c8ba684a30e5c58c8adf288a427c1a982cf0e8506a621592c3111e1f6c3e78ed50ce6019c1cb81450db205e66868c572cb632e20a2d2c311321fdc44787cf16322c2457a92d9243a3f4496080f1254d019e0bc814500ce1b3c1bc82f909a611b437e870b105905160338179035215ac2ae85672d3205145a141a9835210ac3389621316a019c0bc837905f2309c1e1944516f906a664e867108563f4c613417982f206a42ae856b2dd22d5a0d4cfcb180105e603382f9085606a40bc86711daa09444d086d31ac232c2128c6ed2dd2326a0d4c42b164e10ac3388ed5316a309c1e18bd482f319c417b40678ce206a4c5a806702f215ac2ae8c0111562834569417980ce19c40d498b502f210ac61383c304a20bde2158c6a84a319f45cf86ef19ee2b4449e8bd13196092c27e8d0a80cf06a42158671171a24dc0fc98b502f2099c17b856b0aba159c128832f00ce) (ReplayFast.packedGroup 6 0x112c25a84bb13de2c8ca4090170a0e3e7430b936713a106d63a887cb0e961d5c3a690ef05563c9c02d9185215e3cb49f1935704e2405c229818b05b243ec84181b5021a54ec916848f2201275642e893f8336416a444ce490e191fce3f9960690eb10acaea437386e662ba426cad11722047c52747a195b229540de8be08e2b39346594711b0061f3490f92ab28762224a2146c7afaa2ed232ec6c70f41196671087c68be30c24b4787d50bde162e41a8d1e8aff092c42685388a871b24a77454181d64e3229ecd710109135673284d50a1d0cc66de8331173514ee09485f089ab499c26e850a88eb013485b84b91c5110debbf809e868302349e64331882610048bb42e983163f6a130cb1917fd08ce1068e6d03a710dc5c3417b8696525413182f902f60d040e9417b85f20d94ba78331292a0be441998f106ca0d2c119817b04c21c0437c86cd283e14ec1068a65072e0e64007810108e90986c7885d902f608cc174820d072e001c17c86c104c25a82174c2f906ca3f9c7cb861d063905eeb5082f90bb205ec37c86c104661beca0f826186ca171c18e86230a1d05ee2ec8331292a1b940bd862f1f2e244c130954d0cb25d32130c6e531e205ec3178f972926098410686cf02721b3c0e08e3284c35bec26a417b86960d94b5098f10a7608cc0bd85d9292a098c17c88330dca060405c91b1063a007401886c116361c040e0941f0c3a3922119d49504c263c41b2834b04660ba41cc817b05f2176437c86c12d421cbc217816d0dca14f45b88ac1037a37b229ec4cd0bb20be421594cd088a18dc62686df111e20bc42184f70a7236ba21bc4d519525bec5ff4233a92a62cc32d817b0bb20cc413082f931e25a8406382330df246c436042338196031ca4a866105f220ccb50836506961b943868181046600c42d48449096a0e6400791e484671b3410686cf0196031c0c080b9006211247b896c5046610ac21b8e6f1cd6397c719871111a910de11986cd0d9e442421b86eb25863ec471e44378cee162c7d98dc284671b3410686cf038210da0bdd8b30bb2525417c98f12d420d943728b1f02fa05ec2218661245a152ca7986c1041a1be40338233038204e421bce331c7a19dc26a417b89b65a840bd82f90bb22c7c198949504c220ccc78836506961b942a694f30d821c0437c820d046604e41cc800f118a11d403381c11c663904721800309aa113c5e34331ad420be4198853d0a82150c21b85d9161d10de21b870331e20cc42b7834b0dfa04dc2ab86e50466193c5cc820d0272019c0e090131c9621d426a44378e0663c419883932d42150c2a086fd0e0e0d941a582f90ba653cc5d9932907310cc61a583652d4263c437e853b0e060be44198181236200740188331086d14ee988839889ab2fa46548c3681ab035459843218d0a1c447f3842f0a75035663783211af227542bf8d4700ce1c5426a80d50ce219d46b78c11040e082427f40d589aa31f42bf8ab5064235e406a8ed51af628744d044d598fa0c846bc857f00ce07cc55a86c301aa135426cc6f72d8e268226ac3211af215fc03381f318fa1c543678d4713aa19bc33886751ade304410382090ba6136449f884f199613543608d5f123205c4bf696350cba195249fcd470cea30443388d6f0cde0c846bc8d7b2f5e332c17c864331e20d3449f4715864235e46aa842b064235e42bf806703e604a418587d711323dfc6b392c31af6287436d457f864235e42bf8d6f277235540948f7f1ace15d463e945f1af64b0c44787cf0e2a0c2a63ec321085635e263dc1192b752eeeb2c922e952b640c26c923c8e2b07cc5bb46078ba6605c366834d07160974a2681431ae6250447898f328d228448d883308aff0c846bc80d50bc601642158d7b25865884447888d182231e48d98d550afe359c54a8715246e1a142bd8a5b0c0e34240ed8ccb069a0be47799470952b035419085e300b235e46bd842b2586223c63c8d552c4230441a98a5b15e631f22bfc3210bc601646bc8d7b08564b0c44691b32c4230442bf835315e62eea2bfc3211af21c5491b86850af615fc3038d5e86431b941908d67191631ec54a4c8b96620c846b394830386342263ecd0906b2332a63dc1c71a110c867168c7b0642342263dd5cb152a06ec5984bbb99963f445dd4c79905e1f3cc4b83bd8ad20ef263bc1f3072d31d6215970698d72d6c69a4c678d7e3de2630cc2b05aa2f6a62fc34d04ba4f12477c209040e00d22c5c8ef0b153166478834880eb03ac03a42a7854e08bcafa43c987e21d643ff929d07424ddc1e486031e450fee37d83fa98af18bc3734a0583ae33d411798ea933728144cd8c5f03f6302a62ac50d0a1e136c5914c51853e0a8415dc2bb2989308661096b519113126048809708e9311e2158adc988b141c8fc4c2788224fcc69f4c158d5e3124461469ba75a1a6ca6444b38fce174cb87867f17664eb406584b308e20154afe4c138d8e5ac222dc6c50cea21843db886f12f2116c13d4c0183e61f425fcc6cd17152fde36495ee97e7313408bc58f0ada045a5e8c50723dd2f3613e820c9787223c446884323661192113d4e5044e088a5d4d36729692e7e23e844d23fd118e23197a294b32e7c5d48a5882b7056cade4ba985aa29825d3cc2305aa34725cfc2d515112e6e7ad83f91eb92e4e06e9320971f)))) (q (q (ReplayFast.packedGroup 6 0x9c000849f035e48b42e380b901be43eca45852d0546023c09c81690336013c040841d21fa11f4079976e813f009cae7905b013e00040cc8fc7250e1a0c1e790f7004e185c739850f0b1e166400b80b90b7a420c0f690fc83330f3c01385ab0c2e416c287858f0b3202e44509082813f416c04f90fb090a00043048fc721ee114c87f83f30c2e4edc265880b0a5a47ec93d9083021a02e45db8184813f00043048fc7079e009c2d5861720b6027c5b388a13192420a04fd0ff21ee0fcc01385ab0c2e4edc40591fb107a49ec295908300ce0434ad840739f36038c9ee402780e6073c000802708ce1822013c0271e4e000404f81cf083a108488180730922131c3738f4d302a2c82013cfc7004e0434841809f07de185c7cd87490ee20662013c1cf00e6124404f80272b620fbc7e386171f361d2c3ab8001215e131c225888b27c6099c13790ef26222022039d0fb21ee073c04f83ef00e6106c21090ff21f23c9c01f983d027f203c3a9929a80e743ec87b809f07de440c87f807300a6013c02b8fc71e4e42bc50b85e5130501ce82d90fb00e6027c1f781cf083a43e48e1983c80e7416c87b809f07de009c30b8f27007e01cc3a4877124f604fa039cf270c2e01cc7cd89c5142e498c7e341cfa1ee43fc87e809f07de0854880905b033e03cc24085af0c2e073c25493d51049085682d90fd21fe16dc079809f07de073c10a9083021a06bc91685590301085687e809f042a3c9c87f85b707de009c30b927b03da1dec87c883f083e0f9429589612205085687e90ff0b6e03cc04f83ef0c2e63843a9882b039e12c20f6c52f1ad1073e000844b08b218247e3409f813e43dc87f8f27036b103406a415987223c9a09fd61b2105009e0138f27027e43f487f84bb09ca43dc2db861730ee6382013c027013f00041c84027827e056404f90f927720fbc87e84e5000218247e3802721ed066693d905a804f35a40228459004d027e9dc83ef21fa139430b8001083e3c9c87b96e9007e63848ea86090e9643ec4fe87fd013d05661f790ff027e43f427286170002440c0d1815927721b9c3048fc708460f7487981b5107a1d3c7cd8f272dd216dc0cc41b58c2e39cc29385290b5e019c5e8910083334d148ea89fd0856365a0acc13f277243fc87e861721ee5ba421191d521f611342db8a9a827f4ee4260813f21f60fbc87b83a309ca185c23689e71f8e011422983c70ff6200c4028753307a3e6c87c841d1e4d04fe9dc80010922131a051d8f70a51027e1d183c680eb53c4455406b80d6035201ccc4d151d00b622c893a8003030c0008fc701ee3c9c016814b02b2405c0298b7c805b00047e380f71e4e03e4877813f2202066487e84bf007243b40168287230a01d410a87528073016c04682a50f9100b60008fc701ee3c9c02d80f921de04fc880819f033243f42d9848106321af435f80e1019239cc0f68265067e0ce484190f501160e1c9354001827e44040cf819921fa16cc24084bf01c202242a284a91046208441387570f2606d40e781cd013e052c0008043007200b48578f27242243bc16880a2836b06d480b826b018e062c2fc41b5833243f409f91010b66120425f80e1031e06d487b426b8a5a09ac19b90830b12062c7e34589827e0c642968337264e420c1358189202e043c76843378632031c08982f902fd09ae0cc90fd027e440424080e10b66067c82d858910a61e540e6815521fd06d622c92d1274504fe18c819921fa43dc30b813f1e4e63843a487530ee220ac87f905b24f6420c08985b7173e48b487d413f8c2e43dc25f819921fa038407e80f721de3f1c044845921fe416c2db805d033606d42cf9017220a013c09f87590eea20ec93d852721061394b0d413f833243f473993a32812062c135908321da0cdc09f46178c2e43fa2acd0fb0a5a11f42ac92a48c2f055482d45f98172420a2a2c19921fa116487b44bf833243f487f84bb880a43da16cc05d20b506d60c7926d02810666070810101f603fc7e38f27007206d40cc806f0ed6083cbe4419981fe3c9c0cc90ff041f103487b4199927e1d3c3c9874b0eae1d243be81b501fe3c9c07d8fc7020243bc07080c90332405c0c78f2d284e072c68290af04ce0e1c87694c903c243d419482ed26ba420a0ccd0ff0e961d5c3a488050332441407f8f2701f63f1c08090ef018e083c16c90f921ee610c88084bf1a0a12ea25fc18b2106043446b44bb8cc243b216cc199220a03fc08083a905b2499c37389c5220610ac5de42d98ea21f2c0cc910501fe03ec7e3810121de106c25f89c50cc243b47f2838502d226aa107c74b0eae03fc79380fb1f8e040487790fb267643e406a841b138a43dc229941d13064f8c133826b0bc642bc59c90ec836b03fc6a78f26833343fc87b810121de0aac07f8f2700b603ec7e3803901120384206929b0e920664880848f033e21720ccc0e1020203fc07d8fc721ee3c9c01c840d253606d43a787930e961d5c3a6815f00b643bc06580c91ce60b64841818b0332339c682809f013a072c39d953b21f643b42258267070e405c2468545299243d402b90f90672198c32d820f075221dc8fc85f885b31d2408090ef055603fc793805b01f63f1c04480e113aa038408080ff01f63f1c87b81b50e961d5c06380c9018639cc246848921f243ec1d4956d0a92) (q (ReplayFast.packedGroup 6 0xb487d8617013e3462013c03b000243f42d980f3005a43ec2438027202e0fbc87b80490746113425488250ffe60dc87f404d88a6239a000c001005a43ec87b803b090e067c04790ff039a3c9c056802d21f6023c87b803b090e067c00081cd1e4e009c80b84f10746185c1f7841d0f2e43e2000d05b005a43ec87b8027202e00ec0a080011e4e07b47e38e29004e405c083802d21f6121c30b83ef083a028c87c4001a3f61d3c3ba879101660a8c013901721ee012401d819f0c2e0004034806f00da54c41f78493099216ac0e8838505a64fa4877403b805a43ec013901721fe0134242848921f2441403f80eb1e4e00ec94d87490ee2073a075c02d21f6013424290f908fa43f420e90f7015b009c80b90ff09e200b487d861720b60594083957d04de3f1a03fd0ff004e00041f7820f1e4e43dc205910324ce008403f404da1fe01341078f27005a43ec13582151f8d013612a9105036243d40ce90ff220200b487d808f004e405c000804d1e4e00ec0758287230e1f0c0d7908303120662026c255220a06c487a90ff220200b487d8027202e0004739804d05b202b4154918721de1f0c16d81af215e420c084818903962e8488190f70bca0e8c41483cb10061dba0e5c027202e440412a9105000206c487a804d05b202b48c387c3035e420c0c48109033a43fc87e875d21ed013688084a321fe009c80b861701e6039407890fd1f8e43bc026940b0526440c931816508ea42bc30090f729b21794add84f1154502b68808255220a128c0d890f5033a43fc01690fb011e009c80b861700024a843af885d0ffe1d5c3c681cb1f8e024402680ad031202ac841844b035e037c16090ef070e07442d585b721fa473c87c983921ed02b60ce802d21f6023c3af875710ba1e340e58fc725421ffc30b810f273a43bc87e940b220602b487b41cb833a009c80b8617031e004ca13810f0396099c87783851f41095612a90f6850f016c143407f82ca01fa143d24d2535095616c825484df114cafc4255805a43ec04790ff036243d40ce82b7039a3c9c013901704aa09ac7e380e508a663a43af426b87de38a212ac02d21f6023c87f81b121ea067415b81cd1e4e009c80b84f12202095407980e501e243f47e390ef009a502c1499103015a1fec40283f521f210749b0846b215e1804282899e815b00b487d83a3004e405c278804907960f1c2f2844b015a42ba12ac02d21f6023c0ce82b7039a3c9c1d18027202e13c402492a10ffe0f1c2258453268a3f1a0e6c05b081a03ac92692b6836343fc880802d21f6009c80b80010362073424a88df21da43dc02484f107460954793805b081a03ac95b874b0e9a1ff41e384531f8e02444679105127e0d0212ac027202e43fc87b84f1220200b487d86170002095488291eb119e3f1c04984532bf204248414255804e405c87b8049220206c400081cd092a237c876802d21f60ac412a88c9012602448418bed1f8e22ec229925484ab00b487d90ed21ee0004877825508424a4c857949d0f66206499b87a284ab43b415890ff21ee440c205825521f2107406a425587ea1814c2e41cda1fe009c80b861721fa16dc0e68f2700762d220e6c0131f8e43f407981cd005a43ec39190f6839b009c1f78d568027009c80b818f002505661f8847f01473f843bd880f276d00b60ac8fc701460134016910121fe009c80b8617000202ac23390fd21ee10142d784f10a4e009c80b826b1071028e016910102b23f1c87f8f2704de0b4407690fd21de119c14380ad21f2100401390170c2e019c87b84f10146610a016c027202e00b4841818904aa009c80b81cd21fd0956013901721ee126c016908302b23f1c87f8255004201342248f270a5a103440b425582b23f1c00080aa805b05647e38097000200b4880849b0a9206bc06f922d030600bc00e8113015602a4a22846904aa0d3446782bf239226020e6d0f72b7613c45a5402d82b23f1c0e690fd05a243fc2d78481004e405c9a2844b21ee101419b84a9104a1dd40164337839a03cc87e42d19e4e03bc13741cd82b23f1c23381cd22024d1479380eb04dd07362a4983482b343fc01390170c2e063c0e68013220212440ac90830a9243dc278905b020e57e422588a882b3009c80b818f02b243fa152c2a5245a55240c042a5a902025c017801d0226228a0a8c15123fa610a0e6c2d1004e405c02090ff0c2e0004072819f031e16c49d98013039a112c3c890f7253a610c87c841d05490b4679380e304dd0a9624c84c4850f43fc013901708ce4754a3c98f50836107487b91031f2e3c9c27880ed21de02b48578a130bca2f3a137d0ff1e4e009c80b803b0c2e43dc206806f0e9209ae3b8802d82a2416a009d0fd21ee004c20290fe802743f487b8617004e405c87f93a30eb21db407484f12712004c0164215a0b607b6013901702821dcc3ab89ef08a643da0e7c14120b5066639d90f682b3009c82d90170212185c87b938926d21da2087c0f12679027ec70930d173d009e82d8027021e0c62013d0f721fe000401383ef081a0562013c027013e420c0cc8f27009e57420ccd0f721fe009c2d5861700d24adc0b4874f0f26269c9808fc6813f066487f809f21f243dc01385ab0c2e00042e081cf1e4e05a495b874f107a149c2728138839f013cc3141998126017404f90f921ee) (ReplayFast.packedGroup 6 0x32ec12a888f0fce210c44882150ba619e41498c53192e1b34646899505b650ec177842f113a2f7c4778ee482f30a4c0dc8c8d132a05e428c82d901aa3e9c5a741798526287439382150256174c33c8c53037232341118c970ab61bb44ca92252882223c41788431e7e1f9c5808171287610bc228817913d63b9463f80c916b10b6e42287dd17e90b6614981b90b2e32ea069c12b042a0a4c16c80650ba619e40dc8c8d0446325c2ad84cf18d21f9c772842f2a820dbc2bd8533108a224436f93e11975019639486cd0d220dc403280d285b30a4c4ca8f49069e3684149ccb5042a314c09582d91fce4eb4342829308561f9c45294cb242a0d4c1ac8c630e5e0e6216cc42f196a1b4410a8c530446325c0dc8c8d160205c4a1d884511220b4621586da842b088c09589950ba608540a1849d289a1a141688cb50c0e0ebc8ea842b116615ec28442d1909e0852149c12b0ba619e41118c97037232346508cbb04de517210ac215025606e464689950526146406a87e705a21c9c9f085971b6a0df41bd8fa701bd0b4665a86d103723234149851901aa085409585d30446325c2ad86ed132a10ac4d08f392e1e3744a1a8055015235c4453429388562ff409586df112a22643d387f70fce0a4c63182d106a6328c5cb42d198c607cc5cb8b0705f2498412142938256088c0dc8215191a325c2ad86ed0d9a1cbc1a58b8b1e790856580812b0ba619e40dc8c8d0446325c2ad84cf0d86328465d8255111e224413788431e8632d410a87e70386318c1a5836b29fa10bc9d6839925d626dc238426b8d9a316a111c1b902561b3433c826b05b20d3c5d58cbb132a1f9c1048223196a174c168857b05263b9a168c12b0fce0b644ca82d085b306e4646820f18fe159c1118cb504d63ce4aef81b9022e32ea135c223196a06e4646820f18fe159c16c8f3904d50b661118cb50256083c3f389950546314c16c8c63037215ec83e858f19750b664ca812b0fce0b46103820912ea142a149c685227a24a2111c12b0d9a088c2e985932ea9088e0958679041e1f9c0f981b918fe265465d829305463ce45fe8223275a049c1258cad0856552c580888f01365e4a111c9950256083c3f3829305462ff479c81b9197632842e9867903e6323463f8567085e0b4400f805100aa10ac5cb8b010136571c7c8845d1c0e1efc06a84152a5608d41118e2685a3111c4ca812b0526174c36688f12ea90a8e2e98143040e0824180844700690a4e09585d3041e1f9c366899505261bf426d85a12eaa1c84069833b195a155436984470546082449442a398a61bbc0dc8cbb1e7210ac6ad42938256314c377842b037232ec2e98c8d041e31fc2b387e70d9a2654a2a8c5d2eaa111c08988ef1e79083e3f1812b994e04ac6509491052603541078cad2d12329c0958ca129220a4c06a81b9191a083c65685cd111e218421a8c7f0aea12e4421946f192e133c2ad867b08de10bc299857b0b810a4e0dc8c8d0a320efc36f888f105e3b7479f946f18fd083e1f2812b1942083c5588c96841f1b5c0958ca129220f941078073002e318c0dc8c8d0a1e14342bd85970d7e32d496195d511820a1e1ac8c52841f2ac464b820f04f70c7c1ce420f92ca32d436881b9191a29c431b86dc825709ec1078ca703723234bd0860d18fe32b4b44889710b6223c421882f0ac214540bd8c53152e2ff40958cb503c61a3c53882c31e5504ae0dc8c8d0ac214542d5879f025509ee10781b9191a1454653842b0c1a1b7c63f889710b606e464685610a2a19ecc5985d9196a09bc3cf8c9684df133c5e141b9a77231fcae78ca10ac6019c0f9842b03720bdc65341b98ba64ee4033826f03720354103899528ea53345a8920e8373573c65093b918fe10ac28f86df112e216c0dc8fb884df4ee40339247286a1b3c4ca84d313a251d2135c42b1da9095621586de842b1ca43938cfa841f318c0f6c1c31601053e5838b9680cb19e478f814f00c9078e1a787a883a315d4662934f2401073e36988550c25072e2ba966283633d6411a9132833360647ac418f8b062e32066c35916c102f6a4788690fae0c14355892c8167297c53681fb14a501ce05980ad041a0b9c0398c6b186a34d45f38ca703f62cb45938e5d219630d40fd80bd150636fc4188b68817b364c05e8df90d224ee49958d6a817b30d40fd86d115324b6c3a180bd1b3d01ce05980ad160a01cc5fe89371b26033444795bf023256ec611812915d103366c992c30db61b7c6208a1d277235aa039c0ad016603345828403041a0b9c339818f18c626545838add217e2cb45938557064e0fbc0a58073258632d42ce8a83197901ce339888f112a21843db845b0f4e25e413d8249007e064c039418f815a02ccb1040eb8aea019a066cd2d172d02ce21580ad987e0b9c516820d03a602b4a498e5d1b1e59c40598b7115ca2bd42b494871b9502ce37b87bf0fae09ec185818f16e102b6173820d145a074c72e8b27165a363c0598df7015a30fc2ab8a2d144e32cc69c8bef0b3a24e470087a50fe22a641218ca319fe02f610b83532b2902ce05e8df705ce083451681d31cba363c056c92d1965028e394960a813f078c18c407f802e3cba036c5e90a6a5cda01dc5a52cb900b631b902e804f18dc4664013819a06bc5198034800343dc013800100263f1c01d90fd0b66))) (q (ReplayFast.packedGroup 6 0xe0219ed4cd0bc2174c6b0867d06790e0661380d48263358433e801709a61b3c03a8d1b0512013c09882e30c9e0f84214433d802e0e02014d4cd0ba617846b0867d002e00a41c0836f06791756ae7843e87030c74c558c1a826319f4a8782e513a22b5409a4029806200a401784d32b9e04c421f437f960a30d219dca8b156d057e6a4815502bd0cb62ea97b28223642401cc7e700720dbc19d976305f6077c18c832706fe0e04bb380df00f61b348f7832d0222058a19dc03907020dfc2f4833b2ece037c03d81628b031b4c36d888f112a1f3c435858106090cee01c86cd127a19e4a95837f29b62f7c196838106f20dbcbb18327065e57ec19d871b0e3260cc386987d0af22ae4477433b86de614419d43a3874632822f4c32d00720e041bf837906de1b3402b868b0bd2142c286893d0b4e0f7403d89190d8217cc21689010e3217d41978a188bd30cb436685d317510cb601c836f2ec61b34a3a84d323de07445a8920f067500e62e985e9003e014402b94750c0e41ec3478f572ec607cc36681d1152641c436082ef0c12114401c8ac11b960cb46ee460985de10ac62686df111e1f3c182815b14e1181e02b9475041207ccbb186090856185c1938317189a181a30bc05700a2058a304c2e700ae01445168163064e44bc89490211e8213c40ae8aa88c0f1b7c44787cf0bf30bbc30045e98bf217a2302c30508a1180618280d28bf30f742f8c4dd0a1917a63668d7d123200d40ef831c83a30f940e845c780a2109201dcafb129600ec34c85a6824302ccaaa8a5d03fa04822dcc72f154116ce0ef88b48b5f0c3c05981bd2211057e0af8efe8b4b07fc2cec635147d164e31a96028b1707fc0fd8c168b1306f4650457d89b646c22b0cee1131a232a209c41301a9156620080d48aab159c0ff8671078617c22a5d36326f20a822a4d419296915160ff96ac8a6b48bc679452f9396056a295ca291aba08ec11a900a8a4f24442334505a2163d4a1d1d2c119e505de2e980d7168635c43634041a0ee02447f48095224a024c854916d255a042c3b9877f008241040bb83112306062c9e34177812642a4956877924a61dcc9518095224a00ac88793351b62220c13388788083024c85492ad0ee6042c04b91a501223fa404a912522da063402081772bc60c448878efb0746465a277c7b10615136635282d089971fcc65144c78ad204a425fc1ff06160e6c2c587d48977213c30344398d9210e43e886f7059e07cc3f08953053112c60ff846689530d3c3c144898ba62bf46b6448790c207fca934121909a04840918ac888d74614233c467057311d45cb8ad9022e2f842b2846b02322fbcc138bd308560ae49dc8ef488eb11a456c846b02322e5c08b8be1069e06f452a948317de1ea44e6842b204911aea3a8b9708ce2fbc08b8be117a63dfc56c446788d2520c2334469822e2f845d781c315b1119e08b87a088bb1ca431e437bb2120dea087c19d021d072641981c882cb0c8c0b243b389a60eca0a2c56702890ffe39783fe88b7103495b44578ab64fc2228c0d319650036349800c889b00cc60e433dab9e0cf221ac6b513c90f6e2ef83da87ff031c3f641d18c8e0ffa08bd19f03a22f4c08b8c9483a32e5c08b8bf10e4e2b645ed81912ac22e8a0c8c129099e05c442b982f0f01045e56c8bdb022e2ebc0c88ba302e20d645cb8ad90f020464094947117a5064656c8bdb0abe07445f7842b07963b54447866f0f9e20bc5cb81910af662848f48bd3077a04a45f39251061506465ed8ad90abe0be40e88bef079610ac76a888f108621d445983530d0a10d4460834303222f4a21ac66f15b2157c08b801700e6573c2e9866513ae2f4a0e8d5cb14aa045c21a8bae822f2b645cb81d1089a115c5e99523022e2fc45ed855f08a1115e56c8569022e2f6c56c81d1089a04a422b845117e1115ebcc93e109de2e8a1ddc3bb01a9074633786f508b6115c5f38bc515ae18cc52d8bef17a610acb5d8a55063e074222bc45b04d63bd422b946f17b5115e22d866f0e5e1b34aa684571745116e2b985750ada2b645e98bc517b63bd412a98f11745115e1358ef515b209549dc8bd288a31b24437888f07961b945f7444d8dd61bb45f8952117b510d60dd8ad887eb0d6460a42a385f20a8c32143cf8d861362153c03d108e0a9a1e5c42b258506460c880b928e10f1e65e8d291b6d0e760b8874128ed028e1ba8af280cb1a44051806487231b34498437d8b8e64021bdc2a30fcd02fe2e980bf01810dc651b8bf086d7296452a43679a062d521aad57d14fa02121a5c45725810d060ff82d51272321219fce0106b234e219dc3271a1d0ce64098af0866f0d3c06241a9889606a2184c64b1f2d0bde2ba8ecc85d35f549a942db8a1e614430d960085b304a432e416f85b205bc51c42d994862ccc28d8b4c85a70ba484c42938ad609ce33a887284ab05c4388422386ea5b5210ac67717d630e40fd8caa8167291c05941c986ce1d520bcc5691e6d05d60238e6882e709cc184412d8a9646c2069c98f132606e46468223192e133c2ad821518a6034c6318179194232ec12a888f112e20bc421885b1e7e3cac0e1829305a60724096857d0a6611f42dc412d82ea05cc02492a10eda071c09642d3837205e465d80d3085608546318c5306aa236c1698b96852704ac11181b902f2) (q (ReplayFast.packedGroup 6 0x23aa031c08b011e27dc48a80198abe14e2005c1cb09ae021c3e781cb06f615dc15186090152098c00c808706f602a41318035001602dc045808f0232043418580f90f324f940e783ab1e1642440a98062839f1b3c331936681f3021c1318035021a28ec33196ea81531abc04385dd01f202a47ca810d039e00d207cc0870116023c046908b27b604340f440a9810e10f40e78035021a02a49258349019203e22eec6af0aee021c00c81cf823e10ac043802f052a17842ee88a7042e286c34281ce8c130a8c323811f03961f3c1c286d7060e0464afb807286f71afc177830702324e82151c01503950a2e1bd864283971f6c04382a30c12072c4ec865d13460e2c14584bb13d10a2e08f81cb0856182444c87f713c625ec42187cf023e022c047828b03e60c1449b86b10c2f1bd429c41cb8546182442187870116023c044943b0c2e083c0e58fb71215185e0458787011225dc7db88fc8517191c145863c841f0e2c30b820f023d182631987e703e61b1c30481f30f6e191c08f86d70112023413a82d505711b1e3db8647011202344ac827505aa24ca319c7b70c8e0224507863312b254d44994633941e1edc3238089011a18247c59535124518264a6808b0f0e022430442a38c661b1c15186dd0fce283a36ec08b0f6e1e1c04481f30cb618244a642a388960a8c218c067023d0a8e22586dd10861f6c043808b011a26240e586cd0ba6082410382a312ea25c421883348dbb1b1c045844b0fb61e1c04496151f6e245404382a313591b1e22587db0f6e021c4f487e703e6196c4ac897b2c2a0a8c4d1465b8112023447d46339036196c338844b1122047c21586dd12f627cc3639621197a18cc42789588dbb047c215881b0cb619c476a856b12051b1e08f86c313e6548453989e28d27157429c468b83e6019a33bc3cb1455191e323811f0dae283c4c9867703fe0ae233bc9c91326022c046963502f626b2323c6770c8e047c1e582d1143a28aa33bc4670c8e047c50391af04fe03540e88a1a8c8f191c4e4465dac2a25ea32dc08f011219c4a3d46178fb61e1c04580892c2a185a31ec8430fb6022c04781cb0cb6585431e465b90861f6c4d196150395191e0bd89ad111e1f6cb0a80d3023d18f6a1d89a48397022c04781ca8c57097425d81768c2f3edc47b46099f6e23aa0e5c97b287625fa08fc6091392047c0e58968823f047c4c981fb08cd11863ec92d8823f264c08f845f85aa119a08fc91b144a022404682750f72486c18581c3023e191cbb688e08397005422f86090cba117c315860908c2072c30b8db7038626ea30bc61713ea26fc0e388d88397289450f81ca8c2f022c04780890c2d118622f8609166e23e222fc1cb2ab6072ca918a250396022c047845f0f0a487c9558461287614dc4bd857b2c2a59bc1bc89a288c3072c315897f2c2a55844d2445f923627b404580890d8d072e315808b011e02240e589ff123e00544f9943b10921e2c32d41cb8c7a281c48d862b0c12022c0478089039626fc345943b10921e2c7db89728397072c48d808b011e022404686770abe117c2309477073a1f7c2668789032a0464a8989ec88c3289439586cb010e005c0628bf90ae6268c15187e688bf19dc045808f01121b720e5c91b0c56583c304808b011a117c4df89f703960d344bf89a528ee1f7490d942f1269072e315867d144a1cac36580c5039615cc4ed846113c5117e512872b123618acb0786cb0116023c044869308be005c062857313d21b76a1d88490f161b1e7db899288bf157c045808f01121b14338889f110a487c40f853708be15ec25285c08d271b1c424878b002e19f4512808b0112072c3498fb712ed1b1e045808f2876005c349c67d144a1cac36580c5039615cc4ec468b8c1200544dd463d9236070c31e46778c5627e232ec8f3110225ca32dcfb7133118ae304862b1391118604780890ce20f0c609881d08c118ae542867d144a1b2c304808b0112196c47c89c10e5615b4a29899d12e658543ef87891f6e26eca3c862b023226e42b581948cb7289448d8a070376572c47046478e56281a31ec609139103e604380df011602347ca908901ee03e41888d108c67022c04689d91346221c4bd4617a87621047db46098dca2892303c61d152517d636b80728bd31b5c215962108a1177e18f872c8bab006c45c45358a6a3282068c095012e033c06893ce86630cc406a43d787ae08422a7d2ef054110b6327842c87af00cc33e85e104b60a6a172c181026b00d447898bc8267194437340758e0e084468d4015826600a417e82fb002a025c01a83a9139d0056099802905f60bf433e86bd0cd6025401a947509a61b3cbd9975f07d204d42a7976d002a5cfc03a4015826a19f401486bd0cd6025409982fb05fa00d4baf854f2eda51d4c5097b307d2573c33282e50fce019c48b805909820f5c00a8adf1212104209ac13300520bf409a947485cb19f419e866b012a00d455782e4867b025c47f4133a77251d4099833d0dca175219ec02905f251d402b867d0d7a33f4b74806719da573c46982ef023238dc8f88cb28537199c14d866a82630074b6c8180805351d409894cd0bc2177c01485d30cfa005c26986cf00ea346c87985d48263533401486e5067a0db42ef85d30bc2358433e801709a61b3c03a8d1b21e60a24098804f0ca6) (ReplayFast.packedGroup 6 0x29bc299897d085e0784b78825f27790f3e1db842b258637e21dbd82b00310eae21592c31b99074621586df258636aa00cc42b0dbe0b4436992c30dae0f3c1d583cf08564b0c00c919f1bbe156c6e64019879e0b44369842b258637f400c83cf076e10ac36f92c30dae0fe43378dcd0a320354a95807280330f3c1db842b0dbe4b0c36b83e30032074403943f985a21a7c361887324360f3c21582d10d4a4b0c36b8c412e220ae21f1c42b2acd0f3e1688a1d076e10ac36f86d70e7a044403943cb943a0b421d5cd591782310c0e885e91b5a0eaa1dbc3cb063e0edc21586df05a21b4c96186d70bbe35645e083e50c4a1d8c0e8850f309e136c26e97ef2bf62f64114849523ee01e41f143cb876e10ac62686de876f09ec21592c312ca3c1c36f43ab9bce17a4619437b92be17a4501435f8d9e47bc9118500810f486c448808686930f3c34f86ab25510cd63668f688657147c6db400b801656820e6c00b03990b4e0058540854b002c4c340b1801602c2151c00b0b3d09e6005926e84ef002c256425380164a3a107c00b0e6d0816005876683e3002c9a341ef80161d7a0e7c00b0e71072e0059242835f03540d787e70cad06be30f89491a6506a684791110656449a0c7d62f045905161e181ff0ce2155435786b10bde59140a241518abe4aac90f81710afe510a08fc4dd07ba1422086c4410965042607f84c526922dda07ec673125903e65c7870b031d023e2cb84d52655013e6ef804f1bba023c06a40b986161bd43e9886500c5023e0478c972f22376cbb18dd917b6558467581f1117e094a047c6e51baa349439291df038e0c8c556404f811e013a05bcf7f1b5d023e4b28dd516ae06f42ef8aac809f023c05b8c9719d603540278fa301f203f46ec80b9192d03f63f381f301f903e67d189fb1b22094c33a87e7185607cc5a9842b00ed013e6758c9701f2094c3f381f3009e03f696087d711320b4207ccd911baa158c3e881f30fce376405cd8b508d102de04780b7192e33ac05482f1085600546d78b571efe04a458b40b7811e325c67580d52e1e376c21586d30db6223c3e789b52581023e427808f015310ac054408f811e035464b8b572e1e376c369842b0db6223c3e787e703e60c2c02681192b7636ba047c08f01aa17d43f381f306f20be46158d911a4a19d40888fa313d60b4444787b7286a318413b87f48153325c61596211bb1023e06a808f2ac210ac6ec8dd51b22183400a8dae811f558408840778db6223c3e792c1161a013466d405d97963dfc569404f9f460442026c1291efe0c2c1af90008013005c31540059c523f6c02680c701c203fc07e91692262023c05b814b00ee0174027906722da16dc7ed8e9b000a0b4c05c82a50a5a459423e844f0012208c8f34009902a1d5c219800919e100160cd940f10a2001496a405d809a02dc03b80fd1c523f6c817805d0152509a05bc04d01fa44c47148fdb0b06551c86b902f1e5a02a63ac87750282419a047d15f009a03fc047407d87f2035202ed1311fb6013e1338271223a4ba486b404d8102013c8ac902f00ba45c4026915f22da0544833404d80ba45c4040804f006e4d240428e2902964564817916d09e23f6c0f7819f0b62239ca07804d089635340d4826722ca475424986e928f2362202ec081009e38a403e805c811b0fcc06a407d83de40ba02ec00b0102013c81791592692435c01b80210036007c042814b011a457c8c08f8f20ce45b4ba8807d00ba041c2789389168e0004595876903ae0edc399408d8102456401b801d1c523f6c1d080e5011a42640d78181245a14b48b2848508a610dc219408d9c523f6c042808122b2013c817808d22d202a49a4814b021245b427883f30dd257e40d48b328153127c24a915f011f45a4046d15907e20352045c54f120d022628d80d480c718d4b45402999022c0c04d8bfe80335eac639400b823e1b5c228811f0016223c168801900c600a43528089011a26d410240638c8e117c00c40298032047c005888f0c8e0b4435083cb085602240148a15075a251a014c019023e002c44782d10da6286c21586df2abe17a450085150a3e27a454180588033047c005888f05a21b4c50d842b0dbe0f2c00c896f2abe257428a851f12b22a0c4a840198032047c005888f05a21b4c50d80152abe047c005888f08561b7c503851513d9006608f800b111e19da005c0190016047c03181f30116023c42783cb05f200a44f9408f80c607cc04580190fb6023cb0a80151345023e00a897a80c7018c00c800b0f9e047c42783cb05a25af44cc40638016047c03182d08117023c045884328760064005811f0862083c05483cb13fd02a627280190d1a083c31e4019803202a44b489930406283a054c0190f6e022404680a904f219cc50740198f6e1f9c0f980188153002c3e7811f129a021e26c830480c71f6c3e7808b011a1a9419a830512e100663238089011a25a4bdf84668017264c3ed9615135a072c42187cf0f6e022c0478089011a0a8c005801903e60c2c18281190d6251e4031865b04f2185c4ed40638116023c4aa869312b50066218800b83961f3c00581f318f60c2a005c1cb0aee0a8c3e7800b0fce599c031844310861edc045808f0112023400c40638aee1f3cb3388430f6e022c0478089011a11dc02994790033018c7c5895b0032))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c380800f1c6203a41fc8e6d07c63874b5b98ef08f21d921fcc6cd17990f8e0eb823126fa50021e5c499093623421cfc6cf000e1ad438086b7122e2ecc98b866484fb1ad436780070e025f54008839f0d9e1b2cb44888f0c62114449c827d18450e7e31886cf000e3ddc31887010d6a1b3c00397d500220e7c13ec27d1cda1b2c22881ff08e90e7e3188e030d96114449c8c7915d10e5663c8b6c812f1ad43808095812a025c335434983a638ca16cceb51c3a635406a400981a20022168d7a719410a0e2b482d883430b9c85f4179aaaa48ba00cc1ff2e82255a003c00702f236fc0bc80d3000e00640d0828319e63dfc5884283810e223c3e78007003205e406986d7197a600c53b8b5c82f3034c0038019010e223c3e781a102f236dc67983a330061faa0bcc087111e1f3c069802d02f250bc234417982f2001c67081a1805a1b5c427807282f3034cc138087111e1f3c06986d7005a001c039884f08ea50bc8de405999420f1c5ae404f810e223c3e780d32582367a003c7e703e6034c043888f0f9e0c2c96091bd010e223c3e780070fce07cc06985d3060a0bbc33c87ab06f20c72003c04f000e034c78f86790ba21b3402c96310f7a021c44787cf0fce48640f997130639016634882d12cbe1bfc1be970c809f001c34880d308aa021c3f3888f0f9e0d12003c019000e01641958cbd0856021c4478861105e013c06981a1077e0e7c0bc84f50d5a17b40f981ff00ce0a0c56941a181a600642f48087111e1f6c2158cbd1b6e068434885d91846361c5a5884f01ae0a0c7c08ce0809f001c02c80190dae0cac65e903a800f001c033820d010e223c3e78019000e019c0f98cbd109e013c378824d076d013e65e8c470691001e043888f10860fbc3878283009e00643488007085e0e521d5c1ff285e46f4adf4395997a0f9428787630af613342994393812a025c9ed439185fe1fa21b7cc230bd236fa1a4c087111e1f3c2158cbd072a0dbc1a48c4e86df1bbc1b7432b8a320caa1b7c087111e32f4b994367810e223c3e7842b0fce07cc1b743519a622bdcb108a9e803300b41b386d7003255841a88c8f00e5006606995612ab610ac1b3806703e60dbc3eb889900310dbe154834886cf22fc4278067010e223c3e786d708a20d160f981e3a58246f4185406589760a2a01cc45119fe62dc5b8402d92ca00e4394836f068a0194016803907221a3c00a857880cb1ca4347802d1db600e425486d70222019409c8b09321262cc32a836680cb078c01cd07b0d3200b403286d707261f9ca6d836f321219fc2f380390caa130c18e43938d1e00b43f3839313a6491c6364393805a1b341c94373a5d20a6a020c72109461c7a01dc54301a500b602083ab12ca41ec34c872906de10ac9dc98af005a0dcc1a7828f00762404052949f0cc211c2016c3ab2772177c09c98b30dae193c215802c8757021c83d8699111e2bec0bd868f0e1e01041f7804f0dda019c1e583ab04190f2e03381f30f9e1b0c46983b710de09365a292c104990ede03381f30f9e1b0c4378395968a4b0467c437b861e0e8a147d50f29e20a3c68d437386e601d4bc68de286e717a418f8db28083010483d407596d2034c0bc8dbe80830dcc020869700ea019c1bd94f105c50dee020834f06f501d634b80410cfa0dcc1ca8729069e01d4171836f073101d61a7802b003601d462443738e520dca1cac72900820d3c1ca82c11f5d0e5624b8041075601041a784e906f50106c59987b08562594020837b0e160e541db8f6715210ede10685af21d50e561b7831f07290dee1b7872907310106379907b058225947d4804115f662ccc3d805906f600cc1f683b686f705ec1bd43b7a6225adc43f437ba0f60b044b28fa900822becc59987b1a9619ec2ed8f1126225adc213404192ca10acc3d805906f6147c02043ab869e0dbc4f583ff01be00ac00d80752a1e0a3ca7c42a99e724b047674259924a09120f8c2590ba20be449386cd03a226ba07ec20301f9043e0ce82a9021e1e4c0f842d186f257320d7c6d7035e5aa212cc20704b109ae2ba826a8373160c2ff4099810e223c21586c310de3b543768dde810f021cae78098824f09cc6d3409988564b0c04c8def024e021c21586df0a3e2a0c06a41278132021c00a84d30d9e10ac36f82d10da64b0c5108c3d1bd617a428f85231bea35dc55f87e728ea47bc5a84099810e005421586df05a21b4c04c81270bbe14940dc8d65185e04442f48de0837362cc04c41278132021c00a842b0dbe147c06a811127721bca04cc087037210ac04380990fce07cc08893b9002a273c49e874711a64754b7583490cde3b9204cc087002a17d2043c3ab079610ac36f8087076e1cf2043c3cb08561b7c04c83ab127a32f4961873d07de0f94027850f0af6034c0938515010e378a093c0d3197a36fc043c2d10d461b5c15c98b503fe19bc04388452f06049a1e5c09905a2287416886d308562f5c36f43ab8796026616886d308564b0c6fe842b0dbe4b0c04c8dcd0a3203520e8c2090fcd02661f285f1003207441d583e3002e346c1f29539309e0fe401a822901310fe6537806687c700643418066875700644a1867d07550f3e1f298d88757034c1e781f308564b0c0e8919f1bbe0eac2ad83e500320b4435186d7057262d4287850d010e2e242bd8595108a) (q (ReplayFast.packedGroup 6 0xae4011c0e50046383411a8e58804708ec01140e5801e384472d82311ce101c6021800f0d9a1b2c3278b991c3a3a3c73e82350571010e00786cd0e0a1b2c38080430c9e2e64a728e1d1d1e01c40728e6d053208ec5c240e5801e1b34382870103be07ba038c6cd04ce08340078e8f1cda09a4740405388a2119c5828c02808763640298043007a1b3430f86231c3a3ad4761805b08ce08ec74d8e6d199a16cc1888ea71c623a8472a8459034e0a8a029c0430c0600f40078e8f1d16384430f861d01de3a2474883fd1d060c447428e51056e069c1528e86808700f400787030d9a1c040298e8b00e216cc7438479008638aa038c00f00a638443658e5b047e0ae2029c053048202b2029c03d1c321c0c366870108ce08f470685b308f2381470a804388b210ac021403d80e200f4317842907ca014a056c6cb057101c60a6803c80a7635c01ec6b7007a124c945403d81d2054c36686cb007a3aec734841b048e193a01ec13f01d2054c0298071015a00f41f7929b0e92201493a80ed07de003c0728e891ce23a1c1d0823103ad03961f7823b31da0394af48e74807b054c074803d027e014c03880ad07de0c4494d8749100a3a54af48e9281db0fbc73195e91cc101c6029813f01d20fbc01e8153001e106c7478e6d015a08ec07680710e921d2c3b892750eae63b473e81ab1cda003c74787050e02079c0a380fb054238c417693570316395a0a3c9b11caa057c93d8e5680a703a41f78153028e02b409f841b1cda003c747823b01da01c43a587570c0600f438187050df21c0402388890466014c10242339cda003c74786cd0e0a1b2c38082a11c6201cc0e986f308964f8a102c205054e39f2102d7c5005e0c44aed414781d210a430185be827f1b2c3668e1d0c9e0f3c074c6cd0d96195c1198e1c81cb003c74498ed1ced00f6072860302a603a411c83ef007a38347318e69015a39840a3800f1cb603b403781571c9d00f611c83ef01d20394301800f007a384470e8e131c2e018470a83a1040a08bc09f8e0e840b00f411c8e1d1c2a03940748e17001e38441f78603040a383cc6398ec840b385c70a83a100c2384c1f78603027f187470f848d07a64a740078e110162069c705403d84720fbc074800f0d9a1c1437c86cb007a04fc7448e9d047603b403887510f960e64102413f807a03940748239048e0fbc301800f085204fc743823b01da01c43a4880524ea63b473a861d10e23aa209fc03d07de180c00783a104a609f41188e710c3a3a44246813f07a509f601e83ef0c06003c13e8749100a49d41e981d7091a39c430e8e9084fb0fbc94d4253874200f41f78603047603b40388749100a0f52123c3ef0c06003c75d8e1b1d1a3ab401e823b01da3a9403883a10e92201493a83d3091a3afc30e8e7b03af075cabf423981d21b34365882d01aa08e470b83f31c2908e606a840d08023a8a074c0e501d21b34365847281d3387475d83e501d2035211bc047111108ce06a80e91d7506ae0d58e8081cb003c2df8e8f1c3a054c736823b01da3a8475380ad0d9a1c1437c86cb073203943a887cb040b1f14133807281cb01c422d80e4815b02b470a804b1c1907360078239046e38420a9c1cd0d9a1b2c5cc81cd02a60f943178428839b054c38187050df21c040e6841b1c3a0814444800f1d1e395436698ab113639f2102c153039a106c52841cd82a6073421441ef930208320e6c6cb0d9a193c1e78152833b386c36694190d9e011cad88e0882a7388c06a814d1c3a03a4072414d8d9a1b2c48941478e922014af440e9882e103475340e59d4a103c75d40ad807e00f4730400b9ca63ac473d8e9f1d5a391407982b308fe002a04ece9f06223a6204bc6291731010e3658da4801f003c02186b925ca0c62007c00f0d6e025c30f850c812f085c0218385059e1b3436586cf013a0e3418f80971d4239540ce80ad158229c42338147010e1dd444a87910f4e090c12381ff1a863cec7bf8aa2815b1c0c38286f90e02054c0a68e1d270e222204bc6cb001e1b3435b8096813b003c36686cb0d6e3a6c04bc7631225010e35c8043057e22f2021c00f27d253141e786cb0d9a035432b89131d6a635470e400f8d9a1b2c327800e80831c0c37c8dc0801f1b343658b99015a3a6c1c68ea1033a1b2c0748dfb0d6a1be438081cd04ce0b8402080db315e475c0088bb31d86539400783f91cfa38c4736805f0c1e010c0728eaf0752025c3438e00812f0adc06d9285040a112c42984490a5a168c4578ec0808302b407481cd05c2099c74d838d1d42067404b87030d6a1ae437c870105c611ec0208011288a3664a72800f07f239f47188e6d00be0acc02180e5030607bc72b8757031602720e6c6cd0d9608ca056c0970d9a1b2c5cc92f11d360c9c0a58e55015a066c0a391fb0e9e0734160873f298a4d4c16c8e1d1c620fbc7cd41cd8df23b0c38f871d1d920c4446285a71cfa3ad407082b50906094a056c6cb0d9a4bc407480ad0d6a1ae4380985f044e513496f831c81d303a4c6b81cd1c061b3c00386cb1832223c22883951b89073607486cd1be503a636686cb173209f435a86cf000e1c04bea8011012e1b341cf86611d860f2ca728e7d056a183c7579481075203a4080896b31ca47440cb8ebb1c3a07343438df881d31984761860f1d5e0ad475a83ef0752) (ReplayFast.packedGroup 6 0x14d46db83a319e63ccc09480cd24b1004e001802f1afa137c00991e881830f5c03340b790b202dc001867d07ba0f8400b95491252168c2f080df0422095c6eb40b7b21253c403340ad85f20a2a054c01b018649ca04ec571007901361ac8438808f4b0c44c87f7111a46cc44787db2fc64874ad792d9019a069415880f1091e2e0201ec04d1bba00f4ae58046807b00f4556407781fa17340c983ac80e30efc06a404d992e021c03880071bbe2d5c026888f0dd601dc6ec404d96ae01c46d7842b192e26d402640978bc617d2038cc9716ae01c404b809d118e2a5204ec097008e019c104820713f613fa04bd3b900ce07cc043888f11221f3c18286ab0d8630ac1498d90807b00f45ab4095a13e0d3412e84af2dc64d4a01ec03d0376349203bcc791b5d01c600a80a880cb1f5c44c8086808f00f46928dd503862d5a021c92705f2019201ec03d1baa325c02386e51bba00b46ef86eb010e22442158f630086019c0f997af02f6334458682931809010e64b80470dca3774043888f0f9e00b46ef807702f6010c043888f0f9e31d40384077800615d433f8c2b05721e6cbde8cea80e32d7c674405d80060bda023c015007a1b946ee8dd5192e55646d7827b2d762ab2021cc29180a3f445bf403d8b561b946ee802d1bbe021c447842b02f601c4021804719d61114b158543023256ec01e4059b2120162023c04300e205ec3728ddd005a377c368842b00ee01740fd8046808701c400a804280e31b940698ddc80b32f7c2e984d30aee140c1ab404795c63dfc60f40438dca377405b8b568083218c19e403d9f3230aa011c5e1005e098c17f8391018259ea007c88f0f9e0624185400b800622cc2bd88a506a61b4436d888f0f9e1a0c386857516ba32846db805902520c1c06a853505de0d0c5ce8c9917b9000e007800b0e061b3438286f90d961b3c38086b7000604e401187630085008e09780228007003c01186b724fa008c02081610006003c36686b50d9600f4ba68b98808301040074043973208da007c6cd0d96388c48980430046003c4d4803d80161c0c38286f90e0208da007c0d500161b343658e2312263a9c2028eb480171b34365800b137a388c005c3ef00063afc0078e8d0556394c01186cd0d6a1b2c005841f08423ab47528eb101ea193c301862d054a069c04e400b8d963aec3668b990006003c7468ebb00461ad431389491cd208f423340038d6e142c01187010e0a000c366820d00a2508c007854f01ee53c44a486b9119e0c72001c03d008e0254038803d13e204640018023001e1b3438286cb0e0239a475d8421083e3ac47568ea503a60a8414c80f726c60b1c0a58e530336041c0ac8eb7119e002c30e8b6e812b00f403880470d9a1b2c7348ea50bca37da01ec00300461adc93e86cf007a04e4380800f0e0a025415080710d9a1b2c1a44095807a4d8c011403d80e200f4011800f0e061b3438286f90d961c040b08e331c72222411e8be90bca38fa001c023001e1c1438080951a42000a04ad8f90045000e0118e29004600f404a816100e2025c001817500e21b3436581d28007003c7198e3904e2000a04bc0d50d9a1b2c3678c37184a09841df8e3e812b01c401e8023001e1b3438286cb0d9e1c042c1957d05420704056834880e31b3c003868500e215ec04b842b1166235435a8701012a01c404b80e5007a0c7c011807b0d0a15ec21588b30d9e001c4678d41008e003c74f83871d19039604b80710af61b3c00386850d9a035402380e51dce1902072c097008e008c00786cd0d963a3475d86531c5263e4301861d1c5e39a45028e7a812f00f401187030d9a1c1437c86cb0e02025c06a80e502c2391428c80e90cae2222074c6cd0d9e18ec6df40e580461c0c380858306aa019a04bc42b007a02b401187030e0a1be438086b724fa2222038c0230d6e025c92b803d015a025c03886cf000e1a1400780e501d203b47468eb71d6203d424095711b6e328416f8129121e2d9408791b481db1b3c2788eb31b6d03a605680230e061c1437c87010d6e1424215841f1111039675280471c7d02b601186cf02c204e204bc0710d9e035419580971d4a1b3c19586cd1d6255c42038db7077e016204bc097004501c638186f90b8500f601e8041a8ca637c74d403d8082008c0388e9b012e3a5c0568e95007a3a62056ce9701aa0fc4749409781fe3542038c0d51d26102c74c4041b1f6008c36686b50d96010c210841d1d36025c011804308423a6c0d182cb008221f2021c6cd0d96195c36586cd052d00f6011841f1d2600de20280d480471b2c15c8071008600f40118037033a1b3436586cf048208d473c8e7d0cae02b40a585491c6a057473d40ad8c0639d4c708749100a4ddc1f28e76806f00dc00786cd008601c401e86cb1d1639fc73881cd1d1e195c7438603001e0f9474493770b9e203201bc03d001e1b34072820d03c24bac133942300ae00dc7458e111c563a1c71c84590812222c0ae8e8c806f02b407281e12846015c01b86cd041a099c9758071008600f436580e9048208d473c8e251cea38d473e940908b210243ad83c9111620ac73b815d1f9a186c75f40e9807a039497580ad03c2508c01b86cd041a099c03880430d9638647078e051c2a0734a0484591c3a1d6c1e486571056385c1f78fcd0c36387a072c6cb0086))) (q (ReplayFast.packedGroup 6 0x10ac0238b8919b203c417c80cd312e2d02066c09709fa100a060c095008e00ec0bd842b010e223c66a817b012e19f4430860d018233cc0f980eb01dd00ee04b867d019a04dc1948087111e1f3c02385e3007631dc126403b810e00ec44741378aae03bc65e40cd8dde0254043888f0f9e001c02386c3019a2e24437856719064b040ff8bc881e3001c04a842b008e178c68b83b1000a2a32066c095085604d402380cd0dea344c04b867d010e22348d9888f0fb62184215804707ea1a2c2f540cd8dde021c44c87f7111a46cc44787cf008e025c13385e30d86344cad792d9019a21bc24780f1033e0aac4ee81cb285e2d1209ac567175902560238d87008e019c0f9842b0806021c44780470d8619c4b7f81d6808f025c2f180472832025413e8097069a0be412e967c812b098ca7680a70421011e144809704d2025413480d3000e04dc06a8087111e20bc3e7842b012e099c02383bf026a121cb8d8adb159a23a41198aca808f3474670800701a6021c44787cf0856025c13392c1285e07e45ea892f008d0a2600a8096850b0bd43594269826e1b5c2f18657012e034c2158269063e12c486b4269802a09a2140c4eb0716110c1318975198d04de09b84b101a504de04b8137014e1a0c2f18281069a09740bd80230422083a140c087111e034cadf87cf25824ee48de4137850a025c36b8281026e025c2f1827d069a0be412e84af2cfe5bba142c17b04fb4ee40698087111e1f3c04b83ab08e909a631b80d3010e223cadf81ff08ea025a132c4b90aea11042374137802e0c0c398813684c7096c2c64261ab9e51bc04c40978bd2025c043888f0f9e2c140bd8c072582034a129c54d0079008600f802104ca0a6a123d1b307e90906361886f1daa4c2204cc42b06a202620ebcc9d10dd04d61de8569172903063388fce800b090406080d5026a10ac36b80730cae38a41338015000a0cac0eb8a62848304d406084c101aa1b5c32b841081831b5c03980150182058c0c0ca2300cd030636b842b00e60054192826702c2004c060864f208241dc9a2942b1fd1030603c876309b6030209ac6d700e6197c8cf88a9002a001c09a83690b3261c428791e907ca08fc3378bb2826b005400b919f030208f437d8d23000e04d40334181800e1c1c0758d23026b50643fc81812b62058c4a48051022e4d148388135053908fe003803d010e22443618a730132303cad1855b321e2efa11ec017018908ee4c880f705c908e617e97c6846f32846db8b5d061e592a119c1f9008d08c683b8fe928524102111c1290f01088623097e2841f0d34b71885e840b1a0c2ba80ee83df0aac15a8242823f467c01e408f9cca165c995808f023e143c14285c083cf2ff40948c2283af0584aa341d39dde3ba20e6c221084a03520e0c20f100d06aea90803c8007000c1be41a780060cda0d2c00305b5068e0018c44833b000c231419b80062f42062c0030189064e00182888317000c9b641898006228a0bac0031dd904de001813682bf000c3da4159800626ba0a9c00312c50536001935e828f000cb53413f8006622a097c003311d0486001987c822f000c7c9410f800635f2083c0032eb903fe001975481ef000c49440f58006514a077c003240103b6001923a81d3000ca6f40e580064ffa061c003240502de00191ee8167000c2de40a980061b0203dc3752431004e043888f0f9e034c009807b015202cc05b81f300a24de496080c9018e16e40618a7f0a4633ca061d495002a4ba205bc0b300f64ee41cb40b381661f9c05b801300f602a401680d303e601449089379018e032c0618365292a566c0f0872f0032142c5f985a88187021c44787cf14fe14742778b0a816702dc009807b26c602cc028821124224de47b281e101fe1724a4a8760816702dc009807b26c6034c0618a7f05f20d94233839726c6039405981ff05022aca072c42b010e01a444a87a724c20912061c3970a3a148c6e88db6816f004c03d936301a6021c44787cf258248bc0f983970fce02dc28e85231b6e0a0409040b788ce07fcaab8a3c80f71b5c00983268033000c35d8a088027034c36b831f00f2058403d80130032143c03680730fce642433c92e9286a4dcc24d922d044501b633e892715e6097405188cf15890066287857b28ea021c44787cf003202dc96084b100d902de0018cbd000e021c44691b3111e210c679850d1e9a54e4baa8515099a00f404c8ce50cde1192036c00705e201b200cd475003215ec00380b705e233e468087e710ea25241a9978e816f15eca3a8019000e01b6043888d2366223c3e7830503e61f9c44940198dae178c003857b00d2006432785d9022e021c44a87a7111e1f3c21581ff258209146808217258a22ca00cc5e3010e223c3e7842b0846045c25c81ff321e093400c401381a60c7c0b09475000e01ec03c8069010e22543d3888f0f9e10ac36b841f083a3e5c00985c109f215ec24f807307b6034448c80a3022e01b40ff92c1048a085c680930510e901b600383db01a2246436b8f9700e615ec6fc842b116621d4342835310c608441f280171ec1004e7cb842b002608340368c2d0a2a5abc610406da1be404c87484f10b6e36da009c31f0026249c57983e106e9004e0018f97000e021c44787cf08560f7400b80b7051e246400980350512218c283868500da) (q (ReplayFast.packedGroup 6 0x78a007c01908ce07ec043888f0f9e0c2c18282f305ea1a9435888990fee22348d988950f4e210c3db842b02f60ca42e98679000a0084016844b27720f7c161803d2ab2003c5b98b2517860b54651824906b60d74473809704ea4e048df400f88ce07ec44787cf060a0bcc17a86b1061622643fb8843000a04a40928dc51a3a3734651800f06b60d740df853906421cd42c0402d8032119c0fd8087111e1f3c1858021060a1aac448842b0d862cec64381271daa09cc78181291679008633c85d3000a1f9c3d595968033001423380190fce30ec57493b903e609fc0f39646803300643f780190ba62ba46188f7f06ce5bac611401980ce07cc002846718762ba413f888f0f9e0c2c08c947103cd003661d82d51a6d0016006955f0032001401082ef010e223c3e7812b0d160c12010c005001a17641c9802d0082008406a40418cf629bc132891880430064043800505f20084006802d040a010401d8dc31a3a322404a8b46808310ac28c8040805b006401d800505f20bec01082ef010e223c3e785d91ba6110c04c80d3009e0c1c610812922110086006857515fe0012006c00505f60be41778087111a46cc44788430f9e00642ec84670dae003433d805906f6374c0398443005a00f4010846504de034c1b785772ccd0166002801900b20054215803b0dae358c03a40598d7e1d8a020c03b00e9008601d8c392e2232aa006c00505f20034043888f003200ec67c86ef076d003600c803b2db9002e054849d02860ebc1a6814304ba051a002c00500420164006867b0bb20e4c07f803d299a02a426680870032010400580c7014601ea005c0050042016402080170cf6176407f803d299a02a426680870032002c12e807b800e22348d9888f10861f3c01d900508ca36dc6508b5d025214d2005c0590bb20e4c00680df0cf600f40038087111a46cc44788430856006401d86d701ae527c3428731200a119400540598bb20e4c06480d904ae2b1a020c0050042176433d8393299a001c07f810f0856006436b8041030a016418e822902b2029c03d84b523c901ee2cc81b280b3176407f810f040a01040c280170cf60e4c22594cd07065fa4978805904b6056453780a701aa195c97a992f2b621584118816302dd016600b85d901fe19ac9a198350b81010612e8a1118bd008600285d90032533407f80a9099a00840208007010e223c3e7801900761b5c130807301a605ec13d81791b3d0106043888f0f9e00ec11b40218cf6176401e8007010e006401d8040800b008400285d901fe533405485d90cfa006401e84cd047e001c043803b1b2a01065e18df8800b176407f94cd010e223c3e780190076019c0f9823f000a2d1413d8040800b019c0f98087111e1f3c01d8b45000a0106aaa830a8043006436b86f300e500662ec86d7321219e45ef952b00321f9c0208107015203fc477947305363c840f092e900f6220c0288021026e06ba020c2ef010e223c3e787e703e6180200cc0190cf2021c44787cf0bb2010400f81d10bfe01540f980b50bf201647cb407b8bb21a547d54059897a003433c99092a56016418e822b0c3e0d8425a4059b21201ecc1988cf0349010600c87e717be64242ec804105f6246419e8c92808319e4c84952b0aea3e5c54085d9015206240f0825f3066186c0e684b52f6e319a00ccf970bb201043f3801904120164b6c80ff000e32f417c8087111e1f3c3f381f3055210ac1b3824080b301043f3801900a219e4a958f2101e1006602087e70cf2176400c813501820dca00cc7e703e619e4c84952b01aa021c44b885b111e210c3e78bdf0bb207c400a820711de0e8c195801907d25ecc2268509085e00f42bd845710f6361a020cbdf0bb201640e880410c3628345ef9909006a0cf4bd9404180823f9a02cc059000e003433c952b00fe06bc5778b3506320c6c35f8bd9024257b430d983280ff01fc33c952b00b2001c2ec86d7017e0c9c0dc817b15de03843f385d90cf22cd434d81cd0c3652c44a2831c81c319e457785d90d7e54e40af92cd0fce186ca5880d9299102fe043888f0f9e1b5c05f82ef0fce07cc30240bf863e19e4c8485d901c22cd405f831d019203641628ac681c3016418f87e703e6176407f803d00fe003433c99092a560354070831d0c3e25240e640e18656001c04388990fee22543d3888f105e1f3c215846706a60dd407080f72c7a57545b08db719420f1c48785870b0a07bc1288b8307820ed4182811d05e609e207bc3711b9a0e246a08904817f01643f381f30bb203fc01e80a9099a0b9c03f80070cf254ac06a8087111e1f3c59a94c907460c74c198bc32f5a186c1b893491a8901fe3f3805901ee2f7c33c952b001a13a426480fb00fe032436b8109017e186cc1981e12992220c09bc17b02c60c9a05fc6792a56016400380bf23a6143a09ad2470fcd016633c83b300b103de5ef86792a56003427484c901f601fc36b810901aa119c19581af166a5f2203fd9090bb201fc21d88ee81e313040e640eb805e08e2066d1b7304e33ca060c5f32a02491c07b409780b60b4a04ac1db19bd011e33e829905d20a7a01dc2890856025409a803b012a011c0608cd50dd6025c33e8087111a46cc44788610856011c579825d06a6230c03381f30bd6354c63c8b3c8183001c060803b012a021c44c87f7111e) (ReplayFast.packedGroup 6 0x6fc2b9870b09a60104024805305f205bcc50801b2fbe620200dc01b00623e3a029c9c331410126024817b138606140c185110226043c18e80d90c4204ba024c36506da060a020c46d0aee005402098b928e901062368577002a046400280298052010402480be8053005402980288093080c0df86ed0aae0162014c46d0aee005408c81bf0dda15cc2ab870b0052012402cc21917ed00a6b3886ed0052016417c96a1068e092c10e806680b31bb4679808701163efc0de8189063e016455580f0805304640b88fad0fa200a200dc46d0aee06fc3858015012600ac00d80911256084c03280b500ea042408b884b020d019623686fd09a65db42ea8500807700b422880c101ae00e414183c3000a0384228803b0ba61c2c37e8143034e070c0a98064834f33cc0a9d6852e1a000cb8541438072155c60087e680f70c043f3814303c623ba01dc451007615cc0d9803902a61bb4b1485570dee1f5c0d381af00ca04a403d41af8ba6002cb4687e6834f58a437686f70fae26d4185415388a21c1c2e98573066a16b406b80c1026e29a4009403b88a206cc2b981928073049c09584510072092c12e807f0076054c0d9819381820954016415388a21bf40f8815306a60334390415382c62eea01dc015025500e609581270e1600ec00a80388077174c0234039824e174c095803900fe0be40054039824e04ac10481f3275a10bc2e9845101fe155c37e803903b6078c0a94039a5821f3490f8329007615ec3908353007100ee22b853702e200ea069c3bb01a505de1ec93ce82c307440f181ee81df07e401640d383f25b02059d881030a031c50881c900e5026e04d834f0d02058413180ef01a602cc13040d381361f9c3978f8d12ca170404d826301a503be0d980ee81a70d3c135825f04121a0439781a7035e05dc0698fe70366532c1ec864d073200c4186819284c7026c34085d304c6166c24d891684c7058425b85c082c319540b0426181360d3c13586812a82097c7f383d907b6143a12fc681176205da0b0cf970137097c1028b9902c2001412b81250135097e002812708ce058412b85a508a1026e2e680132a1a1142043c0870136022a12bc8dd0dca058a129cfd7225a09c4869425189220f62126c1e7013a374c0f78253005e61ba120c5750b8908fe1f784aa80df0fbc03740f787de03da11cc3ef07a1035620c80d4846f0fdc06a423387fa0352118c40901a908ae31f80d483f3144c06a41f18a5a15e20c1c52d0305061e2968186830b14b40c2403d8aa200f20f7c5530079079e221803c83c7111c01e41db8a7e00f20ebc58f007905f60be803c83a3138401e41cb89c600f20dfc56f007906ce2b6803c8347136c01e40e581ca068a004c679001106be33e80d0834b0b24097419f8726229a0c5d9090975051e0a3803d0abe03020a3c18b16f2051a0c5c02d0ad203020a3c0a70aca03020a0d0db220e08bc89b40df9c5228c2069c6bb1ef903362d0803c81331a0c0ba4095894e0352033c0df01a6070c066404f80ce02640a3804f02820254338853a800b00146fb4039800a00e2014c005005106260028ac08303001419f4179800a5b820b7c0050675058e002871482c300146fd4147800a1b620a0c00515d904de0028e4c826b001476c412b800a399a093c0051c6d04960028d8e82430014516411d800a42d208cc0050665045e002878e821b00148f64109800a2782083c005123903fe0028a2681ef001429440f1800a3302070c0051a71037e0028d1481af00146d240d3800a365a066c005167d03060028b70817f001457540b5800a25b2053c0051bd9028e0028e00813300146d44095800a373a045c00519ad021e0028c0880ff001467f407b800a338a03ac0051365019e0028cb680cb001458a4059800a2e92027c00516e901260028bfe80830014581403b800a2d32016c0051b95008600281bd1581004e0028c3e801f0be405440078aea062a002c00f002664240168b53000e19f401080050012034c01d87d7113210ac60c403b868a019a016c00f002a008403381f30026034c007867d000a001c004802d17c6306444787cf25820332016c00f0cfa001400980070012008403381f301a618e40038c19111e262c6704021802600843f3800f32124ee4003810d17be23ba010c0050dae19547cb8013801e005c14780d30076021c00a888f0f9e00840098067030207cca0c87f9061655540b18079022e136c1eb4013801e005421580050dae004c327803b2aaa04e400786d7208240bc5598205064d004e0108087111e1f3c00780150856005c00286d7064a00b40b180130c9e112c1f780070076410475e9077165e05043b991970ffa1b440078267007601241e684f30f822682016c00f051e034c002803b0dae04641408161245e0c1c1778acf1622337c7bf8cf3097210b2010c00f002a001436b8653004229ec5248b1d070100860078015004200b422586d7000a194c215803b0082358c0b18e290461010600b867d040a058c714801918a100b636b80050ca60354215803b02725554638904080431b5c0028653001e005c33e80670ff20e0400cce2926c2022a007c0d3001e021c44787cf08ce00ec36b8073186a05ecbde8cf8801f119c00c81fb001e00849dc8087111e1f3c9608cd5162615ac1b34021801e119c00c81fb00ca)))) (q (q (ReplayFast.packedGroup 6 0x192c324803f21a6027c5f28ca71a6a30d443180a3225a427c117802d00020d64be2914c8147001401d80870096192c01f90d317ca30d433e8d35194e1924014816d059e63f41108001005a0244107409f800a00ec2338087265a012c3258649007e434cc2f912d045e31ac000867d00df181c02ac1eb044d012e3738004807f0014996804b22d2027c2878015010e012c8b48029083e45547a9803f2c36459c03f902b02ce13c4553403f807e021c8b3807f00aa015c7eb902b01c613c403794b901ed027e002808723be1bf437d91671c5a0054325802900fe448c8b0809f0336141c8aa846f042204fc02a8363205627f49f5409f841a099c014808722b6171c24283a7042208e40ea81e103be02dc40391190002151c95182ad1ff1012e62b80048053001437380050076021c325802921a6012c173899b225a2c145ad404b800a00a40438ec500964464a72800108ce024601d90d3045e141415d912c809700ec133802921a6021c84a81d908ce027c000805f045e1414896841f298a02448aa915b057e012c1d0914d039e1eb4127409f800a00a40438ec50cfa005c01ac03b1e5100a600280870c9653c4a0c87f9005200d40ef809e8123042c8314029810e02448b3909500f2015402b8f5322aa3f5c014902b01c61cea04dc07f1575026699680048123010c0324087800a00ec043971523be1bec37f80911c52006462880050076021cb8a809123be1bec37f801921a638a4716916705ce0c3c12981f9002a308a00cc019041902460489166810f459c04380919ea606d48aa4087812200140439481265a1b9c98581331ae23f9a048c0050fce04ca045c4a10d39021e8ad9167011a455203fd16702aa418a03dc03b06e2068203bc0891ebd01d631a86eb00ed019e0338cbd0abe047a033c0671b7e00ec68e807503762a9a03ac00506120c8cbb686fb2e2a292421a88b680cf019c6db8005023e1bb4c25862f191a01d42338ef912ad01d60028c8d023e1bb4c25862f01fa00142ba872b047a308a039c017000d019e01d81c31a39019601d843e80b304a4290404f80e212fa021ce2d000901067708921046e3b1a01ecf751ede14c4784403b8dca001201cc095186100c6b9084c0805b119c0ff8cf880431b1437b889f0f8e1f84123400b9eaa455c11b915c800b005400580050042028c22e804080431c3c002804f00810016228807f005a030437780051159002e228802104ce03040708147000a04dcb2b807f021a002c01c80990386029a010c451026e051c00296570085004e65e855b03550016002812b000a049c07f8013006219bc010820704122f7c0328034804300143f38126802711440028021002601fa010c005015a049a009c193024d001602c8013024a0014027807e800b00840098005024a00f4102803b08a200b4038821f018100f6009812500b2002c060807f03020084002802d00e211440b18223043e29d40b6803b013a079c0eb803c80b30084009800508a200b40928071117e00ec060821f0f3a1a9c03f404f82f6002a010c013009e049410280a701823dac010404f80260494016866f08a20304027811d0972019c2e0807f03ae05c4111404f802e0d4c579807f030205d408e4013818200b437a845102c6013c020801300fe174c1788059099e05c40a887850f9a05cc0ca404f88a2030401680ff0cde062c027807e80db5ec41368a9880cf002c393805c80cb174c0f1832d1fce19ac1f483e7176101660d1824c809f013c12a809c809f174cc0b980304aa1f340f392ab0cd6092c12d944302da05840f781cb006900ee07780a6807300e406681a30a1500e601d85ab08a200e40bc80310dde0bc4a9680d7002a00b4069804f09620012027c03b0b56044201dc0a7002a013c01d945e809f029c9f0835301ae06ac2ae84510072095c027801301822be4a27866c80a70eec53a404f814e62cc04d40398072010e020807e8073213c03f403181fe049c09585d3007200c403d807e806300e409584510cde010c06181bf018200c40164043807206ac08e403980861f3400a802d099e04ac093813508a219bc060815100fe043422e811d00720532021c015005a04ac0938451018206bc12a807e80631ca40c880cd2a81008e173836b035229fa00ec98103be0a32005c00b106e09741a696e3095e07cc17c94692d0219f40218005028e0bac5c993cf025a02dc00785d917321144a0c80b300a6079c02781270dd624b2005c2f928d209741a696e30cfa0344005801d006205f401180ab019605da011c67d01a2002c17c9469022a2bcc12e80a506ea01b421e93170cd1002e12e834d0016008c4b38eb880170be412e867d001607a402a820e80a7031c09882108093605c0ac404182f60be4228804100e6004c060846701c204840fd830b0fa61f3c3d387bb0fe2105465180d706a619fc18e8217048618bc9eb4041802a058a014cfd7212a0634815401b805e0bfc90b81e12cfe620200ac0290036005426987e7016e082a014c01b28ea015c3f3401b802a134c23687070dfa155c0df857700361b8c31780411b262c143768dbb0b9600a4054404188da15cc00d86e50dfa5db454340298d7a0be42868c6502bd006e00a8073003600bc00f84d308da00542bb80af016e03a408c8005037e52540c2802880370054269835f08da) (q (ReplayFast.packedGroup 6 0x2f48c294190206010c07293b92b6205ac08a40ed8126026423380bd083e106cbe480ed0051024e05e808b01ba03242338093011e009c0148043099102f604582cb29ca02ac05e86ff0df602b400e807a817b60cc328408b8132022c11681eb01561bec113408b8096022c0498043002a32f420f984f0156026405684210c5e119c65a8df903fe02f45c483fb1da20554032409388ce024c16e80e9813200540218082812738a404c92930052010c05583fb01f9022e23389c5230a5f24074809916f6022c01480930b8e02b4108807b03c2079433e801081d3119cbe489c5020203a2081c09901db010c07641018132010c05586fb0dfa03b4014841b006103b62db8dee81d3000407481b081cb02642338029026613045fd80cb16f6049c03d80e50002012c20d8421036237f4074c1990c1e563a03dc099041a085403d40e5a9ca536c14680aa819702cc025403381561bfc37d804b0166051c23380cb00665f2430f915c819744bc714801921aa0a8404dcb0502b1015602a8a92811f5f249a482dc8063124ca408030811b31548ee850e810737bc0fc8dcc810352042374041877602546db403380fa08cc7aa402f805e3d440da9150805f02342ac8f4e8057009c7aa823122ad009e01b84131e9d007e01e801f0102175c017802b2fce026c0b385fd015e1bec2fd80268057007c019802b1232010405a8160808300f400f8081039900f6001801f008200f4019802b1232020c11283188107010c04c8c548083012c001801f007b03dc0414003802a000a00dc0ed020a03947a540038082023c328801f005600bc4a7801b0bfe1c1c047803d0082032c01983ed039a04040b884c10b861c24074802f003e04f401984670206250400188e4820704440218637062214aa00dc08f0192078400d800516d5006e01e808f0082032c01983ed039a17dc017801f03c200ac4a780c70192130400d80310022079cc40837918b1006e385801b0139040600f802b005e253c06580c70df61bf437f80ef0bfe00c490b812d2e3103a60658033011e0fb408081cc8127104c03e8f508083023c0198380807b00cc01e808f0701009e0138466807b032c019808f07da07340178033003e00ac0478651129e010400a809901ee04ec01e862f01960fb408080fb098205c409b854f0bfe07cc29781028083023c0658033007a0fb462a403d803e00cc0158919011e00bc01e809301d202dcb928650807b031c017811f030e007c00a8111027603bc31780cb0066023c1f680c900561aec02085c30eee090481a85c10e0e0f6407d86510a9e17fc0f9810308ce01ac01e810f0c6e3baa087c089011a054407640418066032c04783ed008216ec0e640418222007c01780150276056c2338a710192023c065803307da0014087978f29b6031c08f81870c5e044c08080fb0e2e010408181fb145d040e0578a7108ce29fc0af80ed06960414072c237227d023e047802b005e007c4c88229020605d40b9810f01320394316871b0a1d05ce07d8101045202d41bc817282eb08a400f80330056246418e4173821e0a5441b820c820708a400f80330056246404781cd063203940b9831d021e031c019802f0056007c11d80af020505ce015801f006624641148319011e0734072802f003e08a4019802b12320c7404781cd24ce26440cf810e821308342354105811a06d47a340ed9e8a44dc2ac913a811f026c37d86ff020a03b407480b70192023c0578526820b026c37f804b020a04246338391071d0426063857c81fb5ed46f740e58c36042407e83eb061a03920b8c67f0ca100ee01d8338811f00ec42f40238076008a002c08f000905be01d820e808f00ec023400d807600320b6c9c70009059ebab800482cb00ec7bd40f981f200120b1c74500090586244800482bf00ec1b54159807631aa0aac1650009054e01d8b9282a300ec5d3414d807629620a4c03b25e1051eb8a8004828700ec47a413f94ae001209bc03b065d04d601d8d22826700ec78a413180762d8a095c03b0291049e4008004824b00ec96f41218076186208ec03b2989046601d92ce822f00ecc2f411580766182089d72900090446ae58004821f00ecbd6410dadae0012085d79100090426b848004820f00eca2d41059cca001207fd545000903f64ef800481ef0c8c00240f18dc20012077c72b0009038e01d8b2881c300ec68e40d78076344a06ac03b1649034e01d8382819b00ec69a40c3807628d2060c03b151102fe01d8d36816b191400240b38c920012057c03b05cd02b632580048157477c00240a98076302a053c03b1819029601d8d2e814700ec69d409f807632fa04dc6e30009024e076818e81230c24002408780ce2d2a03fc08900e20352037d84b000900fe01d8c628053001403f8087007e434c025864b005229c423381ff013500a600280870096192c01f90d3265a119c014806f03fe37e2037c005265a32d4014c0050076119c043932d0096192401f90d3013e07fc048802922d6617c33e912d045e01bc0004091800a00ec043804b0c9600fc86982e713362c1c8964029810e012c01f90d308ce027c342820103ee07f401480930cfa218c051800100be024428291190cce01e420f887903d245548ad87ad020a0e840e740a3800a021c0258649007e005c60d409f800a00ec23380870096) (ReplayFast.packedGroup 6 0x208c3ab80a105aa19cc090802a807b0914b0285930f4a2ff46c995bf02464ee461140319e264d8c4e5841f1f7a43248618f6d218900b6003803308ce02b4001820d015e003c317815d02ae414c015c00302b2523c43487d70616009e583803e801f001c00880330d0e003c0568467015e083400190cb029a05647788467002201a49b189cb083e3f0c87390dd21c6039c22c860f047e58145228822801f001c01986030d0a003c0088001015e03fc0af8fe70cf2174c0dc94810035003e00880330002180c342846701fe01acc198fe70cf2174c0dc94e529023cc43078f72800f00cc3018685001e00a433e801100021c3c11e800714fe0be45798455289a51a41bb825d008247a433494191f12448a003c001047a155c00b80110e1e29c433e80d110c61bac1948359009a001c05698331fce174c5dc81b92902143401586bf09ba068c083804904a20cc2003c0111b92001c018400f88ce00cc000862f0d0a00b4007806b015a005400b804b0086009c01e80cc808700cc000862f0dd6027c67c8ce1132e33540e3800719e5009e035805b0066000431786870daa17340ff92c10fa61f343e7886510d6341c3f885ed00864b641d28235036e02c430a929d0471003e3428033005a0004317870f001e314c01f8359004e012e65386eb002a005c646899718fe001c2c48b00804f00b423388630cfa004430180ad30663f9c2e98bb90372520400a802b191a041c013400f8066119c36a800f009607cc0ff87e70199012e342802d013e119c000862f0c064b0412c87cd0c16341c2668043019a02b43f28fe680874b043e98865291e19c406b801501c2133c01ac09d047900b633e8011289a0d3412e80411d563c5c0ad400f801e004400a8636801f119c13386870d121a1400781f303fe07d401a80410fce00b2020c67d04ba05ba01ac359177606dc0e2824b170260cc505400f802a00cc317846706161f4c3d38245042e09243438267006a19f400886030d0a04e400780ad1fce174c0dc948103a5003e007803d83762da2007c2cf06161f4c4328011006618bca47806503762c4c17c800e806f3c3c3078f1a806b2a64bd8825905ae06dc0ee403380de00c6008806480530044060402780d601da000c0f1000100960338ae08047038422f8c22803f3bac81182352031007600080f7000a0192008c0f70001003e077866f01ea427ca34944504ba50640d68f88801b04e41338637001a003c00880af08be119c00e820d0006403200ec16d00d63b8c2c187e6802304ac007c065001a119c16a8a7103f618dc1338139001e05b4008400f801a119c16a8a7103f618dc1338139001e004610680af2019003e0028a7104ce18dc23381fb06161f5441a800d05aa04e40578e3b201a160c7718a4100ce07ec2b48831158601b42e98a7f001e133427b81b509f50036060812b08ce04e431b803f04ce07ec18587d310ca0044085816d015e0834806800d2c0e0562008c30b0faa20d40708089120a047a005c1652715000e5f2837e8003000c00080ab0dfe026400e984f0046002c065812f0d7e004418b400b8016007c0a3820d0049007e011801d309e000c00080ab0dfe012c0218015013208b4328803d003e477400897f0804b002c00e8043013200940468028804b051c057803300fa44ac04d90d08017008c00080ab0dfe1bec02580250166002c08e894901bd0096a6d8034801700740054023855e007602580010c3e03aca728225000602ac37f86fb0132004409f82bd00460074056803080470004055804b0c3e026437f800301d6004409f94e52dc608940018015017605fc0b480228023539416481a50626034c0d19881068d000e00080ab0df6026402580d90006187ca7284350021000ebdb890c8003000c0a4819701b60364025862f0132010c00a80250dd6119c000805f004e032c093869d006e5f240d882b5007200a420d8984807303cc2db84831b6e37a46f1899704ed00de0018467004e012c20f802baf6e5e3a013c0030292031c05586fb00861ebc0478029004e38a401b93491461000e001802b0096107c4c2402f9b76255c2e68cac8057000c093807908ce46143fc80ab0df61bfc01581350086019418c8363123100ae001812700f20422001c07901561bf437d8043007200ac0148003005e0422001c02b005202ac37d80430062002c24984c901f6000c518821100ae05ac0324031808600ac01480ab0dfa1bec017c1470062002e017800a8073026403c80ab0df638a401b8a312692032441b80d3063500de05586fb00961bf40219865002a00dc1068051003e082a01bc015008602ac37d804b0dfa619401480391c520fec16887e7006d00e604a80390082029423382d5225100de23382dd0b1600dc8674079813201ea012c09900f20094065814902a602bc05580170df601ec7cf8a4a80f70c6cb548124804b026407480151b9a00940a3807b1bf1009604c80431bde01e40a180292f6a02ac37e86fb01d2045c0158dfd010204640124079813201e402580b3015603bc00a81471bf2020c6e6807b80e2455a03cc0991bfa012c0458467017a024c05680ed00f20b74be4802500a208441668315016d01e604980ad00f602f404580dd01b2032407280ab0df61bfc2a58079019e0a3446f831a819f033c3fc8c4a81cb024c056809908ce))) (q (ReplayFast.packedGroup 5 0x139c18587cd00361b541428012803700cc0008def188201cc5c4401980061514233400b83fe02e2004c0050c6a07fcadf81450b9a0024b03811b07720f14a83830b0faa20d448284f709a2002c009c8b110da001c38986110c26122c030821b038208e2005c0330002369c01a8c408013219c43488350fae593a002c6350b9a01c41cd400388ce000c0198013016a32b2001c003000a02446534005804232840028009000e32d2004c0230042328400286030032000c0198ca7004e1a040088a7101f201ac0048f830016006c7af4023804232840028603003232d4003801114e201ac011811711da3e0a011d1490a7a3d2a010c1ed007d00660198013002a02b40088a7914e1004e6538003802a008401b80190b2202bc2f1820d007e053c01980010c5e000c65a90cb1cba00140098ca1005e058c0fc4021806e006405785e3041a00fc0a780330002000c010816300e2430a010c033007e00640a780af0bc6083400190cb0dd600dc2c8862f005e13b48614019802a00c400c8685000e32b4010803918a61aa400a8683191a00fcc68941f049610bc0f380231601008600a8c8d006600040038cad02c601c401f86eb0c5e178c5a28c7f0ace19f401c802118a5006600a8c8d00621c3c3758033000218bc36285e30032314c00d803d02c601c40208b4518fe159c32c40418066000402080731941010600a8c8d0066000401f823d013a0a44580403d802a00c4646803f0dd600cc31785e30ca232b44cb8c7f021a2a9200cc015191a1bac01980010c5e0064656899718fe01745808ca1037a00445384019802a323437580330002058c03880330002058c1a6862f0bc619f4062825d305217642ab861b008e19ac0f9801923ea07340ce8d5280731a140039829195900de00a8c8c8063007465a402d816600ca015c015010d008e267839c803732d4143803e801f08ac02740078066001c007802b00220004301868508ce02bc07f98331fce19e42e981b929ca520400d806b011200b400a8022805b5634792401b815e057c00d402b801e001c00880330c5e1a1c34486eb015a119c0158a7114c200a455d8d8112ae0d0403a84cb0b6a0d7404b402b800e00cc23380ad00060834057800f00221a1c34486eb005605740168d93277200c409c900c806300cc05680070dd61a243438011001e00ac0168d930262119c00082d5038e3e1c618402b88ce02b4001820d015e18bc301803102b200f402f82170c1e010401b841b1e3a3c64021802b1dbe04c46c993b9149a06dc01c404389e200540a8404188ce02b4001820d015e18bc9b189cb083e3f04870814101ce05640228459047e) (q (ReplayFast.packedGroup 4 0x44520400d80d601fa005c015197a119c0088009802a021c00a80030c6e003a003c003019a119c0038033002a038431780b300e2131c06a4007817e0016003800500160332003c01d001a002c003814b0051001e00a800300160384094846700121a0404886030272005c00980070145005e00a80e101120302009d043022e35c402a8085003d003600a84670122002c070860300220074061803b0272038c0358089000e3bac29e904280170044006800b000a2da2006c00b1482003400a80910112021a006c01508ce00cc00486810122002c0018a4100d6019407c81391dd6048c015400b802a001400880030012119c09c801d001606ec55d400b802a019c094800b03762b0a005c0910d0200cc03280f90c06001c0059043022e015400f400b80021a04301808911c6005c08f8bf9153a014c3158a7e8013119c00a800900220032004c0a715d200540048091004a02bc0018129002204e400597a52045002e0dd814c801300440028ae7015206ec52f4005800a00aa000c00100650016008800300b2000c2338005003a07fc2ce800b0c6a07fcadf85cd0de2299c007830b07720f143e6800900222b0a004c6d500261b2417a84d10d6500160018467001618d40ff95bf0b9a1b2400e80050012145c00c960700c6046c37883b9078a) (ReplayFast.packedGroup 2 0xe000401680050006004455e4007800e0244000c011000200cc05a8005157a000401980b5000a02fc001c1bb16d900060088015000600042338c87001100060008003800e2da40dd80111575000600080150016000c2338a6b094a021c019862f00e2131c2438811001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39604 : (runProg 6 (evenMask 217) (s39604,get4 s39604 0) p39604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7059,(R u1 Z3 1)⟩,⟨Z880,Z4651,Z880,Z880⟩,⟨Z1827,(R Z5207 u90 90),Z1827,Z1827⟩,⟨(R Z2612 u98 98),(R (R Z5872 u56 56) u120 120),(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R Z190 u84 84),Z3825,Z7320,(R Z190 u84 84)⟩,⟨Z1105,Z4824,Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z5371 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),Z6486,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4082 u78 78),(R Z7594 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5585 u56 56) u120 120),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3204 126),Z6765,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4285 u90 90),(R Z7791 u108 108),(R Z647 u78 78)⟩,⟨(R u91 Z1598 91),(R Z5066 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2409,Z5710,Z2409,Z2409⟩,⟨Z3445,(R Z6879 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7118 u28 28),(R u65 Z23 65)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨Z1863,Z5271,Z1863,Z1863⟩,⟨Z2655,Z6030,Z2655,Z2655⟩⟩,⟨⟨Z270,Z3874,(R Z7375 u98 98),Z270⟩,⟨Z1128,Z4861,Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6594,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,(R Z4124 u84 84),(R Z7665 u98 98),Z453⟩,⟨(R u91 Z1427 91),(R Z4985 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2260,Z5616,Z2260,Z2260⟩,⟨(R (R Z3260 u123 123) u125 125),Z6804,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4376,(R Z7828 u108 108),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5108 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2439 107),(R (R Z5744 u56 56) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,Z6899,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7168 u108 108),(R u1 Z40 1)⟩,⟨Z989,(R (R (R Z4748 u56 56) u78 78) u120 120),Z989,Z989⟩,⟨(R u117 Z1903 117),(R (R Z5311 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2686,Z6146,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z317 7),(R Z3976 u78 78),Z7513,(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z4901 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),Z5519,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6702,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7719 u108 108),(R Z514 u27 27)⟩,⟨(R Z1495 u125 125),(R Z5011 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2328,Z5655,Z2328,Z2328⟩,⟨Z3328,(R Z6829 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z773 16),Z4443,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1727,(R Z5141 u84 84),Z1727,Z1727⟩,⟨(R (R Z2502 u80 80) u108 108),Z5777,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3543,Z6952,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R (R Z7244 u75 75) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4781 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,(R Z5347 u90 90),Z1949,Z1949⟩,⟨(R u117 Z2761 117),(R Z6370 u98 98),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,(R (R Z4039 u56 56) u120 120),Z7547,Z334⟩,⟨Z1210,(R Z4927 u78 78),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R (R Z5548 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3115,Z6735,Z3115,Z3115⟩⟩,⟨⟨Z586,Z4232,(R Z7754 u28 28),Z586⟩,⟨(R Z1578 u27 27),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2360 62),Z5685,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z6854,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1796 107),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5838,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R Z7009 u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7066,(R u1 Z7 1)⟩,⟨Z909,Z4676,Z909,Z909⟩,⟨Z1831,Z5233,Z1831,Z1831⟩,⟨Z2623,Z5958,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R Z7333 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R Z4835 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5376 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z6506,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),(R Z4090 u78 78),Z7613,(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R Z4968 u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z5595 u56 56) u120 120),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3208 126),Z6772,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 Z653 16),(R Z4291 u90 90),(R (R Z7799 u98 98) u108 108),(R u16 Z653 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5072 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z5715,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3456,Z6887,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,(R Z7131 u28 28),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R (R Z4726 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5286,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2663 u123 123),Z6055,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z294 u78 78),Z3878,(R Z7393 u108 108),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),Z4866,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5406 u90 90),Z2052,Z2052⟩,⟨(R u57 Z2943 57),(R Z6626 u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z459,(R Z4138 u84 84),(R (R Z7689 u28 28) u98 98),Z459⟩,⟨Z1447,(R Z4990 u78 78),Z1447,Z1447⟩,⟨(R Z2266 u43 43),Z5631,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3294 126),Z6809,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4400,Z7846,(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5117 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,Z5752,Z2451,Z2451⟩,⟨Z3517,(R Z6906 u75 75),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7176 u75 75),(R u1 Z44 1)⟩,⟨(R Z996 u28 28),(R (R Z4752 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1919,(R Z5330 u90 90),Z1919,Z1919⟩,⟨Z2700,Z6162,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z321 71),(R Z3986 u90 90),Z7517,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),Z5527,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6717,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4188 u84 84),(R Z7729 u108 108),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1499 u125 125),(R Z5016 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z5661,Z2336,Z2336⟩,⟨Z3351,Z6834,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4459 u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1735,(R Z5147 u84 84),Z1735,Z1735⟩,⟨(R (R Z2506 u80 80) u108 108),Z5782,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3548,(R Z6967 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3783,(R (R Z7261 u75 75) u108 108),Z141⟩,⟨Z1077,(R Z4791 u90 90),Z1077,Z1077⟩,⟨Z1960,(R Z5353 u90 90),Z1960,Z1960⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6386 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4049 u78 78) u84 84),Z7559,(R u7 Z338 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z4934 u56 56) u78 78) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2140,Z5560,Z2140,Z2140⟩,⟨(R Z3123 u108 108),Z6741,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R (R Z4243 u56 56) u120 120),(R Z7761 u28 28),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1582,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1582,Z1582⟩,⟨(R u62 Z2367 62),Z5691,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,(R (R Z6859 u98 98) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),Z4567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),(R Z5181 u84 84),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2581,(R (R Z5844 u56 56) u120 120),Z2581,Z2581⟩,⟨Z3610,(R Z7032 u108 108),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3653,(R Z7091 u108 108),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4684 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1835,(R (R Z5255 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2634,Z5986,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,Z7347,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z4839,Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R Z5381 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2862 117),Z6530,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4096 u78 78),(R Z7633 u28 28),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),(R Z4973 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z5602,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3231,Z6794,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z665 16),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7809 u98 98),(R u16 Z665 16)⟩,⟨Z1643,(R (R Z5078 u84 84) u90 90),Z1643,Z1643⟩,⟨Z2429,(R (R Z5729 u56 56) u120 120),Z2429,Z2429⟩,⟨Z3471,(R Z6891 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7141 u108 108),(R u65 Z32 65)⟩,⟨Z973,(R (R Z4735 u78 78) u90 90),Z973,Z973⟩,⟨Z1873,(R (R Z5295 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2668,Z6094,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R Z7497 u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z4882,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2056 u56 56),(R Z5411 u90 90),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2947 57),(R Z6674 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z470,(R Z4150 u84 84),(R Z7695 u28 28),Z470⟩,⟨(R Z1470 u30 30),(R (R (R Z4999 u56 56) u78 78) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z5636,Z2310,Z2310⟩,⟨(R Z3315 u120 120),(R Z6814 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z751 71),Z4414,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5127 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u16 Z2461 16),Z5766,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3524,(R Z6922 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R Z7203 u75 75),(R u65 Z64 65)⟩,⟨(R Z1046 u53 53),(R Z4761 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1930,(R Z5335 u90 90),Z1930,Z1930⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6190 u75 75),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4006,(R Z7524 u28 28),(R u71 Z326 71)⟩,⟨Z1184,(R (R Z4911 u78 78) u84 84),Z1184,Z1184⟩,⟨(R u57 Z2093 57),Z5534,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3019 57),Z6722,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z550,Z4207,(R (R Z7741 u28 28) u98 98),Z550⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5029 u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2345 u125 125),Z5666,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,(R Z6841 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z783 16),Z4486,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1787 u43 43),(R Z5152 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2535 121),Z5817,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z6990,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3799,(R Z7273 u75 75),Z164⟩,⟨Z1088,(R (R (R Z4796 u56 56) u90 90) u120 120),Z1088,Z1088⟩,⟨(R Z1972 u98 98),(R Z5361 u90 90),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u62 Z2789 62),Z6406,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4058 u78 78) u90 90),(R Z7584 u108 108),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1242 57),(R (R Z4939 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z5566,Z2151,Z2151⟩,⟨(R u62 Z3181 62),(R Z6750 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z609,(R Z4259 u90 90),(R Z7766 u28 28),Z609⟩,⟨Z1588,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1588,Z1588⟩,⟨(R u126 Z2382 126),Z5696,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z6864,Z3422,Z3422⟩⟩,⟨⟨Z859,Z4584,Z859,Z859⟩,⟨Z1819,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1819,Z1819⟩,⟨Z2586,Z5852,Z2586,Z2586⟩,⟨Z3615,(R Z7040 u75 75),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R Z7103 u108 108),(R u65 Z19 65)⟩,⟨Z918,(R (R Z4698 u56 56) u120 120),Z918,Z918⟩,⟨Z1844,(R (R Z5265 u56 56) u120 120),Z1844,Z1844⟩,⟨Z2643,Z6010,Z2643,Z2643⟩⟩,⟨⟨Z247,Z3864,(R Z7360 u28 28),Z247⟩,⟨Z1124,Z4849,Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z5395 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2866 117),(R (R Z6554 u28 28) u108 108),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z440,(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7647 u28 28),Z440⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z4980 u78 78),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2256,Z5610,Z2256,Z2256⟩,⟨Z3247,(R Z6798 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4311 u90 90),(R Z7815 u98 98),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1656 u80 80),(R (R Z5086 u84 84) u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2434 107),Z5737,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R Z7154 u108 108),(R u1 Z36 1)⟩,⟨Z980,(R Z4741 u78 78),Z980,Z980⟩,⟨(R Z1897 u53 53),Z5302,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2675,Z6126,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z310 7),Z3895,(R Z7508 u108 108),(R u7 Z310 7)⟩,⟨Z1151,Z4888,Z1151,Z1151⟩,⟨Z2067,Z5510,Z2067,Z2067⟩,⟨(R u121 Z2953 121),(R Z6691 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4168 u84 84),(R Z7707 u98 98),(R (R Z489 u78 78) u90 90)⟩,⟨Z1484,(R Z5005 u78 78),Z1484,Z1484⟩,⟨Z2320,(R (R Z5650 u56 56) u120 120),Z2320,Z2320⟩,⟨Z3321,Z6818,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z768 16),Z4427,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1720,(R Z5133 u84 84),Z1720,Z1720⟩,⟨(R Z2475 u64 64),Z5772,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3530,Z6926,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7216 u75 75),Z88⟩,⟨Z1054,Z4771,Z1054,Z1054⟩,⟨Z1937,(R Z5342 u90 90),Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6350,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4019,(R Z7535 u108 108),(R u71 Z330 71)⟩,⟨Z1203,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z5541,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),Z6729,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u16 Z557 16),Z4215,(R (R Z7746 u28 28) u98 98),(R u16 Z557 16)⟩,⟨Z1557,(R Z5034 u78 78),Z1557,Z1557⟩,⟨(R u62 Z2351 62),Z5671,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z6847 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4515,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z5166 u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5825 u56 56) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3589,(R (R Z6997 u28 28) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z182,Z3818,(R Z7290 u75 75),Z182⟩,⟨(R Z1101 u30 30),Z4816,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1976 u98 98),(R Z5366 u90 90),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6430,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4071 u78 78),(R Z7590 u28 28),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4944 u78 78) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2160,(R (R Z5574 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u126 Z3200 126),(R (R Z6756 u75 75) u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z621,(R Z4274 u90 90),(R Z7778 u108 108),Z621⟩,⟨(R u91 Z1592 91),(R Z5061 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2396 u78 78),(R (R Z5705 u56 56) u120 120),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3428,(R Z6870 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z873,(R (R Z4639 u56 56) u120 120),Z873,Z873⟩,⟨Z1823,(R Z5198 u90 90),Z1823,Z1823⟩,⟨(R Z2607 u98 98),(R (R Z5861 u56 56) u120 120),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3620,Z7054,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7060 u98 98),(R u1 Z4 1)⟩,⟨Z882,Z4652,Z882,Z882⟩,⟨Z1828,Z5224,Z1828,Z1828⟩,⟨Z2613,Z5947,Z2613,Z2613⟩⟩,⟨⟨(R Z191 u84 84),Z3830,(R Z7322 u28 28),(R Z191 u84 84)⟩,⟨Z1106,Z4825,Z1106,Z1106⟩,⟨(R u7 Z1987 7),(R Z5372 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),(R Z6494 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4083 u78 78),(R Z7595 u28 28),(R Z386 u80 80)⟩,⟨Z1296,(R (R Z4950 u78 78) u90 90),Z1296,Z1296⟩,⟨(R Z2187 u98 98),Z5586,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3205 126),Z6766,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4286 u90 90),(R Z7792 u108 108),(R Z649 u78 78)⟩,⟨Z1603,(R Z5067 u84 84),Z1603,Z1603⟩,⟨Z2411,Z5711,Z2411,Z2411⟩,⟨Z3446,(R Z6880 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7124 u108 108),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),(R (R Z4722 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5274 u56 56) u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2658,Z6046,Z2658,Z2658⟩⟩,⟨⟨Z271,Z3875,Z7378,Z271⟩,⟨Z1129,Z4862,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5401 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z6602 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,(R (R Z4127 u84 84) u90 90),Z7668,Z456⟩,⟨(R u91 Z1430 91),(R Z4986 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2261,Z5625,Z2261,Z2261⟩,⟨(R (R Z3263 u123 123) u125 125),Z6806,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4383,Z7836,(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),Z5746,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,Z6900,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7169 u108 108),(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R Z4749 u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1905 117),Z5312,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2689 u56 56),Z6150,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3978 u84 84),(R Z7514 u98 98),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z4902 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,Z5520,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6710,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7723 u108 108),(R Z515 u43 43)⟩,⟨(R Z1496 u125 125),(R Z5013 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z5656,Z2330,Z2330⟩,⟨Z3333,Z6830,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z774 16),Z4448,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1729,(R Z5142 u84 84),Z1729,Z1729⟩,⟨(R (R Z2503 u80 80) u108 108),Z5778,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3545,(R Z6955 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R (R Z7252 u28 28) u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4785 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1952,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2764 117),Z6374,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4040 u56 56) u120 120),(R Z7548 u108 108),(R u7 Z335 7)⟩,⟨Z1222,(R Z4929 u78 78),Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z5549,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6737,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4234,(R (R Z7755 u28 28) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R Z1579 u27 27),(R Z5040 u78 78),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 Z2362 62),Z5687,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z6856 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),Z4559,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5176 u84 84),Z1797,Z1797⟩,⟨Z2560,(R (R Z5840 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3606,(R Z7014 u98 98),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7082,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4681 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1832,Z5241,Z1832,Z1832⟩,⟨Z2626,(R Z5962 u75 75),Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,Z7337,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,Z4836,Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R Z5377 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6514,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4091 u78 78),(R Z7614 u108 108),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4969 u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z5596,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 Z3209 126),Z6773,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z654 16),(R Z4292 u90 90),(R Z7801 u98 98),(R u16 Z654 16)⟩,⟨Z1633,(R (R Z5074 u84 84) u90 90),Z1633,Z1633⟩,⟨(R Z2426 u43 43),Z5716,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,Z6888,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7132 u28 28),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R (R Z4727 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1869 u108 108),(R (R Z5289 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2664 u123 123),Z6058,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R Z295 u78 78),Z3879,(R Z7394 u108 108),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),Z4867,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R Z5407 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2944 57),Z6634,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z460,(R Z4140 u84 84),(R Z7690 u28 28),Z460⟩,⟨Z1461,(R Z4992 u78 78),Z1461,Z1461⟩,⟨(R Z2267 u43 43),Z5632,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3302 126),(R Z6810 u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4404,(R Z7849 u108 108),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5120 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z5761,Z2454,Z2454⟩,⟨Z3519,(R (R Z6913 u75 75) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R Z7179 u75 75),(R u1 Z45 1)⟩,⟨Z1023,(R Z4755 u84 84),Z1023,Z1023⟩,⟨Z1924,(R Z5332 u90 90),Z1924,Z1924⟩,⟨Z2706,Z6163,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),(R Z3988 u90 90),(R Z7518 u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z4907 u78 78) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),(R (R Z5529 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6718,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,(R Z4190 u90 90),Z7730,Z546⟩,⟨(R u126 Z1530 126),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z5662,Z2339,Z2339⟩,⟨Z3352,(R Z6835 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z779 16),Z4467,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1736,(R Z5149 u84 84),Z1736,Z1736⟩,⟨Z2507,(R (R Z5786 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3550,(R Z6978 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z161,Z3784,(R Z7263 u75 75),Z161⟩,⟨Z1079,(R Z4792 u90 90),Z1079,Z1079⟩,⟨Z1965,(R Z5356 u90 90),Z1965,Z1965⟩,⟨(R (R u117 Z2770 117) u125 125),Z6390,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4055 u78 78),(R Z7562 u108 108),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4935 u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2143,(R (R Z5563 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6744 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4246,(R Z7762 u28 28),(R (R Z598 u80 80) u108 108)⟩,⟨Z1583,(R Z5046 u78 78),Z1583,Z1583⟩,⟨(R u62 Z2368 62),Z5692,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,(R Z6861 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4578 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),(R Z5182 u84 84),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2582,Z5846,Z2582,Z2582⟩,⟨Z3611,Z7034,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,Z7093,(R u1 Z16 1)⟩,⟨(R Z915 u90 90),Z4688,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1836,Z5258,Z1836,Z1836⟩,⟨Z2635,Z5994,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R Z7349 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z4842,Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z5390 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2863 117),(R (R Z6538 u28 28) u98 98),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4097 u78 78),Z7636,(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2253,(R (R Z5605 u56 56) u120 120),Z2253,Z2253⟩,⟨(R Z3232 u64 64),Z6795,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z667 16),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7810 u98 98),(R u16 Z667 16)⟩,⟨Z1650,(R (R Z5080 u84 84) u90 90),Z1650,Z1650⟩,⟨Z2430,Z5732,Z2430,Z2430⟩,⟨Z3472,Z6892,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7143,(R u65 Z33 65)⟩,⟨Z974,(R Z4737 u78 78),Z974,Z974⟩,⟨Z1893,Z5297,Z1893,Z1893⟩,⟨Z2669,Z6114,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7499,(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z4883,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2057,Z2057⟩,⟨(R u57 Z2948 57),Z6678,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z481,(R Z4151 u84 84),(R Z7696 u28 28),Z481⟩,⟨(R Z1471 u30 30),(R Z5000 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,Z5637,Z2316,Z2316⟩,⟨Z3317,Z6815,Z3317,Z3317⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4416,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1706 u98 98),(R Z5128 u84 84),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u16 Z2463 16),Z5768,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3525,Z6923,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7204 u75 75),(R u65 Z66 65)⟩,⟨(R Z1049 u53 53),(R Z4762 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1931,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1931,Z1931⟩,⟨(R Z2716 u84 84),(R (R Z6218 u75 75) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),Z4010,(R Z7526 u28 28),(R u71 Z327 71)⟩,⟨Z1187,(R (R Z4913 u78 78) u84 84),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5535,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),(R Z6723 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u16 Z551 16),Z4208,(R (R Z7742 u28 28) u98 98),(R u16 Z551 16)⟩,⟨Z1553,(R Z5030 u78 78),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z5667,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,(R Z6843 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4502 u56 56) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1788,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5818,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,(R (R Z6993 u28 28) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z165,Z3811,(R (R Z7274 u75 75) u108 108),Z165⟩,⟨Z1095,(R Z4797 u90 90),Z1095,Z1095⟩,⟨(R Z1973 u98 98),(R Z5362 u90 90),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u62 Z2790 62),(R Z6410 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4059 u78 78) u90 90),Z7586,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1244 57),(R (R Z4940 u78 78) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2154,(R (R Z5569 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u62 Z3182 62),(R Z6751 u75 75),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z615,(R Z4263 u90 90),(R (R Z7772 u98 98) u108 108),Z615⟩,⟨Z1589,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1589,Z1589⟩,⟨(R u126 Z2386 126),(R (R Z5699 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z6865 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z864,Z4587,Z864,Z864⟩,⟨Z1820,(R Z5192 u84 84),Z1820,Z1820⟩,⟨Z2590,(R (R Z5854 u56 56) u120 120),Z2590,Z2590⟩,⟨Z3616,(R (R Z7043 u28 28) u75 75),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7105,(R u65 Z20 65)⟩,⟨Z921,(R (R Z4699 u56 56) u120 120),Z921,Z921⟩,⟨Z1850,Z5266,Z1850,Z1850⟩,⟨Z2645,(R Z6014 u108 108),Z2645,Z2645⟩⟩,⟨⟨Z267,Z3866,(R Z7366 u108 108),Z267⟩,⟨Z1125,Z4852,Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R Z5396 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,(R Z6562 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z447,(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R Z7648 u28 28) u108 108),Z447⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z4981 u78 78),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2257,Z5611,Z2257,Z2257⟩,⟨Z3257,Z6799,Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4312 u90 90),(R Z7817 u98 98),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1657 u80 80),(R (R Z5087 u84 84) u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2435,(R (R Z5740 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3500,Z6896,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,Z7158,(R u1 Z37 1)⟩,⟨Z982,(R Z4743 u78 78),Z982,Z982⟩,⟨Z1899,(R (R Z5304 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2680,Z6127,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R Z3898 u78 78),Z7509,(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R Z4891 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z5511,Z2069,Z2069⟩,⟨(R u121 Z2961 121),(R Z6694 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4172 u84 84),(R (R Z7708 u98 98) u108 108),(R Z490 u90 90)⟩,⟨Z1485,(R Z5006 u78 78),Z1485,Z1485⟩,⟨Z2321,(R (R Z5651 u56 56) u120 120),Z2321,Z2321⟩,⟨Z3322,Z6820,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z770 16),Z4431,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1723,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1723,Z1723⟩,⟨Z2482,Z5773,Z2482,Z2482⟩,⟨Z3531,(R Z6928 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R (R Z7217 u28 28) u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),Z4773,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,(R Z5344 u90 90),Z1942,Z1942⟩,⟨(R u117 Z2755 117),Z6358,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4022,(R Z7539 u98 98),(R u71 Z331 71)⟩,⟨(R Z1205 u56 56),(R (R Z4920 u78 78) u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5543,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6731 u75 75),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z559 16),Z4223,(R Z7749 u28 28),(R u16 Z559 16)⟩,⟨Z1562,(R Z5035 u78 78),Z1562,Z1562⟩,⟨(R u62 Z2354 62),Z5680,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,Z6849,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z821 1),Z4523,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1792,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1792,Z1792⟩,⟨(R u121 Z2547 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z6999 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z185,Z3821,Z7308,Z185⟩,⟨(R Z1102 u30 30),Z4818,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,(R Z5367 u90 90),Z1977,Z1977⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6434 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4072 u78 78),(R Z7591 u28 28),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4945 u78 78) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2161,Z5575,Z2161,Z2161⟩,⟨(R u126 Z3201 126),(R Z6757 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z641,(R Z4275 u90 90),(R Z7783 u108 108),Z641⟩,⟨Z1594,(R Z5062 u84 84),Z1594,Z1594⟩,⟨Z2401,(R (R Z5706 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3430,(R Z6874 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z875,(R (R Z4640 u56 56) u120 120),Z875,Z875⟩,⟨Z1824,(R Z5201 u90 90),Z1824,Z1824⟩,⟨Z2608,(R (R Z5866 u56 56) u120 120),Z2608,Z2608⟩,⟨Z3632,Z7055,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7061,(R u1 Z5 1)⟩,⟨Z887,(R (R Z4662 u56 56) u120 120),Z887,Z887⟩,⟨Z1829,Z5227,Z1829,Z1829⟩,⟨Z2619,Z5954,Z2619,Z2619⟩⟩,⟨⟨(R Z192 u84 84),Z3833,(R Z7328 u108 108),(R Z192 u84 84)⟩,⟨Z1107,Z4828,Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R Z5374 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6498,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4084 u78 78),(R Z7596 u28 28),Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4951 u78 78) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5588,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 Z3206 126),Z6767,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4287 u90 90),Z7794,(R Z650 u78 78)⟩,⟨Z1606,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1606,Z1606⟩,⟨Z2415,Z5712,Z2415,Z2415⟩,⟨Z3451,(R Z6884 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7126,(R u65 Z26 65)⟩,⟨(R Z943 u27 27),(R (R Z4723 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5275,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2660 u123 123),Z6050,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z289,Z3876,(R Z7379 u108 108),Z289⟩,⟨(R u7 Z1132 7),Z4863,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5402 u90 90),Z2030,Z2030⟩,⟨(R u57 Z2941 57),(R (R Z6614 u98 98) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z457,(R (R Z4128 u84 84) u90 90),(R Z7683 u108 108),Z457⟩,⟨Z1439,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1439,Z1439⟩,⟨Z2262,(R (R Z5629 u56 56) u120 120),Z2262,Z2262⟩,⟨(R u126 Z3291 126),Z6807,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4391,(R Z7838 u108 108),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R Z5113 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2444 107),(R (R Z5750 u56 56) u120 120),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3509,(R Z6903 u75 75),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7170,(R u1 Z42 1)⟩,⟨(R Z994 u28 28),(R Z4750 u78 78),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u117 Z1911 117),(R Z5327 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2694,(R Z6154 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z319 71),Z3982,Z7515,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z4903,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),Z5522,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6713,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4184 u84 84),(R Z7727 u108 108),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1497 u125 125),(R Z5014 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z5657,Z2332,Z2332⟩,⟨Z3337,(R Z6831 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z775 16),Z4452,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1732,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1732,Z1732⟩,⟨(R Z2504 u80 80),(R (R Z5780 u56 56) u120 120),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3546,Z6957,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z4786 u90 90),Z1070,Z1070⟩,⟨Z1953,(R Z5350 u90 90),Z1953,Z1953⟩,⟨(R (R u117 Z2766 117) u125 125),Z6379,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4042,Z7555,(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1229 u84 84),(R Z4930 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z5550,Z2136,Z2136⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6738 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z4236,(R Z7757 u28 28),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u91 Z1580 91),(R Z5041 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 Z2364 62),Z5688,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,(R Z6857 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z847 65),Z4562,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1799 107),(R Z5178 u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2576,Z5841,Z2576,Z2576⟩,⟨Z3608,Z7017,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7084,(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4682 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R (R Z5244 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2630,Z5974,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7339 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z4837,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u56 56),(R Z6518 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4092 u78 78),(R Z7623 u108 108),(R u65 Z418 65)⟩,⟨(R u91 Z1368 91),(R Z4971 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),Z5598,(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6775 u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z657,(R Z4296 u90 90),(R Z7806 u98 98),Z657⟩,⟨Z1637,(R (R Z5075 u84 84) u90 90),Z1637,Z1637⟩,⟨(R Z2427 u43 43),Z5725,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3469,Z6889,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R (R Z7133 u28 28) u108 108),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z4733 u78 78) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5292,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2665 u123 123),Z6079,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z296,Z3880,Z7490,Z296⟩,⟨(R u7 Z1141 7),(R (R Z4880 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),(R Z6638 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,(R Z4144 u84 84),(R Z7692 u28 28),Z461⟩,⟨Z1464,(R Z4995 u78 78),Z1464,Z1464⟩,⟨Z2295,Z5633,Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z6811,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4411 u56 56) u120 120),(R Z7851 u108 108),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5121 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u16 Z2458 16),Z5762,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3521,Z6918,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R Z7182 u75 75),(R u65 Z62 65)⟩,⟨Z1034,(R Z4756 u84 84),Z1034,Z1034⟩,⟨Z1925,(R Z5333 u90 90),Z1925,Z1925⟩,⟨(R Z2713 u120 120),Z6166,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3996,Z7520,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z4908 u78 78) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z5530,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6719,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4191 u90 90),(R Z7736 u28 28),(R u16 Z547 16)⟩,⟨(R u126 Z1535 126),(R Z5019 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z5664,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z6837,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z780 16),Z4469,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1738,(R Z5150 u84 84),Z1738,Z1738⟩,⟨(R u57 Z2509 57),(R (R Z5787 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6980,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z162,Z3786,(R (R (R Z7268 u75 75) u98 98) u108 108),Z162⟩,⟨Z1080,(R Z4793 u90 90),Z1080,Z1080⟩,⟨Z1966,(R Z5357 u90 90),Z1966,Z1966⟩,⟨(R (R u117 Z2771 117) u125 125),Z6394,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4056 u78 78),(R Z7568 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4936 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2147,Z5564,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6746,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,Z4248,(R (R Z7764 u28 28) u108 108),Z599⟩,⟨(R u91 Z1585 91),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2377 126),Z5693,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,(R Z6862 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4579 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1814,Z1814⟩,⟨Z2584,(R (R Z5850 u56 56) u120 120),Z2584,Z2584⟩,⟨Z3613,(R Z7037 u75 75),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,Z7096,(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4691,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1837,Z5260,Z1837,Z1837⟩,⟨Z2637,(R Z5998 u98 98),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R Z7357 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z4846 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R Z5391 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2864 117),(R Z6542 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4099 u78 78),(R Z7639 u108 108),(R u65 Z431 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z4977 u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2254,Z5606,Z2254,Z2254⟩,⟨(R Z3233 u64 64),(R Z6796 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7812 u98 98) u108 108),(R Z677 u30 30)⟩,⟨(R Z1653 u80 80),(R (R Z5081 u84 84) u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2432 107),(R (R Z5735 u56 56) u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3475,(R Z6893 u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7145 u98 98),(R u65 Z34 65)⟩,⟨Z976,(R Z4738 u78 78),Z976,Z976⟩,⟨(R Z1894 u53 53),(R (R Z5300 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2670,Z6118,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z306 7),Z3885,Z7501,(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R Z4886 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2951 121),Z6682,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4159 u84 84),Z7698,(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5002 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,(R (R Z5640 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3318,Z6816,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z761 16),Z4420,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1714,(R Z5131 u84 84),Z1714,Z1714⟩,⟨(R u16 Z2467 16),Z5769,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3527,(R Z6924 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R (R Z7211 u75 75) u108 108),(R u65 Z67 65)⟩,⟨Z1051,(R (R (R Z4765 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨Z1934,(R Z5339 u90 90),Z1934,Z1934⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6226 u75 75),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4012,(R (R Z7527 u28 28) u108 108),(R u71 Z328 71)⟩,⟨Z1193,(R (R Z4914 u78 78) u84 84),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R (R Z5539 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z6724,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u16 Z553 16),Z4211,(R (R Z7743 u28 28) u98 98),(R u16 Z553 16)⟩,⟨Z1555,(R Z5031 u78 78),Z1555,Z1555⟩,⟨(R Z2347 u125 125),(R (R Z5669 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,(R (R Z6844 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z811,(R (R Z4504 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1789 u43 43),(R Z5156 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2541 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R Z6995 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z166,Z3813,(R (R Z7283 u75 75) u108 108),Z166⟩,⟨(R Z1097 u30 30),(R Z4798 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,(R Z5363 u90 90),Z1974,Z1974⟩,⟨(R u62 Z2792 62),(R Z6418 u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4060 u78 78) u90 90),(R Z7588 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R (R Z4941 u78 78) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2157,Z5570,Z2157,Z2157⟩,⟨(R u62 Z3191 62),(R Z6753 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z618,(R Z4264 u90 90),(R Z7774 u98 98),Z618⟩,⟨(R u91 Z1590 91),(R Z5056 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2388 126),Z5700,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z6866,Z3425,Z3425⟩⟩,⟨⟨Z866,Z4623,Z866,Z866⟩,⟨Z1821,(R Z5195 u90 90),Z1821,Z1821⟩,⟨Z2593,Z5856,Z2593,Z2593⟩,⟨Z3618,(R (R Z7049 u75 75) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7108 u28 28),(R u65 Z21 65)⟩,⟨Z924,(R (R Z4700 u56 56) u120 120),Z924,Z924⟩,⟨Z1851,Z5267,Z1851,Z1851⟩,⟨Z2646,Z6022,Z2646,Z2646⟩⟩,⟨⟨Z268,Z3868,Z7368,Z268⟩,⟨Z1126,(R (R Z4856 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z5397 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u120 120),Z6574,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z450,(R Z4116 u78 78),(R Z7650 u28 28),Z450⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z4983 u78 78),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2258,(R (R Z5614 u56 56) u120 120),Z2258,Z2258⟩,⟨(R (R Z3258 u123 123) u125 125),Z6801,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4371,(R Z7823 u108 108),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1658 u80 80),(R Z5102 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2437,Z5741,Z2437,Z2437⟩,⟨Z3501,(R Z6897 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R Z7159 u108 108),(R u1 Z38 1)⟩,⟨Z983,(R Z4745 u78 78),Z983,Z983⟩,⟨(R u117 Z1900 117),Z5306,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2681,Z6134,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),Z7510,(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z4895 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5514,Z2071,Z2071⟩,⟨(R u121 Z2962 121),(R Z6695 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7713,(R (R Z491 u78 78) u90 90)⟩,⟨Z1487,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1487,Z1487⟩,⟨Z2325,Z5652,Z2325,Z2325⟩,⟨Z3323,Z6822,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z771 16),Z4432,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1724,(R Z5136 u84 84),Z1724,Z1724⟩,⟨Z2488,Z5774,Z2488,Z2488⟩,⟨Z3533,Z6948,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R (R Z7223 u75 75) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),Z4774,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1945,(R Z5345 u90 90),Z1945,Z1945⟩,⟨(R u117 Z2757 117),Z6359,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4030,(R (R Z7542 u98 98) u108 108),(R u71 Z332 71)⟩,⟨(R Z1206 u56 56),(R (R Z4921 u78 78) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5544,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6732,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z561,Z4227,(R (R Z7750 u28 28) u108 108),Z561⟩,⟨Z1563,(R Z5036 u78 78),Z1563,Z1563⟩,⟨(R u62 Z2356 62),Z5681,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z6851,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4541 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1793 107),(R Z5172 u84 84),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2548 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7005 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3823,Z7309,(R Z188 u84 84)⟩,⟨Z1103,Z4819,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z5368 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6442,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4079 u78 78),(R Z7592 u28 28),(R u71 Z366 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4946 u78 78) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2162,(R (R Z5578 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u126 Z3202 126),(R (R Z6760 u75 75) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z644,(R Z4276 u90 90),(R Z7787 u108 108),Z644⟩,⟨Z1595,(R Z5063 u84 84),Z1595,Z1595⟩,⟨Z2403,Z5707,Z2403,Z2403⟩,⟨Z3441,Z6876,Z3441,Z3441⟩⟩,⟨⟨Z877,Z4642,Z877,Z877⟩,⟨Z1825,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1825,Z1825⟩,⟨(R Z2610 u98 98),(R (R Z5867 u56 56) u120 120),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3633,Z7056,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7064 u108 108),(R u1 Z6 1)⟩,⟨Z897,(R (R Z4663 u56 56) u120 120),Z897,Z897⟩,⟨Z1830,(R (R Z5232 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2620,Z5955,Z2620,Z2620⟩⟩,⟨⟨Z194,Z3835,Z7332,Z194⟩,⟨Z1108,Z4832,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5375 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,(R Z6502 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R Z4089 u78 78),(R Z7605 u98 98),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4966 u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z5591,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),(R Z6771 u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z651,(R Z4288 u90 90),(R Z7798 u98 98),Z651⟩,⟨(R u16 Z1614 16),(R Z5071 u84 84),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2417,(R (R Z5714 u56 56) u120 120),Z2417,Z2417⟩,⟨Z3452,Z6885,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R (R Z7129 u28 28) u98 98),(R u65 Z27 65)⟩,⟨(R u91 Z954 91),(R (R Z4724 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1867 u98 98),Z5276,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2661 u123 123),Z6051,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z292,Z3877,(R Z7384 u108 108),Z292⟩,⟨(R u7 Z1135 7),(R (R Z4865 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2942 57),(R Z6622 u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z458,(R Z4136 u84 84),(R Z7688 u28 28),Z458⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z4989 u78 78),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z5630,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3293 126),(R Z6808 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4396,(R Z7844 u108 108),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5116 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2446 107),(R (R Z5751 u56 56) u120 120),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3512,(R Z6905 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7172,(R u1 Z43 1)⟩,⟨(R Z995 u28 28),(R Z4751 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u117 Z1914 117),(R Z5329 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2695,Z6158,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z320 71),Z3984,Z7516,(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z4904 u78 78) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),Z5525,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6715,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4187 u84 84),(R Z7728 u108 108),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1498 u125 125),(R Z5015 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,(R (R Z5660 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3341,Z6832,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4458 u56 56) u120 120),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1734,(R Z5146 u84 84),Z1734,Z1734⟩,⟨(R (R Z2505 u80 80) u108 108),Z5781,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3547,(R Z6961 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R (R Z7255 u28 28) u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z4789 u90 90),Z1076,Z1076⟩,⟨Z1954,(R Z5351 u90 90),Z1954,Z1954⟩,⟨(R (R u117 Z2767 117) u125 125),Z6382,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4046,(R Z7557 u108 108),(R u7 Z337 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4931 u78 78),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2138,Z5559,Z2138,Z2138⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6740 u98 98),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z4242 u56 56) u120 120),(R (R Z7759 u28 28) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1581,(R Z5042 u78 78),Z1581,Z1581⟩,⟨(R u62 Z2365 62),(R (R Z5690 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,(R Z6858 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),Z4563,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1802 107),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2579,Z5842,Z2579,Z2579⟩,⟨Z3609,(R Z7018 u108 108),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7085 u28 28),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z4683 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1834,Z5245,Z1834,Z1834⟩,⟨Z2632,Z5978,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7343 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z4838,Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z5380 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2851 u53 53),Z6526,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4093 u78 78),(R Z7628 u108 108),(R u65 Z421 65)⟩,⟨(R u91 Z1369 91),(R Z4972 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z5601,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3211,Z6793,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z663 16),(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R Z7808 u98 98) u108 108),(R u16 Z663 16)⟩,⟨Z1639,(R (R Z5077 u84 84) u90 90),Z1639,Z1639⟩,⟨(R u107 Z2428 107),Z5726,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3470,Z6890,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7135 u28 28),(R u65 Z31 65)⟩,⟨Z971,(R Z4734 u78 78),Z971,Z971⟩,⟨Z1871,Z5293,Z1871,Z1871⟩,⟨Z2666,(R Z6086 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z298 u78 78),Z3881,(R Z7491 u28 28),(R Z298 u78 78)⟩,⟨(R u7 Z1143 7),Z4881,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R Z5410 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),Z6646,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,(R Z4149 u84 84),(R (R Z7693 u28 28) u108 108),Z462⟩,⟨(R Z1469 u30 30),(R Z4996 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2308,(R (R Z5635 u56 56) u120 120),Z2308,Z2308⟩,⟨(R u126 Z3306 126),Z6812,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4412 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R (R Z5765 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3522,Z6920,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R (R Z7184 u75 75) u108 108),(R u65 Z63 65)⟩,⟨Z1044,(R Z4758 u84 84),Z1044,Z1044⟩,⟨Z1928,(R Z5334 u90 90),Z1928,Z1928⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6178 u75 75),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4002,(R (R Z7523 u28 28) u98 98),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z4910 u78 78) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5532,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6720,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,Z4198,(R (R Z7737 u28 28) u108 108),Z548⟩,⟨(R u126 Z1541 126),(R Z5020 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2344 u125 125),Z5665,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,(R (R Z6840 u28 28) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z782 16),Z4474,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1765,(R Z5151 u84 84),Z1765,Z1765⟩,⟨(R u57 Z2522 57),Z5788,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,(R Z6988 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z163,Z3789,(R (R Z7270 u75 75) u98 98),Z163⟩,⟨Z1082,(R Z4794 u90 90),Z1082,Z1082⟩,⟨(R Z1971 u98 98),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2772,Z6398,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4057 u78 78) u90 90),(R Z7578 u28 28),(R u7 Z341 7)⟩,⟨Z1235,(R (R Z4938 u78 78) u90 90),Z1235,Z1235⟩,⟨Z2149,Z5565,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6747,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z606,Z4251,(R (R Z7765 u28 28) u108 108),Z606⟩,⟨(R u91 Z1586 91),(R Z5050 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2380 126),(R (R Z5695 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3420,Z6863,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1818,Z1818⟩,⟨Z2585,(R (R Z5851 u56 56) u120 120),Z2585,Z2585⟩,⟨Z3614,(R Z7039 u75 75),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7097 u28 28),(R u1 Z18 1)⟩,⟨Z917,Z4692,Z917,Z917⟩,⟨Z1838,Z5262,Z1838,Z1838⟩,⟨Z2642,Z6002,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R (R Z7358 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,Z4847,Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2865 117),(R Z6550 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4100 u78 78),Z7641,(R Z436 u75 75)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z4978 u78 78),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨Z2255,Z5607,Z2255,Z2255⟩,⟨(R Z3234 u64 64),Z6797,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z705,(R Z4308 u90 90),(R (R Z7813 u98 98) u108 108),Z705⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2433 107),Z5736,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3495,Z6894,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R (R Z7148 u98 98) u108 108),Z35⟩,⟨Z977,(R Z4739 u78 78),Z977,Z977⟩,⟨(R Z1895 u53 53),Z5301,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2674,Z6122,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z308 7),Z3886,Z7506,(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z4887,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R Z5417 u90 90),Z2061,Z2061⟩,⟨(R u121 Z2952 121),(R Z6690 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4162 u84 84),(R Z7705 u98 98),(R Z488 u78 78)⟩,⟨Z1481,(R Z5004 u78 78),Z1481,Z1481⟩,⟨Z2319,(R (R Z5644 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3319,Z6817,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z764 16),Z4422,(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1715,(R Z5132 u84 84),Z1715,Z1715⟩,⟨(R u16 Z2472 16),(R (R Z5771 u56 56) u120 120),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3528,Z6925,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7213 u75 75),(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),(R Z4768 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1936,(R Z5341 u90 90),Z1936,Z1936⟩,⟨(R (R Z2718 u84 84) u120 120),Z6286,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4018,(R Z7529 u28 28),(R u71 Z329 71)⟩,⟨Z1199,(R (R Z4915 u78 78) u84 84),Z1199,Z1199⟩,⟨(R u121 Z2117 121),Z5540,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z6727 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z555,Z4212,(R (R (R Z7744 u28 28) u98 98) u108 108),Z555⟩,⟨Z1556,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1556,Z1556⟩,⟨Z2348,Z5670,Z2348,Z2348⟩,⟨Z3373,(R Z6846 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4508,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z5165 u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2542 121),Z5821,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z6996 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z178,Z3816,(R (R Z7288 u75 75) u108 108),Z178⟩,⟨(R Z1098 u30 30),Z4813,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u98 98),(R Z5365 u90 90),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2795 u53 53) u56 56),Z6422,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4067 u78 78),(R (R Z7589 u28 28) u98 98),(R u71 Z361 71)⟩,⟨(R u57 Z1253 57),(R (R Z4942 u78 78) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2159,Z5571,Z2159,Z2159⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6754 u28 28) u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z620,(R Z4271 u90 90),Z7777,Z620⟩,⟨(R u91 Z1591 91),(R Z5060 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2391 126),Z5701,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z6867,Z3427,Z3427⟩⟩,⟨⟨Z868,Z4627,Z868,Z868⟩,⟨Z1822,(R Z5197 u90 90),Z1822,Z1822⟩,⟨Z2599,(R (R Z5860 u56 56) u120 120),Z2599,Z2599⟩,⟨Z3619,(R Z7051 u75 75),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7114 u108 108),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),Z4704,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1854,Z5269,Z1854,Z1854⟩,⟨Z2649,Z6026,Z2649,Z2649⟩⟩,⟨⟨Z269,Z3873,(R Z7370 u98 98),Z269⟩,⟨Z1127,Z4860,Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R Z5398 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2938 57),(R Z6586 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z452,(R Z4119 u78 78),(R Z7656 u108 108),Z452⟩,⟨(R u91 Z1426 91),(R Z4984 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2259,Z5615,Z2259,Z2259⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z6802 u108 108),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4372,Z7825,(R u16 (R u7 Z714 7) 16)⟩,⟨Z1659,(R Z5105 u84 84),Z1659,Z1659⟩,⟨(R u107 Z2438 107),Z5742,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z6898,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,(R Z7167 u108 108),(R u1 Z39 1)⟩,⟨Z986,(R Z4746 u78 78),Z986,Z986⟩,⟨Z1902,(R (R Z5310 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2682,(R Z6138 u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z316 7),(R Z3974 u78 78),(R Z7512 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z4897,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R (R Z5518 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u121 Z2963 121),(R Z6698 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7714 u108 108),(R (R Z492 u78 78) u90 90)⟩,⟨Z1490,(R Z5010 u78 78),Z1490,Z1490⟩,⟨Z2326,Z5653,Z2326,Z2326⟩,⟨Z3326,(R Z6825 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z772 16),Z4439,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1726,(R Z5138 u84 84),Z1726,Z1726⟩,⟨(R Z2501 u108 108),(R (R Z5776 u56 56) u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3534,(R Z6949 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R Z7227 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),Z4778,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,(R Z5346 u90 90),Z1948,Z1948⟩,⟨(R u117 Z2758 117),Z6366,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4038 u56 56) u120 120),(R Z7544 u98 98),(R u71 Z333 71)⟩,⟨(R Z1207 u56 56),(R Z4926 u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5545,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6734,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z564 16),Z4228,(R Z7752 u28 28),(R u16 Z564 16)⟩,⟨(R Z1574 u27 27),(R Z5037 u78 78),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2358 62),(R (R Z5684 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z6852 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4543 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5173 u84 84),Z1794,Z1794⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5836 u56 56) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7007,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z189,Z3824,(R Z7316 u108 108),Z189⟩,⟨Z1104,(R (R Z4823 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u7 Z1984 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z6450,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4081 u78 78),(R (R Z7593 u28 28) u108 108),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R (R Z4947 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z5584 u56 56) u120 120),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u126 Z3203 126),(R Z6762 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4283 u90 90),Z7788,(R Z646 u78 78)⟩,⟨(R u91 Z1597 91),(R Z5065 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z5709,Z2404,Z2404⟩,⟨Z3443,(R Z6878 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z879,Z4647,Z879,Z879⟩,⟨Z1826,(R Z5206 u90 90),Z1826,Z1826⟩,⟨(R Z2611 u98 98),Z5868,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3635,(R Z7058 u28 28),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39604 ok39604)
