import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32539 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 954848888547180572) (lf 88521290514576) (lf 88521290514576)) (node (lf 1044949476249747652) (lf 1026937270790029396) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642343) (lf 7305793443383040573466) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 13422362635) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399313) (lf 8560081958509419560968) (lf 14027399313) (lf 14027399313)) (node (lf 991349) (lf 999900283486847014) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 7516717067) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 954857684640202796) (lf 135801968320663) (lf 135801968320663)) (node (lf 990912328639266970) (lf 909828289194442764) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 1071984267011932264) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 126450682822680) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042021443) (lf 981886979388473402) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 5903651740395191353366) (lf 1859683) (lf 1859683)) (lf 3522881))) (node (node (node (lf 1335431) (lf 123154362793995) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 14027415749) (lf 9150593986731289870426) (lf 14027415749) (lf 14027415749)) (node (lf 136355080077512) (lf 8191147090228696973344) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11611021453) (lf 917511) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 122054918258696) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 8191210146121038413866) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 119854284357643) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155389082) (lf 9150548925446248644652) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810645) (lf 8191291194421656813580) (lf 1810645) (lf 1810645)) (node (lf 3293463) (lf 114362363281476) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 1026943867054456856) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 1026922977138868282) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162274341) (lf 90170020102166) (lf 59930162274341) (lf 59930162274341)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 117656804573208) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360931) (lf 8486529180390187106332) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 13288513606) (lf 5436465223) (lf 5436465223)) (node (lf 7449927759) (lf 8560172043696106668064) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433739) (lf 1026915279751708683) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 14362214486) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 7674539165976971395084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708339384) (lf 7305793455477668479024) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 47832447049751) (lf 1008892084880637976) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 837769593765707830) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 84672327663636) (lf 123710025195735) (lf 123710025195735)) (lf 3244321)) (node (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 118210990497987) (lf 1026940568519524416) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 7305793441184017317910) (lf 57731273252903) (lf 57731273252903)) (lf 3490145))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 12214337590) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714439) (lf 6493974564656153624584) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488510992464) (lf 93469494558756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957257) (lf 102258876825607) (lf 5435957257) (lf 5435957257)) (node (lf 1343636) (lf 16643981424) (lf 1343636) (lf 1343636)) (node (lf 9076798001593970114710) (lf 7453232280287582666764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249009888) (lf 1044939579503476798) (lf 17249009888) (lf 17249009888))) (node (node (lf 1261025489527685128) (lf 917528) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1441187618913386528) (lf 900819988549009462) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585320401457348688) (lf 7453340371076686266388) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408183)) (node (node (lf 8191210140627843104918) (lf 7379517370382741323804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 8265123239698251857992) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 7305649328194964455450) (lf 131407143526567) (lf 131407143526567)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 123156108132496) (lf 1026906483658850332) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044949476249747592) (lf 981902374027870294) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454227529) (lf 8191291202118238208026) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 614411) (lf 14227767307) (lf 614411) (lf 614411)) (node (lf 96768634470540) (lf 13422362688) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 936849886690279432) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 7674737338654227218470) (lf 991351) (lf 991351))) (node (node (lf 5570224147) (lf 116557293158484) (lf 5570224147) (lf 5570224147)) (node (lf 1107986675685179542) (lf 1116987273641459756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241869909) (lf 7453340366678639755276) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 7453376422963449479230) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 963880277192015896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11953940559313576148996) (lf 102262098100282) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023779) (lf 7305604289999667413014) (lf 15504023779) (lf 15504023779)) (lf 3211591))) (node (node (node (lf 1597579) (lf 85763786211339) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 8265105201110486532124) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 1026943867859796064) (lf 13624713357) (lf 13624713357)) (node (lf 15973761226) (lf 891813892027105312) (lf 15973761226) (lf 15973761226))) (node (node (lf 11611119757) (lf 16644104312) (lf 11611119757) (lf 11611119757)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 7305577262904345001996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117028512710705334) (lf 8560181056392919564330) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295408787) (lf 125351842578443) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 981879284283686956) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034775) (lf 127552744914956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 8781560015069509140550) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682645) (lf 125351842578456) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182341) (lf 1008916274136809536) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 7674638250666331865110) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 9060614168) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 102266124582956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 6493920521460625080328) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 8560181050895361425440) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 837769595577647158) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 126458467762266) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672326) (lf 6272613637970259607564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 892989) (lf 108863462883376) (lf 892989) (lf 892989))) (node (node (lf 118209782145171) (lf 1116978477548142616) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911309471) (lf 963870381587300406) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162911) (lf 7453205263087864905748) (lf 123710025162911) (lf 123710025162911)) (lf 3227943)) (node (node (lf 6375596055) (lf 6715389547731715719196) (lf 6375596055) (lf 6375596055)) (node (lf 127008023060679) (lf 1035951066443415616) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 8191246163922941165590) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845))) (node (node (node (lf 1630343) (lf 11543863340) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 119858981978166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434569) (lf 7674566185375712411656) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 8560081973902582349860) (lf 958515) (lf 958515))) (node (node (lf 9731940489) (lf 963872580610506763) (lf 9731940489) (lf 9731940489)) (node (lf 11437260579116744491030) (lf 8043600165833586163756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765570287955625001034) (lf 7010528436916257636364) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3318163) (lf 1044942878038360132) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 94565516541976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9150548930943806783542) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401323032608) (lf 7674728321559367811092) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3391803)) (node (node (lf 53330676293663) (lf 9150404801462079504412) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874309) (lf 8486529204579442917448) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 828755800259641370) (lf 131407143297191) (lf 131407143297191)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 7822320292945868685340) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 1008923971792142422) (lf 14698537163) (lf 14698537163)) (node (lf 128108608659657) (lf 8191093047033168429088) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1663115) (lf 15033171975) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 15033172032) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 8191210127429340741640) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 127554489745446) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1008923973335646294) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 8265042159511796252716) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 7453376395475658784780) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 114361960628286) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 109958679560216) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 8043735281518988918842) (lf 14295802051) (lf 14295802051)) (node (lf 1892579) (lf 7010483406417541988374) (lf 1892579) (lf 1892579)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 1138712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 8265123215508996046876) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832771213) (lf 1117019159479058534) (lf 14832771213) (lf 14832771213)) (node (lf 130857051963562) (lf 7674701306558673305632) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 7453160222693544607756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 882806693846089776) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295408773) (lf 136348502524016) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 837769590544482358) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001951) (lf 8781695091172493295628) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326235) (lf 127556637229126) (lf 3326235) (lf 3326235))) (node (node (lf 990879889489084556) (lf 94568469331996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834058006599) (lf 1117002666804314176) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 8781442895090918227990) (lf 128108474179749) (lf 128108474179749)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8559955857719852957704) (lf 14027448523) (lf 14027448523)) (node (lf 62129856946225) (lf 8781587015776552484896) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7600842271574581133446) (lf 963870384875814966) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879694480) (lf 126458870415456) (lf 11879694480) (lf 11879694480)) (node (lf 122609976631447) (lf 7674566187574735667212) (lf 122609976631447) (lf 122609976631447)) (node (lf 2097372) (lf 8191291214212866113584) (lf 2097372) (lf 2097372))) (node (node (lf 963870385950048390) (lf 524312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015575691422) (lf 1035927976698970166) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265145767599913156766) (lf 8781370836397368541204) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195179)) (node (node (lf 12819112095) (lf 7822194192156302082076) (lf 12819112095) (lf 12819112095)) (node (lf 7896134315035445444742) (lf 136347495825472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608643239) (lf 8781587010278994346006) (lf 128108608643239) (lf 128108608643239)) (lf 3359079))) (node (node (node (lf 79791760533807327459983364) (lf 12482723851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 12214730806) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 90169080578056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 7674737337554715590692) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 116553870213131) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 837764092986343468) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 8560054939110678544396) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 1044943977549987910) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 100063074762776) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235326147) (lf 1008906379606097974) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490593) (lf 108861583835156) (lf 141302345490593) (lf 141302345490593)) (lf 3522875)) (node (node (lf 53330676293661) (lf 7896044218846057807900) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 9150620998433449492552) (lf 114912455614661) (lf 114912455614661)) (node (lf 8781695141208057757862) (lf 7305703371390492999706) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 1794251) (lf 1117010363386036310) (lf 1794251) (lf 1794251)) (node (lf 136355080093924) (lf 8191120068630932701216) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887652990688889487364) (lf 15301640203) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 16643981376) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 108860778528776) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 8560081977201117233194) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 117656804786262) (lf 1220629) (lf 1220629)) (node (lf 11584834534455803985946) (lf 7896161321232462676012) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832853149) (lf 8781541968785162420236) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 8560289153779092930622) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736280076) (lf 1008923970718318616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369576645) (lf 963872582355566650) (lf 15369576645) (lf 15369576645)) (node (lf 1859747) (lf 8191075027137100775446) (lf 1859747) (lf 1859747)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 100059182202891) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8412724189696705167388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120960239353996) (lf 855780694075883568) (lf 120960239353996) (lf 120960239353996)) (node (lf 1957999) (lf 7305793446681575456800) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 963864887317676076) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 828747003226963980) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956185273) (lf 7305766433879904206896) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 47830433718291) (lf 85766202163224) (lf 47830433718291) (lf 47830433718291)) (node (lf 35738356211743) (lf 8043618185729653817398) (lf 35738356211743) (lf 35738356211743)) (node (lf 6376087631) (lf 82473304375316) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 130855843250256) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 109961632350236) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 1008923970718318656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909249589412) (lf 1044936278686892054) (lf 125909249589412) (lf 125909249589412)) (lf 3318163))) (node (node (node (lf 1105927) (lf 819740897712504843) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 126455380754476) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 7305586267904576503816) (lf 13893198023) (lf 13893198023)) (node (lf 62129722695761) (lf 8560289137286418513952) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 15301738596) (lf 12416491669) (lf 12416491669)) (node (lf 999917328870719638) (lf 8781370831999322030092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652350) (lf 8560289146082511536176) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 13745439023113) (lf 14630469656) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702576) (lf 8043681236124437119030) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1004422578034032798) (lf 7453277320681902964756) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457325)) (node (node (lf 14966579355) (lf 774704905331245084) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 954873079682203720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 7010483408616565243930) (lf 135805324288199) (lf 135805324288199)) (lf 3309935))) (node (node (node (lf 900799099506311300) (lf 524299) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651596) (lf 116560715481146) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448521) (lf 828759097586614280) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 127554355527716) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 119856096297024) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 8486340038001930223660) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 96766418878476) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 14899675230) (lf 3211529) (lf 3211529))) (node (node (lf 120409073885339) (lf 117653516058648) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 1116992771199991862) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 8560226080294565445652) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408193)) (node (node (lf 87045020344130017658339344) (lf 8486340029205837201436) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128106595147913) (lf 963886876006727764) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 12349292570) (lf 1908841) (lf 1908841)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1008894837821505680) (lf 963856087936139292) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 936859236700815496) (lf 9150611997831264501844) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243913) (lf 7453376403172240179226) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 106507) (lf 13422911560) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 855785093397463048) (lf 15101206673) (lf 15101206673)) (node (lf 958565) (lf 1044936279760633894) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 136348502523968) (lf 1812111379) (lf 1812111379)) (node (lf 855785096552431766) (lf 1026915279751872556) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 999919527894007962) (lf 12349177868) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 7516717080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 1008908577555349562) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 6272586621870053474326) (lf 6913040483) (lf 6913040483)) (lf 3547567))) (node (node (node (lf 1597575) (lf 9060614155) (lf 1597575) (lf 1597575)) (node (lf 1315075282931302404) (lf 954848890426392604) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14832771275) (lf 8486529214475047567450) (lf 14832771275) (lf 14832771275)) (node (lf 16040878251) (lf 8560081971703559094304) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293049477) (lf 1106032) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 127552476479496) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7453376411968333201450) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981044251920580612) (lf 119856096477274) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550750362) (lf 8265123224305089069100) (lf 12550750362) (lf 12550750362)) (node (lf 14832803997) (lf 8560226075896518934540) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 122058944790596) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230805) (lf 1035951066443415576) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369674949) (lf 1116994970223247418) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304280644) (lf 828753600967917590) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 123151744958475) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 1026906484464451612) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 13959602256) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 7453376406470775062560) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695883) (lf 94565516541959) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 136353804124246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120960574849172) (lf 84671790792716) (lf 120960574849172) (lf 120960574849172)) (node (lf 140754200363192) (lf 107763951239216) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 84022336846697872777953286) (lf 1026906483658555416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309039) (lf 9150422830154240180278) (lf 4228309039) (lf 4228309039)) (node (lf 123710025195727) (lf 6493974571253223391252) (lf 123710025195727) (lf 123710025195727)) (lf 3195173)) (node (node (lf 4228112411) (lf 126454307012636) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 1035947767908483136) (lf 127007083520195) (lf 127007083520195)) (node (lf 56631493189671) (lf 107762206408726) (lf 56631493189671) (lf 56631493189671)) (lf 3514795))) (node (node (node (lf 1122439) (lf 1008892084880637963) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 109963377180726) (lf 11745452195) (lf 11745452195)) (node (lf 16040845519) (lf 828750301493461000) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510992432) (lf 8560054952304818077732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 102258876825611) (lf 3288604689) (lf 3288604689)) (node (lf 12349374612) (lf 6863008545114027376684) (lf 12349374612) (lf 12349374612)) (node (lf 1794139) (lf 8191102043237306908684) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075))) (node (node (lf 1261025489527668744) (lf 16643981336) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1597507) (lf 9150485880549023481910) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348640) (lf 104463537258516) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424567)) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 8486484168583169130568) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 6272640667264605274138) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 123156108116112) (lf 1035913683047809052) (lf 123156108116112) (lf 123156108116112)) (node (lf 1044949476249731208) (lf 9150566962934502342742) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500738633) (lf 122056126218266) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 14362402902) (lf 1155211) (lf 1155211)) (node (lf 95119165653132) (lf 14227767360) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 12349145096) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 108862791794726) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 116555749425163) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 7822320301741961707564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869853) (lf 7674701295563557027852) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 1008916274136809496) (lf 1286173) (lf 1286173)) (node (lf 13490495683) (lf 1116994970222854202) (lf 13490495683) (lf 13490495683)) (node (lf 1876195) (lf 84672461881366) (lf 1876195) (lf 1876195)) (lf 3227975))) (node (node (node (lf 1335443) (lf 196615) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 8412679153700431380508) (lf 15369281699) (lf 15369281699)) (node (lf 14832722061) (lf 1035953266137808996) (lf 14832722061) (lf 14832722061)) (node (lf 15973761194) (lf 12349341728) (lf 15973761194) (lf 15973761194))) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 111062083518506) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 1117018061242564708) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 9150566939844758159404) (lf 4094124061) (lf 4094124061)) (node (lf 6510338139) (lf 130851279847436) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 114362497499206) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682637) (lf 1117018059967332376) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670170696942895236) (lf 1026930672914726976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425541) (lf 96767089967126) (lf 128108474425541) (lf 128108474425541)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 7516389387) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 11543248940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 7453151213295266594824) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 111061412429856) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 100059853537291) (lf 1433759) (lf 1433759)) (node (lf 11879694508) (lf 14630649946) (lf 11879694508) (lf 11879694508)) (node (lf 12618104422856248672278) (lf 7010483400919983849484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 761917) (lf 8191246178216592326704) (lf 761917) (lf 761917))) (node (node (lf 118209782210711) (lf 11543085080) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015844192430) (lf 981884780365217846) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245099727) (lf 7674566191972782178324) (lf 122610245099727) (lf 122610245099727)) (lf 3260711)) (node (node (lf 6375858207) (lf 6862963500321660567580) (lf 6375858207) (lf 6375858207)) (node (lf 118211393151171) (lf 123152819290176) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798886) (lf 111060741341206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613))) (node (node (node (lf 40133852209157) (lf 12214919222) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 87970057289736) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 7305766427282834440228) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 981886979388424203) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 8264961094718503436332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287955625000986) (lf 7453250294686092181516) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3350935) (lf 936857586492899398) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 837769590141796376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8412697182392592056374) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 107762072190996) (lf 123710025212113) (lf 123710025212113)) (lf 3440955)) (node (node (lf 35736342732825) (lf 837755296893321244) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120437257) (lf 1026930673720262728) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 7010528444612839030810) (lf 135805189808295) (lf 135805189808295)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 8043681221830785957916) (lf 11208532131) (lf 11208532131)) (node (lf 1695947) (lf 9150593984532266614870) (lf 1695947) (lf 1695947)) (node (lf 136904835915977) (lf 828753601639006240) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 15301640256) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 8560145008904202862600) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 7010555475006696325162) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 8412616112101741101100) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 7674737324360576057356) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 122058542137406) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 1026937269984591896) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 8486457139288823463994) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 7305631311597431685142) (lf 15504007363) (lf 15504007363)) (lf 3244363))) (node (node (node (lf 872488965) (lf 94560952975371) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8412697168098940895260) (lf 15369281669) (lf 15369281669)) (node (lf 14832672909) (lf 9127763976) (lf 14832672909) (lf 14832672909)) (node (lf 7584194661) (lf 104464342564896) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590002182) (lf 94562295316491) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 82472767504396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956300009) (lf 936849889374634032) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 7379535399074901999670) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 6493929535256949604372) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 127556905664586) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 100066027552796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630151028807) (lf 963886874261880896) (lf 56630151028807) (lf 56630151028807)) (node (lf 127558718603460) (lf 855785094336987158) (lf 127558718603460) (lf 127558718603460)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 6124994647185017716744) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 122056528871456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 963870381587218443) (lf 1187857) (lf 1187857)) (node (lf 11879678096) (lf 15033303136) (lf 11879678096) (lf 11879678096)) (node (lf 118211661586583) (lf 87970325725196) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986733119) (lf 122057602613296) (lf 7986733119) (lf 7986733119))) (node (node (lf 963870386419851398) (lf 13422362648) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 860289795624386718) (lf 100063074844726) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973726) (lf 91269397528596) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244331)) (node (node (lf 14966595743) (lf 8043555121041219354652) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 8043735289215570313288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 122055857782806) (lf 135805726957799) (lf 135805726957799)) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 12483387450) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538393350181) (lf 136351656640566) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226540187664) (lf 828753600028393480) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 108862657576996) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 117656804573248) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 7822257251347178405932) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 8781415867995595816972) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 13557497930) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 102258876825624) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 9150593966940080570422) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 8191246162823429537812) (lf 123709890896033) (lf 123709890896033)) (lf 3309887)) (node (node (lf 35736342700049) (lf 8043618171436002656284) (lf 35736342700049) (lf 35736342700049)) (node (lf 128106595147973) (lf 1117002666804641864) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076843046387410583718) (lf 96767358402586) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 9059893259) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 900805694897848348) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 8412724223781565628506) (lf 13893198019) (lf 13893198019)) (node (lf 128108541542600) (lf 7010555469509138186272) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887652997286160605194) (lf 15301959780) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8560181037701221892104) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 12349423658) (lf 7986667575) (lf 7986667575))) (node (node (lf 46730922074131) (lf 117655261069323) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911211163) (lf 8043735273822407524396) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 111060070252556) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 7674737355146901635140) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663780156267462668) (lf 1008926169741606936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490495621) (lf 9150548933142830039098) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 8560009908611962896406) (lf 1876069) (lf 1876069)) (lf 3293521))) (node (node (node (lf 1409392645) (lf 102258473893899) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8486511165991677591580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120959836651660) (lf 1507445) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211047) (lf 7674728328156437577760) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433745) (lf 963864884028997643) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 123159664394326) (lf 62126769446959) (lf 62126769446959)) (node (lf 120960574963908) (lf 7010456379322219577356) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200477928) (lf 7453340386469849055280) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 30238650343447) (lf 900805692213133336) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592311) (lf 8264979114614571089974) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 8559964871516177481748) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 8560289163674697580624) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 116558702215196) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 117655261069376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127558718357668) (lf 7674701301061115166742) (lf 127558718357668) (lf 127558718357668)) (lf 3375457))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 11543642156) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 7674521149379438624776) (lf 14966972619) (lf 14966972619)) (node (lf 62129722695729) (lf 8781695102167609573408) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5435957261) (lf 100063074762759) (lf 5435957261) (lf 5435957261)) (node (lf 1507492) (lf 136354743648356) (lf 1507492) (lf 1507492)) (node (lf 1108007568553951382) (lf 7010501415318493364236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640521278) (lf 891817192172601406) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619768329) (lf 15033171992) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047702560) (lf 8265042165009354391606) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 12819095703) (lf 9150359765465805717532) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 7305631313796454940698) (lf 135805324288167) (lf 135805324288167)) (lf 3342703))) (node (node (node (lf 109960357789828) (lf 1138752) (lf 109960357789828) (lf 109960357789828)) (node (lf 90673421238059478307602444) (lf 117660227125306) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101206735) (lf 7010555456314998652936) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 855785095410728998) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 123151745286155) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 837764096207568940) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867210) (lf 8191147079233580695564) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 15570763880) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 119852807749656) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235375299) (lf 900822184887844922) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564941984) (lf 122055723565076) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440961)) (node (node (lf 87046200935750735069642768) (lf 837755300114546716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912455598217) (lf 9150548947436481200212) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243941) (lf 1044936278955327514) (lf 62129454243941) (lf 62129454243941)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 123156108132508) (lf 981870486714056732) (lf 123156108132508) (lf 123156108132508)) (node (lf 8560226109437932765320) (lf 8412697199984778100822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755017) (lf 7674737332057157451802) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 221195) (lf 14227767303) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 12483166266) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085524113) (lf 882806691161735176) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 104464745218086) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 1026937272333533268) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287311014) (lf 1035922479140831276) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810525) (lf 1044936278015803404) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 107764890763326) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 136347495432216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042021381) (lf 1026922976333267002) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806339) (lf 6493947550754970746902) (lf 6778806339) (lf 6778806339)) (lf 3227973))) (node (node (node (lf 1204363) (lf 136348502523915) (lf 1204363) (lf 1204363)) (node (lf 1315106069256880132) (lf 9150539909450900865052) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14027415693) (lf 1026940569324912730) (lf 14027415693) (lf 14027415693)) (node (lf 16040681643) (lf 8781442900588476366880) (lf 16040681643) (lf 16040681643))) (node (node (lf 10537246853) (lf 917515) (lf 10537246853) (lf 10537246853)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 130851011411976) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7674737340853250474026) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 123152819290123) (lf 10537312403) (lf 10537312403)) (node (lf 104466155389082) (lf 8412697176895033917484) (lf 104466155389082) (lf 104466155389082)) (node (lf 1810589) (lf 8781587004781436207116) (lf 1810589) (lf 1810589)) (node (lf 3424537) (lf 127556503011396) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230797) (lf 123152819290136) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 954873077803057216) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076773038304280612) (lf 91269531746326) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 125353386082328) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 1116978477548830748) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 5903588682303826657288) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143398363182) (lf 7674737335355692335136) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 94565516541963) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 123159932829786) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 8191048000041778364428) (lf 1761367) (lf 1761367)) (node (lf 958557) (lf 7453376415266868084784) (lf 958557) (lf 958557))) (node (node (lf 84023517438318590189256710) (lf 1035913683047514136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96111964126363120197550110) (lf 900819985864589366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 7010483405318030360596) (lf 123710025195679) (lf 123710025195679)) (lf 3162407)) (node (node (lf 6375596059) (lf 10469900316) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 119854284357696) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808136231) (lf 7674737329858134196246) (lf 61029808136231) (lf 61029808136231)) (lf 3539297))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 116560447045686) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 7231844327605877866504) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 7010555471708161441828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 954865381221548043) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 819749694476828716) (lf 1499191) (lf 1499191)) (node (lf 52233044189211) (lf 6494019602851450667020) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 936856486981271620) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 94562295316504) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 954863184077553718) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 8191210134026410508308) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522871)) (node (node (lf 35736342749213) (lf 8412535038512355262492) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453641) (lf 981894677446475848) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 7305658335394219212826) (lf 135805726941383) (lf 135805726941383)) (lf 3539313)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 85769423683612) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8412724221582542372950) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 8781650062872800903194) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269899) (lf 14630469643) (lf 1269899) (lf 1269899)) (node (lf 96768634421388) (lf 14362001472) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 1044936277747367944) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 114360350015526) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 7896107278036934131756) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 104463000387596) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 108864402407486) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1026930672914726936) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 7822320309438543102010) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 6493974572352735019030) (lf 15369789635) (lf 15369789635)) (lf 3260743))) (node (node (node (lf 1597587) (lf 1105944) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 963856089681149980) (lf 11611185285) (lf 11611185285)) (node (lf 14832771269) (lf 9150621013826612281444) (lf 14832771269) (lf 14832771269)) (node (lf 15973564586) (lf 1044936279357980704) (lf 15973564586) (lf 15973564586))) (node (node (lf 139275) (lf 16644137080) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879364) (lf 828744804203675660) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583272) (lf 127554758180906) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525670533) (lf 126452897808486) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 8412724198492798189612) (lf 4362575917) (lf 4362575917)) (node (lf 53332690001999) (lf 8560289126291302236172) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277083) (lf 8560226107782356140102) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 1117019159478976536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 1035937872303685696) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 8191147084731138834454) (lf 128108474425509) (lf 128108474425509)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 136348502523928) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 7674512142180183867400) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946281) (lf 114359947362336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1695903) (lf 900819990360948790) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 136354072559706) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104419007622332438) (lf 7305631306099873546252) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711431637323710524) (lf 111062486171696) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 819742003734659206) (lf 12214255640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015844192414) (lf 1008906378532094006) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610245099679) (lf 87970862596116) (lf 122610245099679) (lf 122610245099679)) (lf 3309863)) (node (node (lf 10805829787) (lf 774704902110019612) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 1117015860944044096) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777123) (lf 114359276273686) (lf 131407277777123) (lf 131407277777123)) (lf 3457381))) (node (node (node (lf 40133852274697) (lf 12214255627) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 125356540198966) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 8191075019440519381000) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 104464611000356) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1026922976333217803) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8486322023603420708908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287955624935450) (lf 93467883945996) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3449251) (lf 13289062470) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 100059853537304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 981884781841825846) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 7453376399873705295892) (lf 141302345490641) (lf 141302345490641)) (lf 3473723)) (node (node (lf 53328528777241) (lf 7379535384781250838556) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259970569) (lf 9150611991234194735176) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394310) (lf 93468823470106) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 8265042150715703230492) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 1026938370301657174) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899593) (lf 91270202834976) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 80999653353768227677749252) (lf 15033171979) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 15435874368) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 107761266884616) (lf 6107586579) (lf 6107586579)) (node (lf 974903) (lf 7305703380186586021930) (lf 974903) (lf 974903))) (node (node (lf 14161240211) (lf 1026938369496236043) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 8486403088396713525292) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832853205) (lf 108861046964236) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 127556100358206) (lf 3326223) (lf 3326223))) (node (node (lf 85835946946058649289785356) (lf 116555749425176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125908377182403) (lf 954865383100809274) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7674566193072293806102) (lf 15504007331) (lf 15504007331)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 94567328481304) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 981870488190664732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960239354052) (lf 10738376736) (lf 120960239354052) (lf 120960239354052)) (node (lf 7584194605) (lf 8191210140623480274976) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187979) (lf 954857688062918700) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 14227996756) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509764628) (lf 8781325796003048243212) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956299961) (lf 12349472816) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1237015) (lf 774704900767711256) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 7822257256844736544822) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338079) (lf 7453160227091591118868) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 122059750096976) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489035404) (lf 102265050841116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 981901273039798336) (lf 56630687899719) (lf 56630687899719)) (node (lf 127558718603428) (lf 882806692101259286) (lf 127558718603428) (lf 127558718603428)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 123156845821996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 127554087092256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 981884780365135883) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 8191075021639542636556) (lf 122609976533143) (lf 122609976533143)) (node (lf 7449862207) (lf 127555160834096) (lf 7449862207) (lf 7449862207))) (node (node (lf 7896026205551422750854) (lf 14227767320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356260913) (lf 1116992771199598646) (lf 35738356260913) (lf 35738356260913)) (node (lf 1008928926708908190) (lf 6494019607249497178132) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309867)) (node (node (lf 10671579287) (lf 8264916049926136627228) (lf 10671579287) (lf 10671579287)) (node (lf 8486466154191170060422) (lf 8265096218100487585864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 127553416003606) (lf 131407277777095) (lf 131407277777095)) (lf 3457383))) (node (node (node (lf 79174032212100) (lf 524295) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 12482773050) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 91268592222216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 114360215797796) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 117653516058635) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 8043618180232095678508) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 7010555458514021908492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 13960151120) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 900822184887795736) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 1026920778115612726) (lf 14161600707) (lf 14161600707)) (node (lf 141302345375905) (lf 111060607123476) (lf 141302345375905) (lf 141302345375905)) (lf 3350935)) (node (node (lf 53330676293657) (lf 8264979100320919928860) (lf 53330676293657) (lf 53330676293657)) (node (lf 110514274869385) (lf 8043744303011894837332) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8191147086930162090010) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 9060220939) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 8486511200076538052698) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129425608) (lf 7674638256163890004000) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 117661166649416) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 111059801817096) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 1044936280029069354) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 1117010364392734806) (lf 46731190542357) (lf 46731190542357)) (node (lf 12752216234) (lf 954857686519414828) (lf 12752216234) (lf 12752216234)) (node (lf 1843421) (lf 8781559983183671934988) (lf 1843421) (lf 1843421)) (node (lf 3227927) (lf 108864805060676) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 1026940568519524376) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377215173) (lf 8412697184591615311930) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139264549) (lf 8781370837496880168982) (lf 57731139264549) (lf 57731139264549)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 4295163915) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1008892085954936860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120960239304844) (lf 122058139672670) (lf 120960239304844) (lf 120960239304844)) (node (lf 7584211023) (lf 107762877497376) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 125358687682646) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960574963860) (lf 7305604284502109274124) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153058410315186360) (lf 104465416306736) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 47830836387863) (lf 963856087935844376) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592303) (lf 8412553067204515938358) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 7010456383720266088468) (lf 6376054815) (lf 6376054815)) (node (lf 3178785) (lf 127558247841886) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 119857237147676) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 1117010363385823296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 104463671476246) (lf 1892455) (lf 1892455)) (lf 3408225))) (node (node (node (lf 188423) (lf 85766202163211) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 136350985551916) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 82472499068936) (lf 16040714443) (lf 16040714443)) (node (lf 62129722499121) (lf 7010528450110397169700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214731785) (lf 100063074762763) (lf 2214731785) (lf 2214731785)) (node (lf 1507476) (lf 15435956326) (lf 1507476) (lf 1507476)) (node (lf 1108003719927611542) (lf 90169349013516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210014103650366) (lf 936853188446388286) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143619751945) (lf 15301640216) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806208975238779502624) (lf 8412616117599299239990) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690051105) (lf 855785094202769428) (lf 53332690051105) (lf 53332690051105)) (lf 3309873)) (node (node (lf 14966579351) (lf 6863008536317934354460) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 8043744296414825070664) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 7453205266386399789082) (lf 128108608413863) (lf 128108608413863)) (lf 3375473))) (node (node (node (lf 109960827576454) (lf 13422362631) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292645) (lf 119859250413626) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 7305703361494888349704) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 891813892429758502) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 126452897726528) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 9150422824656682041388) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 8560081960708442816524) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 15973417070) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 123151745286168) (lf 120409073901723) (lf 120409073901723)) (node (lf 8338874188302428700867) (lf 954865381221597242) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564843680) (lf 127553281785876) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3473729)) (node (node (lf 123705863954589) (lf 9150422815860589019164) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595131529) (lf 981901274516242516) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755045) (lf 7453340374375221149722) (lf 66527500755045) (lf 66527500755045)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 1008892084880932892) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1044945627757707400) (lf 8486484176279750525014) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642341) (lf 114359544709146) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 352267) (lf 14228185172) (lf 352267) (lf 352267)) (node (lf 96768634470564) (lf 136351925076026) (lf 96768634470564) (lf 96768634470564)) (node (lf 1008921229322158224) (lf 891813890416492552) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 107763280150566) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1035944471588290644) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287310998) (lf 94565516705836) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6510321755) (lf 7305766414088694906892) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 8191237178713918963774) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 954873077803057176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953868501719538221060) (lf 1035930175722225722) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778806307) (lf 7010456384819777716246) (lf 6778806307) (lf 6778806307)) (lf 3162439))) (node (node (node (lf 1335435) (lf 85770966892568) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8043744272225569259548) (lf 11611185315) (lf 11611185315)) (node (lf 14832722117) (lf 1035947768579670106) (lf 14832722117) (lf 14832722117)) (node (lf 15235375275) (lf 855785095008075808) (lf 15235375275) (lf 15235375275))) (node (node (lf 11610988677) (lf 1138800) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 13422690376) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 7010429357724455305228) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 108863060230186) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 1035953267681312868) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575931) (lf 8486484153190006341676) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 122055186694156) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 111063962566726) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 1117015860944044056) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 981894675969933376) (lf 15369543813) (lf 15369543813)) (node (lf 107598678058756990325784612) (lf 7010555464011580047382) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 126452897726488) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 100067101294636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 76974940848136) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 108862389141536) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 837769590141796363) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 125358956118106) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 8781343810401557757964) (lf 52232641372183) (lf 52232641372183)) (node (lf 893021) (lf 7674737344151785357360) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 85769423388696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309487) (lf 954863182198341686) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 7305631310497920057364) (lf 123710025162959) (lf 123710025162959)) (lf 3211559)) (node (node (lf 4228112407) (lf 136349911810076) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1026943867054456896) (lf 127007486189767) (lf 127007486189767)) (node (lf 65427854647335) (lf 108861718052886) (lf 65427854647335) (lf 65427854647335)) (lf 3375461))) (node (node (node (lf 1368199) (lf 11543085067) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 117659958689846) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412361) (lf 7305631303900850290696) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312604388730732592) (lf 96768029491236) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 963872583899070522) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 7379517379178834346028) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 828755799320117260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 13154844740) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1026915279751708696) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 8412679167994082541622) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 8560145015501272629268) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359035)) (node (node (lf 35736342749209) (lf 819740901605031964) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 6494019610548032061466) (lf 135805726941351) (lf 135805726941351)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 1116978477548437532) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 8486511197877514797142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835916005) (lf 90170691190816) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1400971) (lf 14630871130) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 14630469696) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 104462731952136) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 122056931524646) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 981902372551442443) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 8043681230626878980140) (lf 16644513974) (lf 16644513974)) (node (lf 6510321693) (lf 8191210129628363997196) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 8191246185913173721150) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1035937872303685656) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 9150485882748046737466) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 828750302432985110) (lf 15369789603) (lf 15369789603)) (lf 3293511))) (node (node (node (lf 1597603) (lf 196619) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 9150548916650155622428) (lf 15369347237) (lf 15369347237)) (node (lf 14027366541) (lf 1117018059967430756) (lf 14027366541) (lf 14027366541)) (node (lf 15168258218) (lf 7453340377673756033056) (lf 15168258218) (lf 15168258218))) (node (node (lf 253963) (lf 819749693805658123) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 123159530176596) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509879316) (lf 7010438364923710062604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583272) (lf 855785096081817648) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295474325) (lf 1117019160485757030) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 1008900882047959084) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 8781650055176219508748) (lf 6510338135) (lf 6510338135)) (node (lf 3293467) (lf 122059079008326) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084564) (lf 136347495825432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56629748359235) (lf 109958679560256) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909316706469) (lf 8560081966206000955414) (lf 125909316706469) (lf 125909316706469)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 10469212167) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 116559775957036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 81372987424776) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946257) (lf 8560226086891635212320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695919) (lf 954863185621057590) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 125359358771296) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631495) (lf 7453205258689818394636) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105565) (lf 114361021104176) (lf 2105565) (lf 2105565))) (node (node (lf 963857191810515078) (lf 12482723864) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015844126878) (lf 1026920777310011446) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708973774) (lf 8560009907512451268628) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162411)) (node (node (lf 10805829783) (lf 7379472334386467536924) (lf 10805829783) (lf 10805829783)) (node (lf 127008023109831) (lf 125351842578496) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 8560226081394077073430) (lf 128108608643271) (lf 128108608643271)) (lf 3506533))) (node (node (node (lf 9739988966106397196292) (lf 12482723847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 126456051843126) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 8560009900915381501960) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 8191210142822503530532) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 102262098051083) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 819749697698054188) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765561280206010400794) (lf 8191120057635816423436) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3482023) (lf 999907981276201030) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 900819985864507416) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 7674737328758622568468) (lf 123710025113761) (lf 123710025113761)) (lf 3506491)) (node (node (lf 35736342732817) (lf 7822257242551085383708) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874249) (lf 1035937872975020104) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 828759098794573850) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 8412616103305648078876) (lf 15235063971) (lf 15235063971)) (node (lf 1663171) (lf 9150621006130030886998) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 6494019613846566944800) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887580933094851559428) (lf 15301927012) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 917568) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 8560172030501967134728) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 96768432144426) (lf 7986798679) (lf 7986798679))) (node (node (lf 945840594210685075) (lf 1035945571099918422) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11584834534455804051482) (lf 900814490990870572) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1810651) (lf 8191246158425383026700) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 130854635290686) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 981902372551442456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14295834821) (lf 9150539925943575281722) (lf 14295834821) (lf 14295834821)) (node (lf 1859779) (lf 87970996813846) (lf 1859779) (lf 1859779)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 100064618266648) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 114362766885004) (lf 101166881873968) (lf 114362766885004) (lf 114362766885004)) (node (lf 7315693613) (lf 8560145022098342395936) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 954857684640038923) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 6272586616372495335436) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 1044936280431722544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30238247673875) (lf 837755296490422296) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362592315) (lf 7896044233139708969014) (lf 4362592315) (lf 4362592315)) (node (lf 6376087639) (lf 7674521155976508391444) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 127557308317776) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 10469507100) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 981902372551442496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 12349259798) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277151))) (node (node (node (lf 7231862348606289805445) (lf 774704900767711243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 125355869110316) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 828744803935240200) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 130852622024736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 1008906378532012043) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 126459138850916) (lf 3959840803) (lf 3959840803)) (node (lf 1108007568553951430) (lf 8560009903114404757516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652382) (lf 130853695766576) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143619768341) (lf 14362001432) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 7822320307239519846454) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926440472734) (lf 7453250299084138692628) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391789)) (node (node (lf 12819095707) (lf 8412490002516081475612) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489772093574) (lf 8412670170690432434248) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 130851950936086) (lf 131407277777063) (lf 131407277777063)) (lf 3285391))) (node (node (node (lf 900799099506311300) (lf 1105984) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 109963645616186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078722576) (lf 93467615510536) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13651122103079349665842) (lf 122056797306916) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 119852807749643) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 8412553061706957799468) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 7674638245168773726220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 1044949475108126800) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 109955995140120) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942032) (lf 114359142055956) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375425)) (node (node (lf 53330676293649) (lf 8412553052910864777244) (lf 53330676293649) (lf 53330676293649)) (node (lf 128107132035271) (lf 8412679184486756958292) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870067985174806694) (lf 909828290133966874) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 117656804573195) (lf 1204359) (lf 1204359)) (node (lf 1017906985415508131) (lf 7896161312436369653788) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14698504387) (lf 1008926170815397978) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093896) (lf 96767761055776) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10537279629) (lf 15435874315) (lf 10537279629) (lf 10537279629)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 114358336749576) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 7453340383171314171946) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 1008926169741606923) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12752216218) (lf 963864885774172204) (lf 12752216218) (lf 12752216218)) (node (lf 15101304989) (lf 114358605185036) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 8560181070686570725444) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 119854284357656) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853765) (lf 981886980865081402) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 7305649325995941199894) (lf 57731139018789) (lf 57731139018789)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 116557292929048) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 909831586185822270) (lf 5436465227) (lf 5436465227)) (node (lf 7584210991) (lf 8191237162221244547104) (lf 7584210991) (lf 7584210991))) (node (node (lf 1302667) (lf 1008900880973791243) (lf 1302667) (lf 1302667)) (node (lf 62125695672337) (lf 126458199326806) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112082825364) (lf 7453178237092054122508) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200477880) (lf 8560145030894435418160) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 47832447000599) (lf 981870486713761816) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592287) (lf 8486340043499488362550) (lf 4362592287) (lf 4362592287)) (node (lf 105784551419033653416149022) (lf 7305604288900155785236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 130857453863016) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 123155772080156) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 1008926169741606976) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616135) (lf 8560145016600784257046) (lf 61029942616135) (lf 61029942616135)) (lf 3440993))) (node (node (node (lf 319495) (lf 963856091224653852) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 102266795671606) (lf 12550774955) (lf 12550774955)) (node (lf 14966972615) (lf 8559964864919107715080) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 7305676355290286866468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 1116992772206690358) (lf 3288473609) (lf 3288473609)) (node (lf 12349374612) (lf 136354877866086) (lf 12349374612) (lf 12349374612)) (node (lf 1108007568553853078) (lf 8560027917512914272268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018081) (lf 12752191550) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261025489527685140) (lf 15435874328) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1441187619047604256) (lf 8486403093894271664182) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 12349243412) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 14966841503) (lf 819740898383806492) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 8265105225299742343240) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 87971265249306) (lf 131407143526599) (lf 131407143526599)) (lf 3408241))) (node (node (node (lf 109960827576452) (lf 13422878792) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 96766150443016) (lf 15101206729) (lf 15101206729)) (node (lf 16510632146) (lf 12349390886) (lf 16510632146) (lf 16510632146))) (node (node (lf 1204243) (lf 9060614208) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 900814488306450476) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253801626) (lf 8781442889593360089100) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 1071978769453793374) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 125351036977176) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 963872580610555962) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 130851816718356) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3506497)) (node (node (lf 123705863938193) (lf 900805692213428252) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107132035209) (lf 9150566961834990714964) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731273498697) (lf 8191210137324945391642) (lf 57731273498697) (lf 57731273498697)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p32539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x297a59bc33b166d1d3602d874ca06f1bec3ad474d806e01ba3a2c15b01ba0a4c37ec05b0dfa1ee43a68239001e001481b46fd80b61bf4390904e847b1d1411e50938172032c16850918682238a81cc013016640e4372508f82160b723aac7b90ea9423606784868f0b1fac3c25031821640c23c8c7750f211bae37580b28e1b1c34059471781661c5c2384f7f816611d438bcf7f0e15047e01a805b01ba06340388717023d422e83d8360a07f084c81f50898df61c0a129c31304a5421e28384930a5213aa811c067204542160eb908385520d3a840c08704a541d63409074a0ff0c9c19b8358a0fb20443b4c8030ed141be031804520391e76031906e8e131e743ba87088e0f1d543dc87069f5b022c07682831f5941ee3f8877aa0f3088417046af8d5e1b343f788031001413605c80c520991ac6340848d0a121ac2378c6f10f49408e1539022a0ef3f042b150758d121aba807c8110f5f200c3d74767a08a1d9c407900e8fe31fcc3f847138e2602ca839c11905b941c63d587c3102d1e8640187a0a0df03cc8264ffd86b23ff43b3506d8d2614bc36d506b8bfa3dba822c2d506820c5a595c0eb20891c5e38b87fd0df12c865958537164141a622b80d0a0cf118c2aa5027817202fc813503180ca076c818475181e2080212ac255016640e43a8474f8ff61d3a3a4c7eb0e9141963a086fb8fd61bea82fc05f20bd01d60748074a0c701740599049028d4186407876686a703341a94077808a01da82fc03500dd1c063fe8700a0ab203436d4f738d024024406c6cd1ee62032823cf590f8d3eb602680aa8f1f021c02f821120aa09543a387fd0ea11d167d687488dd71c2c3fd86fe8dd31e4405986eb0e291b8e3a2874d0dc61ba437b878f208d417638780b2a08f411c039505b81660ee438790598fd61e2a82bc74d0f721e3a82ac2110475414e0d38200a0a30da426383bca09f01bc0018142858f0b1c059504d808a01d2825c45101a11d763ae80b28e3b1fac38e50498e3a3eb63f5870e8ebb1c447d68142858f1c4c16386e90eb9411e00383b8a08b022c0d390268e331fec38c504380ba00dc06e815b208301bc814c0b320521bda81fc2b300ce0bc4123472d8fae1cb281ec1c1028540ee3fd87448e531ff439447878ff61e1a81cc7fd0e191cf639e81fa830b02340c2474b8216053238fc71f0fae1d2a81bc14300de1c643fd86f68e7f1cfc81ac7fd0e2d40ce374874ca0630bcc0a6502f81da0b32816c74d01661ba43894189811a0622815c211047106260888188a0531fec3855027809602aa812c0670566408e109824680f7018c03d502180ce0acc10982488fc3198c377c6ef0fc1407e34486d91eb61ab21fdc04907f540760788074a03702340c44f5f88be15621a6c6891ebd0d2e1a680cb06954066066834ea02f0e5c3b2c52109751bce3798764a02b086c33f50138c261aea358c4af0f4a1ac4378c6f10fed404628781ed0ac5403e3bb835aa01b027c21e500b82ce065a37ac7ed0dea2034804c6890db51bb63f886ed0ef60d627f7c1df1fde0d3a7f4c6cd0aca3fa440050078d420c3435f50058f821bc4801c77f06b54006365835a9fff3e7c0184ffd8dea1dda7fdc7770dea20347fb4ff9842a013411a4ff3892e3fca7fbc6950db53fd624b85231fe704bc25e4ff18eee1d7e407875e9fdf033c2ab4fed8ac23fae3d08fe990061ef27f3c6810d613f9628b86d09fc704fc17647a38fe61e8a3d6c7ad101e1cca393c6f10e4d3f8602882349fbf1ecc3e1876e9fbb203c3d64fdb8dda1d8c1764fd989921e7c3d3c80f0f4d3f5e292809f03fe06c27eac69b1fa704fc2654fd1855e09a27e7c2c103e60d827e6c521074610d27e5c6df0d753f2628b841908693f1e36b8661101a203c3ee4fc58d5a3f0e2b08fc18fe21fcc3df4fbf8d2a0cec1754fbd8d0a122c2564fbb80c603cc03a4fb98b9e19fa7dbcc9f07c632627dac6df0d853ece05c80bd0aa93ec605e80cd04053ebe03483d30d460f4203bc06301e201da3c6c78d1f5b1f5c38f4fab87a63ea62e785d90cfd3e9e06180c900613e963198fa38d0616a47d0c6cd0f961fcc4024f9f842e19fa7cec06908b20f427cdc69f0a9d3e6623180d09f2f043c2544f958a3a10e27c9c6790cfa136a7c8c45503a615427c7c69d0d813e360788f8b80c601d27c4c10b02653e1e28e843c841702dc0628206840b082c05c82049f0b0b4406582069f07188430d869d0cfd3e0607b82d09eff1fec3cb44df8556192a26cc4df0cf613627bec5750ae61b422b5c56d0ad61b422a9c4db09b21a8c229806907e20dac1e9454f8aa603342a743fb80c603d41fd80769ef71b341ac880110061de27bcc233045600c27bbc5250da13dd627486cd0f5a3dce40787fe9ee308641344f6f8d021abc2d28f6d8fde1f2640187c89ed709dc36687590fc6201a7b4c51d0da13d9e09582dc9ecb141c2754f63821e04540d7447d88fa12140684f618d021a242f985f70bf218e47afc6af1ebb1b647adc7ed1eb3203c4064f578d021a343584f55822a060a7a9c67d0cf617cc2f682b5048d3d46340868f0d613d3e7a78327065e27ea7a7ca0d06562e227a6c49b093a00c27a5c635057a199a7a4c2d5066a3d1e1938314849f0864156824e9e8b141c2948f43892613a27a0c2bd0c6a09da356c6810d59) (ReplayFast.packedGroup 6 0x126425e519b883244aa8ccc179064513c629b84f0a32f12642605195866e0c628c9c22f05c1462628b86890b16106427d91890c51464635384e0a31f1a9c183518d873a462e24b84bea31318e429386d6a30f0cec1765185892e12f28c1c3a30b71460612f8322a2ff149c27e517d8b1618a28bdc333063d45e628b841909f545de28c917582f213f28b9c39d0b6545c62c78030a2df14ac276516d8f6245ae3d184aea2d31a247f35167855e0d3a8b2c7bd0f7e1e843f884af0cda3f9a8b1c1f50ad145861bf85a2a2bf04b4260515d8b1e1634018514d8a1e45328adc49909f5451e2849146a2b341ec1ad515783fe07f406851558fe23d428a9c12f05c109e615e8278a2a3097c315514f84be0c728a6c08501060cbc0f88198a297421c3d891498fe23f9a8a3c48d09dd451604580eb01a1450e28b8500a20303e488047e587721f9403950ad83a603e4856478d80ba131c08f878d028d1bfe01d805d01ae450c3f187190dfd450e0c98094a2830a541ab8344a27f1644314513d852a0d5c3898773068944ee28f81b4a2731f9403851379d920f847614d1d9a3a1714688454b8a96127c27d513583aa04440c0513389ea3d52898c0bd0b2243622bec57d0d9e15e2897c1d5029944b60e382e7028544ae24f85130a8213ea894c0db007e0262893c181030a045427d5125839e0822891c1d10411433e2cc90ce8bcb177c2f2867ea2431104793511f811606ca88ec2a9059d446e1bb83750cfd44667be8204a22f114c1e95115892e12ea889c48d09d1444607d82d0a21f0fcc1e9510d81da0b42885c03300dd44262b78208a20f07740a6473d8e321cf2882c58b0b6542de03290b6a207032c10051018ade081a87fc5210da143f618981c302d143ee110828aa1f30aa41684f9983be3e6287bc64b21eb164431750f3892e405a878c371075543be11d8011077143b623190d89f330adc7cc44d588be13541eb50eb8b1618ba874c5910be5419683281faa1cf0ff403d50e58a4212f2871c45307a143862ea83d8a1bf02ec05c834ea1bb3e7c11a50db8f061cf284ec7832139436615b864aa1af0dac1ec50d589a61fea85cc46106d60f4a851c0471f15427e1b283b8a12f114c1ec50958f021b3282bc1d10401414631987c2a08714940d7503d856e0d3a815c5b107553eae3668f858f020d6a1b8c37106de19fa7a0c2b706a1203e0228f8a901720143e085609013200c0a747538ea61d24815480782b640f2401c6a70609200682b83b88dd7020c37547fd80be425211ec05f04791fee0348faa8dc7018437147f38376410a129c08704a5047e22490508207040c08f47eb81ee3e123f1c1bb21711d160dd87448fb7110484f47d98106428a3c7c2990f1d01ce02d807280df016c037407180b601c22d3c6830b4d05a604281688473017c11c4099810602620b5c08502d505b6042816c877701841dd43b980c20ee204ac08301290ede03083b6877b01841de423f80be08fa11dc05f0475051e02e8146828b01740a2414380ba050a207c089081d025e04180968137020c04d44b18d0a12c225ac685096912ce34284b2895f1a1425744ad8d0a12b23ebc32d1e8116a634185a88b471a0c2d145a58d0616923e9c7f30fa51ea63f987a88ec71fcc3b147258fe61c923e5c7f30f951f0e40188008eaf200c3ab473590061cd2009c7eb00251e0e3fd90968f031e0c3c047718f061dc239dc7830e751f063e187c08f671f0c3d947ab8f861eaa3d2c7c30f491ce63e187388fab1f8c3ea47cd8fc61f32373c80f0dcd1f4640787d08eeb1dd43ed47b98f721f623dbc7d70f6d1b963fe86e48e871ff43a146cd90161b32402c8090d99200640086cc8fff1ffc36647e9900e1b323f3c8050d9919de3f486768dcf1f9c33b40138dce004a372c6e5002540ae02f902aa07b041402e903c8ea307443a850d38d3e1afa7e8c08f1fa1091e03382468497019c125424980ce0922126c067049909a604782689ee3023c7b843d380d20f4a0a6c0650299054e032815282ab01940aa407d80c601f2055c08b015505460328150829f01940a7407980c601e27aac08d1ea9060e0468182830302340c04187811a061a1eac06907a90f5e03483d687a301a41e84f9d86e63e72127c067049d43460e7874b80ca1d2a867c5970061433637086d08eb31f8c3ac505f81be417a865c065039e0532864c69f0d75407603281cf20393e462b78f9087b301a41ec50c783a61562862c5550aae430e24f85008ee71ee43b950c196720cdc5a550bf838e1bf23cac7750f2942f61a780b905a142ee04180d904ea00f404a50b98202055c0a150af811a076485750b7839e034285ac213046942ce1e484dca163018c02380788e23180c7e340b38e2202ca03ac04300c601d27c6c0471f193eee0238fbaa15f03ec856c45501a11bae3758098a157277419d89eaa03b053400c901c80ff012403f50498cae11ca3f2c7870ded1e263f287830f020d82394c7290f1108f611e80b2a0570a64815478b811e0a94068470f816641240a2470b81661c2c38787fb0fd61bdc3c58071000e0eda854c8110dad429e17386fca14b02f416850a380660262850c6fb0ea5427e02d83e50771426684c80b2a13b1e5c239509b8dd6025284cc70f0df601ca38ac7150165425e38580b2a12b40b411d504f866e)) (q (ReplayFast.packedGroup 6 0x33361de83db019202dc2438ef4910f008c00a902a85a722a41698886997b32f46ed8191199932f60c9818d19790ef61de92cf25a24b7606280b704114b660ad8d389b2701a40328d9302b2351a629c6890dad242620c8628891f13dc2aa43bd80d20ef4236c0631931119e054843c877b119c236846b0e3e0f8c1f283dd126241d43f787ed0fee1e847ac87c125b224242868fbd096a12b42b1866d091e0ef40ab8848877b208c033806500c6016462986db0dae06f414f85c50dd20ef296cd2d90e3e0f741f283db00c6325496dc3a30c414b661f183e500c6328a96bc33720111f963d087bd002314342b14005802200143f24dc187d6370209dc50720a904de09d813720714b563199268a5a701a40318ca107ca3cba968c06900ca0f946e3815b1c8d4b3e2358848a06f1a8418692ac858b40dc16252c7818a01a40328dcd1e560b9c2e28f111e823ce238fc71f258d4b36199830aa5973684638815b1c1d4b2624b84dca58f01946e992bf018a02dc1048e53258b056c41652c3a2223b4a960c67d202d4afe0318ca098b7019403484d911151c7e06480c500d201942ab85550d3e127c26e423f847e1c7c0a34c4d98b6055c62648fd867623f295ec06900ce1a7487452bb86763fdc95cc359256f1e0440c52a9a5523f5269bc15b02ba34da95ac0c7016e0b42959c27d05914ac628c86d0a55f08bc16d52ad80ce019418452ab8b1217ca954c7a70f754a9e06480b7090d4a9631286270bd945060de9140a5470a4c3fe46e38dc608ea950cff106b51e4e33e821e81d30a8411d4043808603a23aac43f081e0e1c3c287928e5f11841e944f5819a02f410443138c8e0a462c885ec84a713d480d4095a02a091a007c31304de02540b48003001e0a4204ac72f0e5a1d543828253000a0252383cf77015505b6273816c85230a44383529f80ba0724389529d89420dee1bd867ea53702dc05a836d00a600c294cc1a12371152e28b84110a9503a60748078a4a34944322529783ea4a568ac9074a5271e8c3bd52918aee0bbc23e528f8fde1f242d147ad8f5a0662946c68b0d594a2e24b92898d4e19fa84bc407212e102a943c04500f54a160e891e8a38314348e05283883210ea937c58924dd4a0635384d6a4ff1b3c2098438a4fb04a4170527b8a0e14ac274527981520a2293bc38f074200c293ac33b23fd43d6048808f21e949ce74e8d0504de3ada938c511023a4722937c6110b6549b6048808d0a3213fa935c0c3016a121a934d1ed0ac5496e28e925aa4cf11fc2bf52659eb21b6292dc091011e43ac0458029002e496a259c119096519de33b87a50959498e2928438a4c318e436c525f8f861fbc83a525d8122023c875525b887610e423f83aaa4b31b343b89044a4af022c0479234a4ab022c0468523025e06ca859c6a32165494e28d9184a4a31ee4389524f8d020d041a6524da2921f9a925c27104da33d2732c0c3017e024404690c30aae13fa66dccdb04de3992924c7e7248f1fc48b45245891a12ba921c5291ba54906048808d0a2a49027f1c69b1fc5490624c8500a47f1d8c91ec13505d948ee2e6867ea4731fa437786608fc31f843f452378fd21f342d15235845e0a2a919c0c3018202440478d45a1ee18b269ec80d0db119963f486ef0cc9329e69e8ca71a8a06446654fdb9fb6204a69ecd3d1bb148c629584eaa187024404690c280e300cc03890890fb148be01280bf029933060c9818d198145ae8b587e6a34b469425646af8d021aba69ecd3d032632ea653c18d031e329a916c19119a548ae1568219049148a61f6859f1545489e153921ea44b117c3fd5223843a19fa910c7af0f7a158a90fc2130491443e1b5910ea43b03dc1644449811211243c1521b853e072c82e4c4581b2038c622521983ae0c6c0c052178d221b6290ac0f72427074406852119dce0fac77a520f88c20f5a906c21504d1482e01691df1e9a04ca5f7c60b0c0e2fba904c6332395481e30086050bfa2faa902cf3f1d2217147985203891a13aa900c6070b523db435651ff865a0d6a8fec3c100610bbe03282eea2eb127c8ba4ff38a3e3fca8fdc05521e147ce8f9830ea3f30cb415e8f7aa3ef198c8fac6ef0fe947ce0e882090dbe080428f86d0a27344e41db51f19f1a0b82337d00f09d50bbe03484d885d30ba433782ee8e0f09bc383508187d6370a383c0950e0e4202082c1c1020a05a28f7d089012947b63e08804a3d7035401991010316025a8f4c08f055e03428f3c6e50df11c3e02e870ea143428484051e584de478e1089080a3c3015401851df8b264776352867e8b7f11342df83b8a3b7033c05e8249003601e28ecc1d5022205528ebc45f07ad46ae22c91aa8f7f0c6c7e842d38a1a15843de87bf0f421fc425a84af07be19b435642cb85a602ec16551d586823d447ad86daa3a7149405481b4a3a31b2c8e4852f0f3e473e7ac86d6a39b27bc1978b7ca397160c2d251c9891612ba3e3c5cb0fa21f1a8e0c48b2381471e297906d238b158c8e1c7c1102d470683684af0f46204a8dfc51b097546f634486b0a377127c27e51b9821a06028dbc397098546d625d91b38cfa16ca8d8c499202d46be1578350a35b126425d5195864e46528d5c37307a546a68d284b4a34f1fa43778666a34b1e9440251a38dbe1b428d0c52b233f141c2b1519d8a2a) (ReplayFast.packedGroup 6 0x19c032801f002a062c0c9818d10423a246e28d131c0a06ec055818104d60c443a78fad04fe39c4752874d041e0a64850474f803e03140c0831100ca01a46e280671d123b1c422905f214e1bdc785874f2432478c752482180d201946e38ccd00d6062c23683eb1042064c03488231a2923ce28b8438904711b403592b5104621140dd83eb02ba037403484291d821d1485382e51e1e3c0a411c845018a007c0dd818102ba037403488f3104610fc79348f3810e0224751831b214e3c22422c069003e0a4c14f82991d72486474a48238376057406e803500b24102410c18d02ba0374034806700ca016465e8de51b1238040dd84291c064ad4044843f1be2417c149902885a720840dd806500d206fc6e4856b05a520861ed80c9016e121c236806b108a1d0441186fb00d2019c745882102ba046482f8827018e02dc03491d3085e0b3489b482388da01ac0ae81192276208c41348458ab611b4035815d01ba07ec411c06b08da20840c980691a2920860c5815d00d210bc78e80b7002a10bc28e80ab0232130c41f82e1070608bc42243bd8abe0ef2372c1931041084604382110dc9208606b80968fe716cc37ec67d098117d603480670d4617ca2e4c2e70e8915e6832806e8acf09d404c43b38b1216ca11cc20f04710ebe31d85c884071bc483a41378c760cec90b406b826e01ac216820300d2018c6278d7107c235aa101c06b0d9e159a09bc06b026e01a42fa83af04060ecc7958e470abe224a1d9c3af0406149c177806510460f946208dcc8407031405b81a904050ebe00f80150a3e146c099406b826e149c177806700ca018c95a83b3122217d4035846d089631fc64f8c5d18ea039c14984c7103e0b6494f8c712066083c11c810785ca0b9c7878c8e80d724440358069199a149c0328f2b1d92371c07084430526072416c8e73006e041c96e8e470abe20843f94107818a02dc03480590af208040c581a71a2a020c13a909a80d7244429382ef00ce019422586e707ce0f947468dcd18863b3c16c81c9098e037c3878e75103e01ac107902b254615dc1d786b9020d0ece95a813700ca016473b8e8f05a61bf41f083e711e6316c69c8dab1b86037c16c8f7d1b42365c01b842f037e0ecc6594c5b826e316c37e48f38a4e0bbc03380651aa636947438e91098e23ca37ec06900ce3a2c03480651b8e4ad403486fd1d9123ce47989188dfb39dc16980690dfa056c7be8e468dfb0a4c73b80df026e072437e90a705ca01a47868f0f818e03141a8470f889601640e484c7103e000e06f82930f061c3c37b800300dd3a3e03481370a4e0bbc0328eed188236da73bc13700d2018c64c806518ba316e263852718b523ce23282d9085e0a3445c86d10bf21ae448e88f31e9647d483a45f580d217d46b883e51aed3106263888a922301a496f8eed07ca3bd23fec6e70ff9240e78e83ed1e6120961f083e71e49208e29382ef00ca018c6358c9f18ba157c263891088db01a423647fd80d2018c7db8ca28dcf0f941f38f3688d308443fe41378dce04dc95f84691ed120761288f4888d311a440e8069256a3b2240ec0c707ca20742b692b51d9d20769618f3488d3019c032805901be11a41f283e1103a208c77c8f231e6a374c16c85751cee394c217803703760ecc6934823818e031403285710ada39346e6874505ca0b9c1a88f10903b3a3c2b68e8c88d301a47768ccd08d201a416c8e7288d323fc36f806908d2473c107829301be1d1440e87f3104a208c30690751eb63fda47fc06900ca371a234c6df08d24b4c78788ff1206183462052d380d2473e79785711c8d3c3e06380c500d201941ab8f0f06a20b943a28dc69e1f3c2c2b68f0e988323fc48190750d1218f48e744698dbe01a41f792d3088a11a4620857111fe24c4723835706994afe09b86e700d2018c96d8c9925be01a40318fb7257e327c220851d05b231c4368806700c631d4107806518ba031c06280590dbe15c495a8c6b18fe06ec0728293103a323c1a882e504721d2482e88251046195c80f481d852606ec02c82e706ae08e440e902ca5c31bd483a52df80c6322a96dc1370ad64afa1d9c293041e09d4375809907661c0c3a4823aa59f05e418f52c78a124912962c6ad239f473c3f652a78d4e0c2a084c2d90211333603480671d151c3679583ef1e6104de09b88928dcf01a46b88137112617d41f28d7b1aee01942b78d39258a35322fac063189d0b4e1ed92a6826f156c16983db019202dc24381368b8f16242da45678a42159a2e1c67d0cf213722b3c01f002a3ddc0994137877a018c64f41098c42187c2c485b8820f0a4c02c870d0e264a8c37290330b8e170c083810904721b9c09b87ed0d5a2132169c5f50bf20b4c66683bd07b64b3c83a87f70f82159c16c92c6a5a3160c2d152c781ba032406380b700ce01942438dcd1d1a39d40ad8037041e01bc37b903b258e0b4476752c780ce3a340328dcd05261d1411d82e5258d4b3e38f88a8a05701946e680c5016e056c1048e4c8beb0ef41ed80c9016e01a42fa84871e5517d61f383bd07b6032405b84871e6d0b4e1de83db019202dc16985f507ce121c6bc45f5877a0f6c06480b700d240aa2f8c5f50cf217c2169c3bd07b6032405b806905a640ae2438d6e9bb714848c242d3877a0f6c38f83e1254e35a496d871f05a5))) (q (q (ReplayFast.packedGroup 6 0x1ebc7a2528f88a2121a4d0c1f103d62682941c6a30bed492e349853720a948b68e1856092ff25fc504521b819a0d4290cc52f1809457e29083a522bd3cb619a8f2ca42f0cec7965215855e48260eb834ea25f18cc89752078056406a8f7c48101a147b633e85eca3d71284018508ba1163f9a8f1c1e323ab04648e951d18d2a0cec36c4f278c0244a47938812a39f19f433c84d6a39b0e6493751758c76180480f516f83aa04440c1513981f2121a899c6070cc544be303925ea25b183c2c491008767183c1d951298d2218ec36b51258d3e135a880c69d0bd9429e246927aa14312b426483dd0ac1426e018870d894619fa373c6e70e1941967ac906c981f14dc607505f8a564b82829ce110b4238fa820c0e7213940ee9088c8aa06b04743585033819608227e0cfc120e91bd637a8fe6a0570cdc5cc50298a5e158a805d06d238600427dbc47f0aed3eb630985ee9eff0e642dc4f7180aa10f27afc39b08793cb68ac8f5084630e9c11885b89e4f1fc483a4f238c76485a78fc1cd01a13c6e1d3843c9e1f07c41084f0b8c661b32784c2a505a125fe0f6897e9e0707c40cb4ec79a9a35dc2af8d7a801f0a540074ec18d2a475239ec0dd0e791c662fd871880d717f403543af8d220eba3aac0f100f90d9e1b3875499b7492c66d4eb980be486a481c69323a11e360e4878c8e9f11943a748ff865623fa412c0f72249159e01e8566838b2094481416d838a05b2752c51725052fbe2fe8bee9d2b036c04b4e8f85524852278c49309e13a2e283916e823f018408f410382ba040a6f2c5191bc9370e28a8dc2891f0764247414583b2051206bd25301ad1b9601d86e488cf14942334c4581be3112744c5fb241139de19d8ff69ceb14348e44e738a3245d2738c111225d39ae0e991008fc701743f147d981aa1f62129c1d904a5397e36f90d29c0b07648994e01855a3dc2002c5c5000937960bc84fe9bc3118c6e4c2b101a11bc63788f569b8b02140448489093213bc48f4dc382f224626e0c213048d369694090d08e170a9c126400d8e16000400691389b43042c00c802d1bb60eaa6cfc2130495364e31985a28dc7162c2da43bb86ca0eea002c0050dc536260ef85549aa74734193832b140134e6193832b1405041e083922d1bbd345628d84bc98b7182462d4d138d4e1a941ea4c2d8c12180c3068c2c8e9f0f943a74ccd8d4a16242f64c9d9552180455246e78dce3eda63bc0f305a11c3665186e78dce1c32638caa318b7183456d4bf18bf618243038bf097db2fb49038be880df00cc0374c43899e3d7a129c11504a531060228f889867085411a4919893213f2488c1d9237123fe285900a910f165401848238d124b12410c5d50e5d01be06a91ef00dd201e08a84f920351cf60e0815b0e7a201a40fc1cf01d6414a247c45b091d1ff62cb84170c511f1e0ed83508e9b097c14347198b06482431d87c68dd70a54073865f1efd0ede02780aa83270d94220803f22521bac381813d20b20eda074c07d00f602f400e83d080d71a2c2c1928f0d59008e2e280e88043032405b806507b60084011871907ca37342438023004201ac032871907c2370c1f28dcd085e32cc08c874d1b2e064c0ae913b104d1d3638c806507ca3df46e6471980ca018c62e46f98a4a06d22bcc5b105c115be29084c088db122425644498a12123425643b18dae3d6c7f342cd841e4a8a112c6ed20e908468f68568828b13dc0c14123895219fa011c023122201aa083c193031a330a06bc06500d2136406480c5233a1552011c06b020200840318225004631ac0dd80d708820ec42238c9f028a327438d84210e02325402086e5084a311a06bc22500c601ac0118c6b00ce31d40108107103606ec031806718ea040406380b700b21f8c38d81230eba039406b80e3193e311c63f842f192a0d94020821118ee09fc166412380ce018c63a8293256a31fa011c02325ba14740914023844a00841ed80c9016e008c24343bd86c215a41a6c7c10efd008e031856f05de008c650422580c601ac0ab8c6b018a02dc112820885a719ec185422587b61474031806b02ae31ac2bc81238042018c64f844100d23edc3fe8c3300ce31d4035810102461b4495a86b90ae231fc1778ca10526039c0e484c71232207c48e865720c60b9c1a6412380d6018c416809902b2322a04cc0651b6d008e263884080430b4c034874d1d920f6c41082d300d611b401a80690046005447f81590202008404c8ccd0526417c37b86f9207640d43a181231ce6083c11d85bd077a0eac2cd8224877b0e8c30d409980d20ef2010c8ff00d200843868d150842056406f80c500d2019c02c8e8b1e4e0a4c82f86f70df21c048f584491e5d008647f810102b2037c01a83db00d2333482f86f70df21c643809035024634540348021012e02640c8856704d609bc4118de10f7e397a224c1c90891048e44384ab0245208e03480651b3e39ac080912c904311b403582d31042208c488c1591059211615e832d06c1208e03480651b823712410c3db0af11d3e3a783eb07da3cb23a7cf1b07de3c7a3a6c0c71f0115e606480b71efa121a1dec70d085e240a169c06b08da0b4c08c8d9310590b4e034806505a61d341de81bb1b8d0ef60348f2b08da01ac0ae80dd006a15e42ad83bc8e9b0b4c236806b02ba037406280b700d2) (ReplayFast.packedGroup 6 0x2cca827d431209e2982a20c309287f044c33f543d87c60fbc643543b8b6a16342c782e128730494018540b80ce031ca055437819a0f4aa1ac49f281d50ce79f8f150daa3cf2a18c33b068229d2a17c02110fd50b615a82489ebb1a247ae43b18d120ec2001c05f0005504ea09873e96ab2e2c1a08b54981714bc605542b866e0c9c36d907d063150a6353870ca84f148c7a68031024e12f2a12c5271045508e0549262966f0cdc59b541fa3a2507c36c4999933236f27a3c3371e8d26660ac8c8e932f265c4cd853713310036030800c968f2df41a08b46a8430ceca0fc337168550765c0853716fd506e28f91a2a833043c33f541783a6155aa0ac1d1069d504e0e981aea823149421d4c9d993a2a9aa07c51909f5503619b8f22a8170194062834f0605027604e81b0a813129c27e540786aa407aa02c6df200d500e35185eea803137488384d6a58710249618f8aa7ff05e42804c178d22305a9fec0bb01720d429fdc36b07a930c62ff8c30a59b1a4c96653f98c16181c5534fd38a6e3f4a9fbc6a50bdd2ede246848b176d44be341912e9fa7124c7e953f58a8239ca9c0d3810ffd4fce293857aa7e31a4c83886d6a7df046425853eda56e1b62809c69d0dbe404a337c6930a6e124c33786d6a7d71b7c93353e9817a1562406c33b101a3c8a266c4cd0b8a0ba25fdc48d09262fea9f3c48308f603429f2c67d09364ce29f1c6a30cfe221e2c98886a7c34c6c01852cd8f4e3d64249853709961b6c09a92cca7bf419c2f653dd8a1212349edc53726014f661c884c0a7af00bc11a53d58d2604fc73b9071a0e2132a9e9c67509d54f4624693018fde1fb43d78f59260213aa9e7c0e521391bd634486f4a79b14345565247a0da491c40953cb80aa43729e4c40d09d14f1e3ab8778a78b12842c99306a78712848ef53c18a1a14ac918900f1fed4efe38484708ddb181c15e86eca77b094413b53bb861e0b729dcc30f05b5499693287dca76f0c349d553b58d0a142497f47b786760d6229fc0b30f6e14fa9d9c30d0c263e3a9d8c0a50df11f2e3e58e88a75f05940d751c5a38a1b6a9d6c13f148d3d1628392211e894eae09782dca12b0cb484a9274a753088416d53a7865a4d829afc7c30ef24d7a9d2c52b0a5e30224cbc52b0a5e265a3c4c7890ccd4e8e9cb8358a6f704fc6d751b78a4a04bc8db437d877e0df28f7c47923dd4d769bd935ca74305e49aa47a9892614a43d49086a73f446c1ec4d759aea372c0ab8e4aa73b136c26e845f0aa94e6e94984b4a73302f42ab4f5d9eba3f9a9cbc6ef0ef9452e346914aa71b0ccc9c68276a72b12847bc539382260542954d2a90ac14e4615e8a8aa71f0ccc9c6c25106394c969928f44a71712841e0837ca713055c2b14665857a0cb43325387857a2a3a9c2c30d0d814526250867e8f6314ac286868922921ec4409930124611f8615e87e0a7070c3416e53819fba13aa9bfc12b26fb08cc170537b8f621e8c22453798a5e44a29bbc04f03653f5624985291fa94dd61bf8448a6e70bc418e51af864646bc18f5371857a198a9b7ca5526db0af4548536b842617ca854c7c321514da624f9338a6cf11942938560a5b7162496d53638d464d8a9b2c5890b6d4b6e1e492daa6c70f242f9536183ea0d829afc2bd06c13f0e7e18fe6a6bb12347b2535b8b124772918c48d24613c6e29280a51e35080e10184b0a6b343442a9535788b6155a85fc29f05ce056406f90be8b9336dc73f8c8b1d6a38ac2e48edea49b1a0492653558e7e0c7c9a9c1d1035d4d46152902ea69f04bc29184c2864302340478320a69b157c767534b9c663c442af8f12a23f023488f5349841206c239fc1af036603ac10441fb863a188c33f412182421cfc0fd53479f4e02fc2aa53458c1e1b029a1c52f245a314a95cd2b90db14d0629b8c52a67f47dc83a533d8c761804330533b84864ce62f985ef266f11841e85335a3a20cec95c53338a5e208a998c16509dd4cbe3eb87590efa0d62996c7c30ef20d82995c52f20214ca61da83ae8f531ec43d48fd4a64f125c89253258f521ec2991c04b01554c860f681969e07143c781531f8c6e01aa90cc52b24314c7619d906ca6371a942ca867ea63314dc2958c12a62f4c5c610850b147d4c5e283850f146d4c3e33e867b261d4c5629080a5074a10f2989c50713794c465028507140d4c3e12185f6981b14dc606530da0ee3f9a985c37f098149263409248a613096c14553078d4619fa801c73920054c161a3831c9ff73fec1ad53038a2a126402a805109814c06804816522f54bfe19d8f7a8ddb1bb435652fd9f8641d28f6d1ed09ad4bee31b87c2a01b149480652a3a5461ab297cc05507554bde0f1857ca5eb12348d2529d8d4e4a72979c52f0dad1f463e887eca0d7160c345906aa2e316ec2da83a722e142863e087ab0f4a1a4c245852f21414bc63528308a01714bc805446d86fe11b2977c49f2501469634291a4a5db1a8c1e484d6a5bb1a2c96e52eb8c7247421bdc37906f54ba624484aea5cf07c47d552e586760d6a971c2b9050d4b7e253817f09f94b762fe86ac8fcb14bc3f28e74a5b71a8c2f652d38a5e49a2962cf111e1a0f7478252c3880201242044f859f0a206295fc18306453e861a4831c9a630c740eb81829a4b3e842d24cff9a4a33fc32f8d309b4b369426c52a38fde)) (q (ReplayFast.packedGroup 6 0x12641c891beaa9f00c40bf831eaa9b0e4420a843aa7db0cdc9f69450aa970b6c16e80512a795526198850f0f8544ce3199132a113117486c47d9a1121f627b6cf6d1d114806319920084770a4c11d5547880e10bc20455458d1e4562aa1c6a506155506a01928307921882a9fc5910c5554f612f8267046954ee7418db905ce3b82971c327066a3d241ac825125c554e619a9537864e3deaa9ac05305c154cea0c8030aa630c1418481db28824a2c0a74911a286244427d552f84b60c8aa96c32d06b154ae11785c69d870fac761552982320b82a93c521074612eaa92d4290061379620c8de49ccf07647334c5980b63162a90c0df2a41548e5828f23160d548607180e718d1316602e806118b1314e2958c529f8b1a342948fc4a0e3122c349906d0a5e41c2090c10103760482a70c52329c1547e929851b1fb3014c25d47439f7a122c7ec431586820b5418a42238e8e1d0c111551d8a4613027e3c5fb0c761a447e3551b8cf60c125a8cb8706822d42002c44d0009546606a8072aa2f114c1eb4ffd9e920cd47fe55158a42130a93ad1d1256e49d2a89c57701f215ea815c6850a221f0a6a3d02b177532a66a38ca8a1d343a43254d41995635040c78d4c9a8f351c0c78d3eaa23544456d8ae10bf62b7a740ce810ccd5446a888ad90c022b5aa88c5fd0c0e2b72a87cc8b02b636daa86cdab02b631faa85c24d04920be480a42638c92098c3155223a44609a2a84c1d70636449aa83c4e30305361e0de8d86aa0b0da422383b8aa0718d43198b1282ab044c0aa4d3385aa0c5a62ac1dd02a531266998c55189128ee0438085196d251651d894503ea282aa80c5890c1e16d2156c219055a091aa7fc10b209a0532a7ecdc1008e53ee05d8f8aa8cf1cfc0e781ae82230444a3354f981e208224bcc45906e60f6249ec52f12f207d40f8893c92f325e40f68a0289bf0aac85284dea9ef10648a154f582160542a79c2b5049953c60ed8152a9df144492642c581be0b14039519f8a52467aa76c6df219149a62879268a9d71a7c36054e9823a12d2972c32f25c9539e097919ca9cb18ec300924ea9c7148421e54e19e9a12ea11bc333046e0c12a6fc49f2311537620f84faa9b7128c26e50479e46411c74454d986561f0a36bc7bd1022158432986d6a97352e48b454d780ca0c7c08880309fb71a547ed8ff6a097073404680f9209541260739048a9ab06840c1509980b64262125d0150495534e047808b050a21a26f8c3730c5616441ec421d84d208743144d859be236142638df49a6705740ad8d32a9a3162c31549198a2a2462a67c06900ca365c2638e46a99b16448a854cb8d263f6c83653a18a324e82011c44d041e008aa64c40d0c51531e0b39086a98b18e41d854c38a5e2102a60c52f11a14c363b48314a3eb14349864e81a3ea1ab273ec06900ce39f42638e80a97f05640ab8c6ea97b019c03286790611037606f80dd06bd479e8f38072a9770b5419a82eaa9731fbc3d08fbca96f1a949565481873a49baa3ac5e928593c0e1978f029f6f14747db47198d221c62a08c51928e94ffe0549410a7d714749f545678a324ffa06cc0d90acd50262899480a5ab1464a0451ad8a2a46b2905c02f2415064e02e8192a27b1a0c96a475d80ba1d72400c1bd2279008e2e2880100454bee34192faa96b15848e186daa9671a0c3e154b1808a01e2a57c431051945668ac86ac8ac707c42878562a95b357c64581591b6d52ae2958ff6a5b3023404592d8a953022c048843aa89302340488500838b071464a94491945529e0a484dd28aa136aa52c1490611528e79e8f2f07ce3282a50c58d072a16ca97ac50925e931560ae815718a9527e33c8306982f1a2460b549d8bce19fa4b5c33712d5526e0ef834ea9331a942f95497a2ce07440eb81b0a6ab148c9aa8030a92b163c11485b4a927043c0d95491817640ca610c1cd2035302e98c8c0b1841523e0e881aca91b00c40ba831ea2931a9c8a4548ba0f60d7aa44c52f1015521e0ce9485863e07448d75479836a06c40929478a9070bec33f54818a8246eaa3fc25102ca0c62a3ec39509361302a3dc6a30e1951e60468030a693074486f8208a40f023404783229d37481c1344e939d363ad41378d029cbb07341044cdb99b63a4c67482751cb94b6605a80bf26913a5e04892d89ccf077c18f4e6182ea04940d94cdd99ba3a5c67c82711ccd337666e826d04ea33b266eccdd04de39822abc337062d115622a8556859302d406082c8a8ef03dc1045475824a05dc0d953698cf64da2a39c5f128063e72a04c177281151c624f9288a8c3033ca30546f854a0aac315546d809201eaa35c2d91df551a6199901ea8cf07540a7546580aa16ca9a6d34d1c3d447686f911ca8c70cb495c5461817a0b2274ac03f1d29517e6278996a8bb075c80d52d986da00c2627d45d1a9a4b64627545da8ba31740ae8d96a8bb055c0ac8c6aa8b70c2418281db029d51669449395a8524e529f4c0b927d1305e3498c16a8af0acc124545588be0f4aa29ce5519463b546ea87451d21497e340925ea8a30c9c19b835aa89f0c9c822544d882a10d2404c8090605512e7298f1306ae3b4aa24c3df1931511e0b984fca6ab049c0ba9354a88b36dc6458eb51cfe1d1471554439332358aa10d4431ef12d56a108b54a887049416e4b33866e) (q (ReplayFast.packedGroup 6 0x13ac08c93aea30716248c151ed8d460f248f6561b83d6514266fc68519bd586619886350fcd585e22b84e6ac2b0cbc3f35359a6b246fab09d29328a15846288811d0de24722addc1eb1eae41eca2852b79cee4adc9724f2bab763caaaacd5591905088e1078275007a088ab07c6a309b9511e0df81bd25c115362a6944697af1a0c3428bd6ac1b106448884a70266014c0258ea4ac1718bc31496098562192ab03d2650cc109560438254a6b315dc9ac857aa60f1624983560589ba042ca00560384ce087a80ac30706120acc80a4c739c26368c0ad8c72ac030ab418e83230566075c1a855ff86963abaafec30d05b557ee35c86d0abf3126c24e8f792bef569425b82e0abeb41cc25755f3893e45e2930c5810cd649843154161a42619f4a7b405b80ba016c0b05563866e49248b486f50ff21574ab155f1866e41b2623c15b188d53ce07b820092d7162c90995a51d4a0134140896aa503175ca7951fdab124a040a491fca7a7402440887690f5e4f4c18b49cdabe2273419389caabe30cb419489eaa3531a148d455efa2360f42af6c01b005604ca881c0bb220557ae0958125110d57a602990f0809f013c87855e78362012c0d755e580a201340d94207816a02fc10351eb821e47aa9f0d1df27c1578e8ae822f0b7157860868182abbf04340e68182abbb446c1ea55db894e12947bc5221840a38aa5a4cb3716913ace283852b244213aa618c62f08520a2a617cc2f0bf6180c5514c2f954a182456b4c2b8bfe2b625f6cbed185a30bc3058605185530be6168c2f0b3630b46184eb1805e09a415887fc98f3166490946e998f23acc1f58eb08b7f16fc22686e8abb300ac00c8234abaf011c03d55d586564932707ce0f0b3e38f2ae9c25f051557461d2856eab9f1b3c21e55cd845a572e09582e0ab930b6c8c7822d029200c2ae3c1eb25295716336851122d54e8e23f84669e8b164c1e685ec9e77090ca1491e09db34e8c3314cfd865e0c9c4f94cdf8a22337a678c2bd2a59284e2888a1299bf04748b542718a523d12136c27119fa337c1368cf09da311fc7c34c1d983a3cec32a8ed0983b194c32b8ed8980f301c2978c1cab874e9460f55c18c7619baadfd42d0c5556f60658248ab77564c1f58c9888d3019cad44299853211a2a87d50f1c5556e624b9526ab6f04948c95515872e54528b9c67922e556d631c94d0a7b7124c9ed54738c4251caad9c26724ee4412ad8ce9105ce3752ad7d1770ace4d5e7339356aa9b1a9418754d5865a4beaa47c25f0c5d4c26018859904ce484a981c13126060b82909c4190c5d3a66903954d17e600c4731c22726112fce116813105c125ae05580ef1f911e560188f4d07225472398c6cf086a10ec07780aa8e0b19e4182432586060c1419286a70221139e15b9212881f0434a6a416b92d60cec1a08972800f110c06d84e702d61cc439687950e0a103c003809684e32fcc74c82711cd12fce13a826f1cc52fc636781b497df075ca474bed97da2fbc5f88bf288bb192c22e862eab5b022c052948cab57104c89f55a984264782ac3c27d05954ace1b583d0a3b700e41f5807289e713cc0c150ef854a4aca80ad015049101260248f8a8b8301e48ed958688eb0a4c22083e30b8211d43cc90590e9243baad3c3ff2b31439e02490e6a13f11041ee909eab4b162c2dc55a38a3a121a834c0fb20d1568608a959f8bc617ac33f549d8bc25272318c4590c6156761fb90e2a61f4c3c98d559b888a0a8c82e54838226520a834c2ab20d1566607a807c9ffb0c9c7fe50998b2218942f7436981c2426211fc46107b1002e1b483b880130024005823ea083195c820559787f217748ed83d2a3c30dc48f041dd83ba053aacac0bb017a192a039c0e100e511d6073865f08e911a604384688f3756543cd54038b22500aacac7b90c8948ee2c891dc8ba7174c91d5593ab2632541f28f20ab270f741f08c9eab230b6c16e958f80a204caac6c33714f12cf659e8b4f06822e1259ec33b066e2cf25a8cb5106760cdc59f4b4d969a0d045c1558b8296562635384daa88f1464a234cf58a4a10d2672cce5053633d22dfc3650b7d561e00e83d2aabb04043ae4709810e5572038c0d500e111ce3848472ab0b0cbc28783bc91930cbc464496d8646075c18e496b92d625b2abfd5812afd45b6246916d09d12cee19b833b1675560e286850f13755606ac081f503da26daac0ca9103d626faabfc95b12a207c4499557d84920c2aa58c0f529612cce19d8b3293db0cbc19389ecaaf72c2c28889ceaaf30cb419789ce992f0f941ee8c96aaef0fa4795557581e601f2ab9c497260d55c61e885ecaadf201439c8196aadb123408e84ae9a83041c6a0556ba4ba226a8d9c39d236646faab4c521074652a2ab3c39d2229559636695638f025142ab0c6cf25b1557e1868f8eaabb0a6c3ae555b8a261b42495c63324ba24aa8fcc63523f15566713815b1b6505b619b816c9e1f030405a808b011e0b441444cbd811602340d680bf016a082428f911e8e53030405f8728995332f465448c98a1e3c3a394d207069d05b619d88c8801f063c007411f823e1ca40b64503893e140a37ec52107461bf48c15557941a3c8c5054b9184fe0aa419181d701a127be5c8850b0a1227ba5c8c9f30a222e42988d3110a1e142c5df5555aa9e554e12d831caaa3) (ReplayFast.packedGroup 6 0x129c0d693e90afa041c654811f0286251c4cb865f1d95050e0ab8e46823f32ac69f8d6d000e35ca083c1c7023e0c44700826b020e32ac041826e820f041c0a18d1b0f1a349a0a1c6ff1bbe392c0038e52823f06b409a805d0286020c1378107023e197c4008a2d098e394a137c1c700ba3b1c3758d5a828732ac66987e30e4233e43b9914080770ff40fc800f07ea5a1421f9120801f53f40238f8b0176487c35283fd2466018cad481c701a601d47dd8f8d07ea1d042f0949d283204540fc828f0076110421f8e031a223b14751800f1c8500eea7e80471f1602ec90f86a507fa002c91980632b520fd47dd8075026a1d042f09419293a0454253828f147607e407f8dbb038e01742de80d305ca3e341ed803b04de050c14a905d20b235d4a828ea684df071c09a805d01a60a6c83180b30e5a09bc32f909c84df4fa46c28d4121f9050e70b81571aa900ee031804707fa0fd49198fbb29fa01d47c580bb243e0ccc3a082e5038e050c38d870101a609bc352949d2b52043c08a8a3b0eba0a546728de7007635523a0cccd051242d208fcdab1be63b24766811f1da51c7619d832f1f55179e2208445087e3ca20fcc5e707f6011c7c68fbb29fa3e2c03a82e501a633fc0c88dcd1b5206e472687e302ae330438e874103f23c441ab8ece9b771a942e18f3a9b530fec81f8ef499ff0fec6bb45e787f6179c6bb4291808e0a422f3c5e707f63e34726470995c2297415e8a988bcf179ca8c821300c648cc93b81150b5e011ca7e8f8b0176477490f45e78322002c91983fb008e018c13594fd1f761c247c580750176487c35282c70bc2179a163c2e504d60b1c32a8cff0dfe3742384c2e507f601d46d486ff19ed179e33f81152b510b1e172826b00ea0b7481f8dbb152d0646b4a82dc8017002ca3582dd2d2a375201dc03b0322025a147c04704260fd4a1685e707324a9414790b4852353ec124426f838e1c22005c00b1f1a3952005d46b07ea0f6cb4c826f05ca0b1c91582911afa1f8c39187911e6216f4312800a858f3eec14783992a31002e220800a851f01d4144426f81ca06ec02e8213055a408c12390251b3e0a3c15a85bd1daa3cc47568f151e7e110404383570cae566c163905904de002c2148d28ad330fec79b400b80163ccab4bc10b209a053a148c3f50d4a0a42b4ac2f729f959d688880cf2ce9400e30a9002ad27144c36f849f0d3e1504b48d65b09b55a3e2bf81d30aed5a362c58d91acb2582a6c3c4b71f2d3606614852f1829070e2cc825d0c5506e60dc81c10376071c6ec41b99b0206e40e18d909b03361c6c0568b84be0a22b44c61529d55a1e3088cccad0b0ab491586a525495a0e0bf9597894e045a2e0c3f92b2e177401785c1017609226f0c08f1bc1035606a8004acbb02e40668486a6cf3f249b391789eb73d447ad91d09f2759747c9553380c60114a995681893e136ab3fcbed0c2e3beab3cc41d2cf141062229040acfb3ce432a8eceacf746bc1a556798a26150c27f5677835a06d428c945caceb03ec243556f865e55ba7c2cf851e450ede21c83b7086959ce20c913eabef57dca93567184ba166410f566f8dc60e6430f566d8d0618cca6c4f6584a20c6218bc7690f5e0c5c33a8f64acd707640c24fdf9fbe3a2ab34c6332c291d9e19a8766a0070e6488248ffa00623fa9e9c33727a5599e01885992515599619b9294acc711ac4644285849248ac1538284acc3052408b565f93d6142c5c0565da8aa170ab2dc57b039e544ab2cc649227d4f4e0b3850b27a53fee19d8ffaa15742ac19b834113bd442e06a910aacaf125c8df5513aa2608042bd510f8b9e443a2a9c4970aa646fa9f9c1e327e54b9e28792e6acab0cd47d556538daa202ab28c1f125c9593e0fa9450ac9b07c4a28564b9a9e52fc6cd4e259c4a387432a8e509c4b197c3298e24ac933b7475786571dc536ee1ab8d0b0dfe36eab23c527026a3f6ab22c6270cfd26964d2898303e2251ab21c3370de945fe0b2917e8993124c29b84c8a0db0d04836564186823fdab1fc63526e1585e07c9616aadb1424ab655df83ea41ea615c6031855479614991e4a5e71a4c979516d8a1245b264bc3e3192d3f1e3198fc6a213074c8845049888a41226f8c4591be1499e33e926684ff09fc9a84f458d463d127fcc2811ff1546602390b4a7b314849ec42638b2a098a019c0332a313ede36f8fb6a2b714548ad551f833a577a51dc0831475513624b951e831307540c4520b8052482a33bc6850ced064e1ee8192a6d31a0436646658c6a1992400c0e31001499e25293689fa71a4c7e94557864e155a918c517289947a628e926697c314249184bdd97ba14bc5f04dc98c5218bc2308dc89fff01447ff44f383ae47a20d1c1d9021a068c27955938cf60c22795d5931e563c72b1ec51b0dbe15dab1dc12d024e221ab1cc51d08fe0e6421a4fc19f82404283dd45120f645a2b1bc56109d258d6232840d19e956160f89584ac670d2c77056318a5e52d2b17c3352c3958b629792b6ac57166c30c56298a5e0d0482a5077a0ee3d5ab03c63b2c0d589e34e912d2556171c15a8dc0ac4b0f2420156238816435c20450a18a1a4282b10c63910454ade0f892b69c0b381426e401183ea0042b0fc243043d587616a8fe2a2d71a148b553818a16059c9c051f7a3ee1ab2922c48d248a))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc48245c18b8223444678fe709161fbc3d084b106fe3b42435c06500c652b23f9c065067636ca3f1c0c5016e019403187e3040204bca5647e380ca018ca874005a06e0014a1742c18b2217da15dc69d0d7d001643588770fc6184c06380c506a2228c064864b016e0b441ed833b00d2019c0318eaf1dc63b6c6418e7b05760b0400247e390ee031c06280b700ce019403183511f6a53ac449871f2982530c10481f518e655641738d8e8f2307c4805478da0e64b1a3aec06900ce48123a7c51b0aed1d0628594d88e47242433e91788e43019c0329543061d17d603480670bea4a0c2fc96208e37160c2fd85a28dff05e48c046eb832217ae13383228bcf014c9bb45db89323d522e0c68d0d1e23422dfc74f192e326a2a8c3a30a421fca21fcf9d22f9108e1cc85b287ff18541ce86bb0d9e46d21ddc58f042616d21dcca310a6e28a21b1c6530cbe3b5a1abc08d1e3d0a6e7278d230dfe35e2148c29127f231c456c429195c2316c55441478b8e0eaa003c0072bad050e1ef957682033c9479883dd1e6d003e0418089197d002e51b8537145d001e00782d929fa011c7c580bb243e1a9405a800f0426001c2e8867f2a660de400540ffa7d215f2005c5d70ba218a2003c0471f1603d4003800b080101762e18192801f084c14882dd0426001c080805d08ca40fc0238063001e0c840a1831e81371a0c3428c02801f3eec080805d08ca011c1dd90b507fe051c003846704d603fc0078075086d003e109947500ba018c02382dd207e026c2f185eb07923e340078091037237c403a82ad05ca35041dc854f28960a6c1ab865706c50ffe0038fbb29fa01d414486a5254a10da04dc08d01350eee003926e858f0af44d841bb8c0e2a5a0a3c0070202017423284010bc6084ca3a804724de42d476882810c55041e28d84c281ff01d402380070202441485a80ff055a408c14440ff808e43d42c882131f1a018c35281b91f1602e408381ad1a8226da069cf4d098101761ff80471f1603d406980b529fa0b9403a8fbb05ba084c0038101207e3e342de800f07b6018c26283c9032616242f08887216a017407f81bb028e1c8c3c882c71ad20eec6b742c784d6011c7c580f529fa0b9403a8fbb026a1bfc69182c719ed0ffe0238f8b01ea02f405c80b50426001c08094fd0d4a01d47dd8f8d001e018c1ff405d80ba393c71d8cd11ca238c47228e1d01060a5c0e385be87ff1004a3a85e3013606e40d685590afa3cdc6bb8e4d2cfa055c4d2410185ba40fc7c6800f000e011c109806307fe17042ed86110ba2175c85a826b29fa0b947dd8f8b00ea02d405c80bd01a606e40c981011a3e35dc37f8e4c83274524a9241018ab20ee40808e571afe1bfc69541018afa111432b8297084604047298e471c7a334c0c989968847358c36a8d7a820306ec080815710961d721dcccf91c3e1bfc6ad43639cae055c6bf4357a74a28f214dc997289624e2083c10720350a3e6cd8dbf06ae36ba030c061089a416a137c4230da107e62498bb4837319fc0c8c4a7094a00c201dcefd0cae3ad2007c00f29fa5a540238f8b0176487c05a821300c60b740859697278600c2007c03b008e3e2c05d921f01ea02d4003821300c6003c0a1c09b0801047e1bc91de81370f0cad08030801f001c01d80471f1603d405d921f0136018c0238f8b016a02ec90f94fd001e0b647c6803b207e1a9407a80bd0172001c10984010bc60f0c1e480310cfe565c08f8c430af900eea7e800f207e011c7c580bb243e03d406980bd017202d403a800707b6084c03185c10c2217442eb90b505b209ac01d86a50cfe44fc1bc80312b2e50a47c3811f8aa2375c6e986d51b7900ee352803b020f045433f403b8b7a00c41b191df094a0de40c1818b007632ca007c0471f1602ec90f80f5000e003c2eb809b8bd21002007c00b29fa011c7c580bb243e16f407a80d300ea0f6c0319687216a09ac16e800f06c6477c9058379031632b401dc09b1b9a179c38190590772371a007d4fd008e3e2c05d921f0d4a02d410985912a65002ea7e80471f1602ec90f86a5016a084c2f183c32a660b72003c04700c648cca7e8f8b0176487c35295a9001e001c08582d91b6d001e16e83fd001648cc0238f8b0176487c0c881f9001e53f4352806307ea3eecad480bd017201d47c683fb0076001c6dd8f9511e6154201dc3fd008e3e2c05d921f29fa1a941fa8fbb00ea0a3c9528740800f40fc6de903f01fe00eca4e8115037235046c58cb31b96001c6e9403b8076367436a8d98807700ec6d886d51b5900ee32f8357152d003e0238f8b0176487c2c883fd008e3e2c05d921f07ea002c031923329fa3eec352803b03f2003cad480ff05ca3e342f6867f28520a3c08a84a7020e011c7c593e900ea16f47dd83f51a82047c7648ecd0f1a3b4a08fc3fd1f1e01d40d6863907f615f408f8f5d147d047e32f8075035a28b451a85291df1041ea7e80471f1602ec0319233243e1a94ad4800f007650a433f8115094e0fec0238f8b207e3e3403a8ca7035a4fa42be934b137d00eea7e80471f1602ec90f86a52466018cad485912831003e09a804729fa3e2c05d921f0d4a0ccc18382d900c6011c1fe83f5001648cc7c580bb243e53f4352800f254a56a407f81351b76071c2de82e500ea3eec7c683fb07b607e401d923b022a) (ReplayFast.packedGroup 6 0x348e00195f89a3f000cb1d4d118006585a279c00309e533fe00195b299ef000caed4ce58006578a668c0032b91330600191ea910f000c4434cbf80064f8a656c0032bd532a600191fc9937000c9f04c9780063a62639c0032b5931c600191e089cf000c273479580061e525c8c0031721318e001955498b7000caa74c5780064572621c0032135308600194e09807000ca464b63800650ea516c00326a928560018e969427000c9ca4947800651e2498c003284124be0019458925b000ca13492780064f9a48ec00323dd245e0019170921b000c93b490780064a123c5c0030f152416001920a91fb000c74748f380064512473c00322ad237e00190ac91b3000c7cc48d1800642ba467c0031ef1034600180d088fb000c23e4031800600c245cc0031e9922d60018f529153044418348a38bea454244ec52920ed225eabc89ff06622bfa449c6370c662c5a445cf9d0bed21fe193832b13fd21de288850d142921ae17994f090cb449c27f485f800602a48e9846727fe412c0d94851a34a19b4926484d81524ffc0d9840d266121262848a12908f0944315484181520a2a41fcb610c0e2d8a41bcbaf0c0e2ec2416c68f0d5d209e05481b2903707d47d547f383d655ba3f1c26706391f6e0258787809a0b823aed46f205d1d4e38f831b29ed1c8623190c48e3f1064909862d0b2243b2387d1791bca19f428b84192426542427f46f780060644a6e80308de3000ca7b817f26111a1e33f85f58006433a2e0caa70b0f0af4526434dab9a0d322c2c845272e58fa29ec2512b69112e8028568870f096c29280a9070e0dbc1bc843a870f000ca4680310636524a1a6c003233245dc12d819085df30840da42c1839a0674100420b87221d920c2c31b030907a63a991e4827b000c09594388273000cb45825f0c5a25b483440dd81ee3c2206bc24327ed0356085814e819350fc0a740c785420352062c365070d008e1b28022816f122c8b540998c6640aa034c69506824712033c32b2701019619992ce80c70b6462740598a2a465a010cfcb0cf63452001c021016e031444e806700ca03142fc8021016e228c44e8067000611940318059112e18cc7ab87f50dde031c33040679152018e309887e8007008405b80c500b217e4001806300cb222c034806505de170c29385f480c7019c032891705de149c970833311fa4a9c46c4059913a184443f4003804221fc06486ab018a17e4001806900c6100c1bf805928d21c8202cc0c50bf21a3435687f50dde1fbc3e480b7004201a4033806500c6211c44f8927013218cc6c991330cc2161c2c280e700b2326463a8c5d088204f4166405980d2019402c803700e6479c37b81390f0e1f6c6e340c98d56031e31c80c5000601a4033830f0c321a9416040c5818a000c95e80c700d2019c2f880c92a9a43a2062c89d016f037444b80b7018e16f4064864b0eba17ec45140b781ae22a4a17800310ee031405b86b9105a3ddc100885127d607ac38f852705de533c44540dd81ae008406e887f0c2a22a206ed42f00d2018c1cc840681af008443f882d256a1a2c45186010d5a1fe43c080dd01ae219411781c98732569206bc0d7112d037643b806500c60af4a86884481af228c010887f25ba1fbc3e485830bfa364c1bf859b0d5616f403480630c32101a04cc92d2402249a00fc0a90519005619d900a801b0d341af40058de214447de4003a85e01a40318005000611fc2014003813250bc0018397107d001604c8003107e21dc03480651126001424b80d705de170c944812f0a4e20dc95b8826800b0264001883f2756001404c884d112621047ab87f70f821a3443b882703e200342b1400381320014426809910ee019c0328003002a0ccc181833b106d0056255801f002a037409982dc81bb07a44208f570ff21e043f68f590392206c033806500b2062c10590091eba1a1c29e853b01ba436c15087e28417149c37a41f78a1249120f4c06900ca0bbc2e185270bea4b842e08846839341cc7ab87ef0ff21e843c090012391000e04c800300ca019c1818333297a564c944924710810036034820b1c5201946c784c7013221dc034806700ca018c105885f1b1e38a47098c63065e1c3c8454003801a1fcc2ad88770132031405b806900ce0194031881b041220dc6c78e291c26318c3478f5105ce47d43fc844b03921e04001835e801b1fcc43b809903ee07a441b8f510fde1fb43d08f590ebe41cc04c88370a1a50bc1ed8877018e03140348063095e19d41a88e7723a214cc19d8fbf19060a840068eda8fe714347ab848b0fde1e84afa47e39cfa368a343c06900ca018c62b84c7190d1706300884881330194031950f000a031405b82090402147c2e080990d0e247204cc0050fc61704486886b0232078c43b806700ca026409f88df060652dc199892f0fe61e948e486cb1f0a24c23f9c8171e4624c22e0c8b50b820b9406280b7040221ac0ce81e310ee031c1a8831f0fe604fc83d88e6916b17043478877016e50bc034806305de149c88484090bf21ab43f68f591ced170606280b70402082428f85c10d0f0bbc2b886d08b83031405b820110d606740d381190412078c3f1942f10ee019c03285c106064ab4a5b82db06661a1ca058fe70fde1fe43d0878106b647fc36486cb116a47248c088b8916b088448388b520d6)) (q (ReplayFast.packedGroup 6 0xa440328a430d4e48cc2fc83c90d122c3c5d6c51b222a5134964838d029200c44438b44961f01945218b5d158e2574587903515612c3e35595110d562c3c1484baba466125c9298d1f23b92c3e52183c900ca48cc2fc89c11526147c5878ab1222a4614a26838d1a3e2d144964b0f8d12019452183c916ba2b1c2fc848d0a121ac4587916902322a0416e93010a4e473c26c82f729312d762a092ee94871aac521951096230e2c21a4a4396ba2c4460a923314862f3c4d495bb174258446008f571752309428593da975312645d3d19d23be4c6c9818b61825200c25afc48b19bd2d7655e86ab05221a3458889c115260cbc4ae81eb2c22422c558865b2492142c8d88ac696b70cbc9e94b598cfa17ba0afc13502bd2c46355951115b22af4352806524662a4c7ab8b0f0fda2a045888ab116ae454c0978ac7020e3454966849d08d12c465878a8116222d5e96783330dea2c5e2938de496234f7456346598cb20c7a587c327066e2c3a032c065159d1966088830a80cb1aaca8880650cb21aac1488b11162a30045e78b1713512d161219498962f07d434495df23ea2e84293852b1ce63092588c0650cb230545888f5717421fb47ac95f1179d2c561e486a5246617e42918497230a583c9768d1f029651c49ef4b13893248ea588cb11063e0ccc9234b1182ca05e48a58c2480cb19640328a929437143429791c90daf1e8436b406592ba07d4aef8b1114362a040328ac695cf14bc3408ae69623141c344852b0762194c7e14b0fa2d21fe43c08f5d0caa0d6250dcf5d22d21954a454659959e2b6450d89c0877b196432d83bc94372a4c6d88a1a961b064464d4ae78dae2b9c3e14b0b82160c2257fd44128b52b9e32c864d268522760f8889c943736b45494a19865e40aa50bc4a1197d2846086813293ff148c6cd49e19172082a4e7c4170e612336199926090ef21dc5ea8a10807700ec77a485f883e523a41bc52510bd0bae4668de705d62eac41b8baf0c6627fc903868120ea1fbc4e7889715fe497c81595490a162e945d48ba726062784199831d04ce554462d49e1a0ea1fb47ac901f1e4637c24e7c9e10666453a175c2911bce0bac4668a1720ea1fe43c089cf14364b940f58990939f41d43fc878106764b84293901f0c721fc43f786810c6618ec57386cb0f6e0af458589cf0832456a4e7ca19139e142c5874a199432142ca668be296171b2cabd8a1920562a6a573d1f92c2a273c50cd4cd1431285e5f58a17065e0a4419d9075203e1fe431c863b0f022fa43db94cd057a2c4a4f0d0750fda3d6480f8f230c7253345d6412182ae0482466cde7119a20fe0bc883e919b35e41488de715460bac34788cd174e2e949dd81190d61233683a87ed1eb2481c8e88639119a2f945ec85091146224c58b832d24bd23363f68f5923a218e43fc8781026e23345f194cd161e0cb46ef48cd86761fb47ac81370c66474431c8e770fde1ebc90394ab0a6e233441685091535233619688a316162c4458a8b0d0a3e1644351867f094244fc315840d08260994133914711ce04f49d748a3ab9a46040ba88a2907f4b3c8d781df1bc90bae6f38b6116ba20fc5a2863316b20bac5a289e1065e41d492f87f516b636a43779303119a2b9cb1f86390c7637ca466c8cd16be407caa8833318c50bae4f0832f16c218cc1758b5696b335e45ae883f16c2379c5ac92cf0666384a747c179259e0d340ef91ae96b3379c5b08b5d107e18cc5ac8689168a0cb45738b5f280e47da5afc6390c7653345af431786560d04a55852b02ce0c5c4084e7d9f564fcc82a4e7b892e146c9ac925297ab21dc2878bd49ca30cc497d4e4b86524bea5efc41f0c512f765ee852b0a6e2f7a721c0a90a4a06c2699c13f05aa0d046998fe29c5304fca654d338ec23f6c3b485271c5234ca09dc52b027538ee09f85371fb538c67fd87670a4e38a60b289189c3b059c28592589c2f1b847bb4e13a2ea407c31c8df296b32d6492f42eb8a22497a14cc34105aa1a247ad8f511e5a1fbc3f687f91d8206fc3b4875f0f02113c18a82eb20fe038c14c4df18c7237c2701c769208a0c540b0c16504a205826f9d67316bd37c6b398bac97a70334ad1484d8a4a2132424c84917a628426f3cb3306960a443108de1861e3b826efc2bd0f6d2d665ab850916b1224e449950317d52f4e288850b17a52dee323864901a12cce5998b4516660d045bd40239e2e3c147428e6d00463c32189c6470626116489f4dd19b7a323c0ad8e329117222c89f4dcb8d0648da6e4c50f0d5d1eb63d684ee9b8f125c65f4dbb917212f26d8c65b0cb256126d7c1eb108936b628781f10d020cbc9b488c90f02197c1b04b5b93c2143c5ad4da993c2142c5ac49ed89820b8424e849b045a089c018487f93da21fc5bd45cd8bae1734a9841cf839e054a6d1c0bd019a0802177c523233a12f424e82ef0365367629180a9036605d488f95cd05c2089c3ca4d9b825e454c11085a906fe130a6ccd50d1c3d0cd619a81f5254258726c5c5071f893616143910d051535fe73894669af304bc9dd4d7585963ada6b9c0c9061535be0eb93529adb57b417046eb83065784aec82e08007000c37540d38006034a6b4c0031bc10d5e001835680bb000c02e41b9800606e20c8c0030321064e00181929aab000cb334d4180063ffa69fc0031b91) (ReplayFast.packedGroup 6 0x34e45bf515d87163b428adc8e7035d455e24b9400a2a30cec7704d159a2a46fa8a5c49724a651340948cbea28b0b64069514182b23752861d0c3093e32fa893c22105b24c2c2d44bf59eaa46ba50fca1f0a162fd2890c09f0df143f628586ae9f8b141c2878a329397272c2858af4879b00b41e68fc4a1db0af483f4bb3868258720fcc1f9176534561cf838d16c222e468a50af93760cc4527436386c659f25c2c78b063921361bf884c93ef42bc4fb832f1709433e974867ea15f0c9c1958a0882bf1a040af94eea15b0e5c4f6509b825e454ca8e8f3b84663cea847c179235d14fe227853e916b00bc1ba88b4a0ef142c5b65069892614dc9c05063a722293a82ec25b043d38761958e1ca0b70194538504b96c20b827a0c1d71e8140f61cf8051098540de18e896d06a1408e90c8c0ca00b1aac187433d863e0c740b8826501a10b1619e82c4a00305f473384fe960b0c3c9574af9960a0cb41938af8981f0d0453e4c07980e14ac6074fff9d9226dc19689b09fb326cc1988a469f8b1284a004fc3827a0b827dec13d05b93e6608693ba9ef30b6c16e95d92b1d3d4e9b588b49ea31a8c1e485c30be53b2e7659583155d3d362a08e7a824f0e8c0934f3b845622e2796cd1f23393ca6a1e8c8907ce3baa78fceed07ce322a784c10d235d3b8e627899729453b5e98688109d9b1a2436c4b8997120c9c1968afa97132c1c1948b889d97144428689be9d930cc41978a4a9d8b221c2f74299864e0a620eec10b03b93ab61c985b29af748ac6bd4e0ba83204ca6f9c04d00a206d258ac03118ae4522573c32d064e29222ddc4a31be515461d185b2875b143c57343a9917212ea093c5230bf215442dd81270759019603285f90752382c58a91b30c092c561d48e0b1d5a01942c492330bf24414a408b1504863a9a756c51b00ca559c24b935b0c09382e75686051c160192756c065239a1a9403285f90b8e08ac9198589046606e42d9837f125e3b143068a9b153e3ab454e4ec595962ad45608ead8a1252e2751c39d1d810ea603283a90c0a382e1cc8ec09af70924153828697b317e437146058c0a1aac64e46058c1a181456e43a980ca473403292331d5a2f641d4822b046622e49ad4bd99d5a1aac75180650b121a9491985f90b8e575c115823303724d6c2a78ec506e231c46c38113022a1b847bb820517b2382c7298d7b19423cd41f781029d8b0194760c5f922090ea62c486a5246617e49b283a9072a4cec5f24ead80ca162491985f9125e171a753c58907522f92751c0650d563a8a666c45308ae3332751c5890bf216cc21690cc9d332d8426043ad8bf2528491985b30cfa19e41d64d279a4e382c0c78e529d2f48acadf4e4b98ae16ca709cf1b201a3e2a6f9c6a7294d268e4a281eb03e2268a6f8c1d72079377e467858d125d36c6153950a9b5b053c18349d7865a0cbc4eb4b05960a0ca45c34b0f9fce1fe43c087f70f8207d4287832f202215a4845835b0886039c0e58b0e96270e3449649cd939a2c4c195833115e136a6017801d0469366e2978fc2981b303460d454d893e153268fc4990a2a244260ac0b9273130067fc82e093e30cbc4f84beb893219fa5f4c4b100612f9645c91dc97c70a8c14b8ebc97b33e5ca2f4bd5868e0d240684baf8a4e5312482c01d12092eb6088831e97570bcc847814e975319f42c984bd16c304c45b04b5993e214dc4f94b158d4a4ce4a4c849b06d646fa454c8a9063d013e21a804f08712c4e19789cc89c319f426785ec899304f40da415f865e057a258cfd90979101e34485070a563f0a1d6cd41098106ee22995ee80cb1aac032951082bf0474ae2406583761a9c03286070d5648cc2fc815f05220f241d68bad15690eb603286070bf2057c0dd86ab05220f245ae84071595057e0dd86a700ca181c35583ad05222b4c54b89c5079225840af90f31569057e0f8850f023a45942b185270d12047481a8fe715961fdc24f872702be13821d6c6ab03760194303829115a62a5c58a8ab50d12019430381bb12c207d48fa85272bbe14ac5428e73159506ee355951100ca181c56086ab05221a9434492330bf23d5c0dd8ab517520eb456541bb8d5601940dd82910c0e2a5c56089611eae1fbc3d087ed0d1248cc2fc9611138a147c23f84b109922a1458982f1259e4f745654b1395821a9432c92cd06662b2c37a8f5d02f2149c31c8b5909f9132630388a511423d5c3fc87810fda3d6430385fd066e41ec83f86d92c8607cc0f382970a764942258cac109161a9416d82dd023204ac65684b106fe119c85a8afe875b1fb43d38f592682132431c83ad258217b2521c47d081514c608681868a5b14dc96b41bb8d56544403286070c16290c5698ac112c206ec0f6868d0a1e2294450832f1eae1fdc3fc907721161f043c085310a5a15a41ad80e7161f0a5484e4a4380ca181c4e28ac100ca181c5698961152e3d5c0fa87f70f82467c5658a4316262ad2521c0650c0e2b4c4b08a9703ea3d5c3fb87c1233e2b2c3f787a10a1a39d42b48fbd023211941bf93a108ce2a147258a5a80cb1aaca8886ab05222c3c52186a700ca48cc2fc83c916ba26a461286891756270481a8bad18012eae587806514860f245ae8c250bf2101c5d58c00880f46f48b481190fde1e84170844906fe1004203848521452c3e35595110d56))) (q (q (ReplayFast.packedGroup 6 0x28c14654278b2218ac70085eea8430dfc00242cf81f60b3aa05c5250172027c7eb843908323a6a002d0ab135e050c0028b549b7f056c6df5407a35642e431453e5885e3df489d50c1a1c6071269dd0ab0a16430419d83412cbd311e0538030934f311c96582751b3125264d3894898bf12f48c2867b27c9314669d8c5f18a1359e6498e3702ba359a758c15d1ac50fae71e8e4d07d631aa5a3ceb1168d35965ee8d64a80349b494253f78c6e18cc5974485890a15fa9e9d68f040215fa6ffc1311a2935966b28e351bfe040c6484a378b3228da167d46f059d4ef61bd8030a7434f4c78249a98a1214445134967935218cc4b352df8b225964906862ea51f3ec489c49d98c6618dc4ec521ba51e10ea790c34b277928de2fa8a37011e4ad21e5c3cb2c153c761c5841708fe33d2758c329065a2e2a5ffc1790a32129420f850096ff033c90d4b49865a4bd25a3cafd064e2c2259bc597166b3ac49cc4a378bea188c06093a082872d241a08b3716fd040608081431e420f8c78e43bf86e60efcb054a25946e2ffc2858a24940345fc50049af968e0cdc19d8b34935b144c96f49ab935e26b482389aa88eb3c5475e8e851e2211d478649938d061a144c953f383da07ac5e653e78c6620329f1c59f1285345645c8d14a7c315642be49a7934e07c44c253df942246ba9eec6df0d7d34967828c8f07da3c524b2c6831a4924d649a8964a7b30e444e7c9cf21fd4f5e295897ca77b05ac9de4981934626029e9cc8f07c23c329dec54f132e3c4a68fc41f1a3d301e6038c10a75f09a496d463188c218c21e3c0d108fa0f1c20453a58d22581a9d0c597256a3e9c3255399882e18ba90cc45b0c5930366468e2d02b636e2603cc0d180e17ec90c4c0d980e17ec606496992d226a631a863713514e5e88d84dca72b165c0c9538185b6089c7de516d8a5645b29bbd0f526754dae2d8861ca34b382c7c491a4a2af04a48ab48878d46221c2fb4ec39d8631fa9b4cd7d2283450465153658c3e1b8a9acc2d92b493ee63518fb92c09371e0988dc6a6ab0154941535386d63eba69dd64b02ba056c69d53438b1634fa926d24d15c14cee2c88a17a8f6285c0185331a3561cbc8be50818b2255ca659c02d075531766e6908118b9311e6598c4719a516de2db8f3785c2163c2c6813c9e4b14bc55043e99e4a3cdc1f483eb19453cde64f83ed1e6d317ea5f8c5ea61b02f41db530bab3a17da984cf152b62514a980c49b209538ee1a082d51c750ea609883a8a5df22e425f52e982220c0a940c2ad25025342631cc6326b50bae1758aa8a57b153c95e4a15ab4a285487552dd98664ad296dc45d0c554b367ce85d522f92eb64358baca583255c4aa91c112b54af65ee8ef8a56b18ac31680910be94ab631a95d485770aec30d52a7989e254a952ce551946056c6ea4f259e4a3c841f78c94a543014c705528580a60eaa761cec31d9d3a1e14083229a4f349c49d4c7598ea3a1c1f58e8ca5074f5c1d55069865641a293bcf25194607141f595171e6d49b6016801d0265433e08c90cea4d749ac48b5145a40e06e27a9d11b1f4e57ba79fc67d0cf63d4a642c22b046645123f4c7e91e7e0fbc1f48c849e7f32341f58ee89e533ca493642e3a50e575c171436386c63cfc76a86571e6d49b66468ef707ca3bc2608d3a51821164e2c9859524b32d8416e524d8c062b7a772cee51dcd28de2888509146d304660885372b850d4e06783529f130b6c16e80511f1146962f183089dcb322c1f08eec8fd33bdc64483ed1dc91f3634287e90f9a0e0c2d1867123492ff65fe850b14451f463e886ac976b26f428489ba940328042858bb4a48f26fc2858ac4a2e31a3435749dd93ba45c2922c3411e4521369638449023221328dac08f01160a2a8bfc51124893c0e60191b50061158e60d850b14710ce62b1917f1e05050619c814105d949162848a04a46f142c5e14bb792f2100a0fccbb703f148c612d920b864625b4af049179d5a233c48b5205844e0b8279dd5692bee3ceca934935865e0cb449a51ff8d5635e28fec22f073a26828f7c6ab27710e4e1c99230a3d70b6c18e82212779479e0f58a3ca3cb079c1af51e1abae477e94382e0a3bb007c06e8840a39f186477d51b582ea35bcb3d51b3865e571a812d025055a0c728cbc467142a508a6f3c50f24bd2f1ea5883e119192d8e92b8b6296fb440c4794b63a6fe2d8a4eec32f064e277251eca0d03ea28f24d0d27d17e62df24bfc3b51de1250e4a189a112fe2f1a175c6ab05d5228e90388a29b3b04bc6ce44e18d46138219ac32706690d363558de6816349b41a640098162002248bcead122d426e92a909aa2e7184496d40d78b2a035a0c2c1d703091c6e319871aa2cb18548b94d8786de361a884c0f922113ab62c68eac801f0214007409b8d02026a820c49b27b134e628396369a47145cb064c978a2e325a67fc29720812e460458b90942719f45094c5b8c1e589a057c08f19fd0026057800886430c8462d49118a2e2442672c32129ad318e92e8d2296fb495c6724b018642318a498c93105b52826a7a8d7e928728244a181f514712bce7748ef107ba3bda4f8cd3913e245924b9c97316020ca45be4973865a0c9c579493792e60cbc193893692cb24e41988964a2e32cc419589de92e724e419589729707281c1958b82a2cb) (ReplayFast.packedGroup 6 0x92e355851d1a5219f48bc852725c2466ca7b91d90d52092c2c082cb0d121ab43f68f590fde1f242cd861919fa39dc7ec95510d8e168c1bf8fc91d4a39ac021945299fb0ccc8cd86ab0a3a34a433e94f723b21aa4125859b0c322984187953a93eb2774197832719fa0ceca5589f4a5170c3c5b35247978e4eea87ec6eb17230c3caa5416182c224243b8863925151bc682084992ba21bc25a0c25f0e9a574c18e8b7f172127ae34786ad0fda3d644f58c532aad2ce65a08b390c661a2487e51f595e2548c629c591249d2e568558a052956277a591d1d1287a39da411d3410286407a38bc25f206d14e6133920a868741d43fa86ef203e208c330933f0686072c29c80e70e2d27ee053839b1d49279e62994e124f525c683a87ed1eb20d04a558aca831b1a245cf89fb172a14ac9638be1031a47d238fd25f0c6625c2387c25f229e1c7c38749d5a48e143c98949d393a6141c28589d493a72c8c28789d292e32db44f38b710a563f044b85551a0ea1fbc97d925f0c662bbaaa7c499284b24248bc86392849493e83a87ef0ed2493c18a8639108d553612f94cd0c9240da513c52f144d23368a7825f119954ce1c18448aa630b74aa5920a82430484176528b903247428b0d65722c24a2aa5fd4bf24a5549e032925e9e8f09447a35525855a54fa7b9c6810e3a0cec7bd81e503de34f47b98297089e4942a8ed33d07ba0eba994c583265154662cc9602a68749749a145bb805a16ea5d5c1db17554e662ca961e96c708bc5b149a1845e26828b2c5972731082e24d820a87ff45941ff43ad8d260eb29e8c50927a1173635285cc91ff0cac47f550d8d2658a28adc51f22b53a3e9038e8e8f5b142c3d654fb864e558a5d5cbab29e12ea62ca8ba88def53ec37b47538ea61c3aa85c0cf2d1954263499630972303b45c84db19b620c2aa82c12505c1540e52b860714b553f6ae5817900061a1aa7dc08d012213fa9cec6a70292128c9ce54ef82924052a71d0631569538631c94c8a033033c80c54dd84860c2a69ec6810d1234f2a5ec24125b5495e1d0838f180528b61338a2ca3df11ac203510b973e11245ca48658832242428b948f2c16118c0668864a0bb097c61847d98fb2442a79bc6a3188534a620c89092c16565422b83b6870f1aac1128c6323de34a49bf82db24ae3cdcadb8b6320ba326c1c38840a0bb16e430f937320ba2432694c22523de318c3558d28a8fb0ccc1788f609a534dfc92b8f372b6e1494054801f1a5221048ee81b1054a44441688c9b284602e44034225ab4a1aac631822528fa481c79b82e127721a941b8813d0486580aa3ecc63044a0b8409282db240e3cdc35591ef26e61b8cb01947c844b56941bf8c6323de0b84a6e86a526fe49740928687091204648a98bd9040625cc1018a8b149e563455a93910449318e8f794dd0d4a318ca5e82e0a6e748ac9b954dd8d56522aa6cd02b136d318e63195a4a9af55fc1f54c63a3de318c355839d26c92da6187834b209e3b7a517ca2f17360c5c5b454d3873a5692a67c125044e04f4638811f27fd532e52a850d149d530604594c0a987173c2e154c199ba534aa5fd28b0b322d82204c91d081152f62c592a12b4952b692e88cf2b4934a6a5685b480e334a472a8d7d19460574038549d80ea3eec144542da93a50b2a5cd1ab0e5e18b2a5bcf5522de136aa58c32f25cd222e2c8888aa95b3dfc30f49ed92f208fc31646eb864625b4375439fa4aa04bc4f6839f071a046e90280308027046c0094767864e1d9aa53c327065e26d2225c46b089509a6134920d1ad9528631a863314ad524e33e8cf70b714b3630892cca91b26c42878a54a91759bcad2547d921a187a5b3c2db044e496244ec1f10ecd158e2b18b4f16de27945b5889d16cd51e64bc8400a8eb146ca3e545f8dc656941ce861e976b2ed428585111559121683784851f154b7658193110d5d3f16aec92dc8ac73f142b147cd8c121f329fbd45f141e0cac5c54b2da7ee2cb2a35c0bb090d1f8631a87e0a77b249c7ca4bc784be482a21dc37b08751f9e39894a927791f2e3e587e695e73bc47748bc715e551a605a8078a8cf11f4201544f8a36513c3a74d37aa2e0712626cd371899517e197832713f933060188cc10216136a6c6c627086d318617091810342574a624cc491a8631840ac8d8ca8b30e545b0412386e2048a974c04b0265278609889e116c145862c091609a3f4ba418f4b358bea2cd40184bdfa56a023c2fa8bdf00610ea6094813100620dc41d44719a482467468f8b60846f411c11b8718a89f4fa49e953d98196202283bd24128b130a62c185ca93df273450089d113de2ff65fe85110a1228d24e8c9d10a22142c58d4bb7976e10d25d0d07713cd2bde57b86330c6e2bea0b0d44f02c23d2257bcaf70c6a2e82596cc290c6a2cb24e8c9d10a12274a5a6d20702624f645b0496993b207c49fb496792ce25a2581cb030c6a18dc5e74b03960e18cc5814b3b96762d329f9c1f5089526169f9898503ea28faa2cc5f517d526164c293f3141d28561cb94e2843f162c10f8a14903b51449f687790c721da440e94d0a8970cb415e963f20fe1edc31d8b3e93df18d415e87c320fe27ba971c3270f861b343bc877125c550f629386390e4550ee73891af03b60c7a3f0c32d0fc1068e73381a3235d50e6054915ca85f)) (q (ReplayFast.packedGroup 6 0x165c42f4dc78252371a42fc85f178d2e463528b909d674a2426984029cd30a443108e689b5b12347594b398d424f7492080c3017e1a8459c90d3092e155436086cf0cfe4c9c887911496731a8459c4aff84862bfa67fcdad05ba33fc11382da9ceb39d45578509158939d628393cc9083210400f837f054a44442334e6b8d420b6c11682dd0b22533c7054de19cea3fac99540fd814203f26d6cd551a760b7caec8d69a8b6408490f83070196053a6aac2db05ba04ac09290b528b534eeaf68cff99fe515c585cb0b28b533fe18383052b7a035260bc6330c6e296a36dd0471565106e60b86da871b104c67a437d88360e341be43b7817a104c23d83b699fb0e6c0528ea495ff1a8433e8afe99a710649de4c219312262c4c886978d0618cc34b492d82923552096c20b125a0e9409684c297c34994b1f47cd8c661f3219cc51706711a5e34b863b17c12f8e2cb8f9297c314bc85440c798d6395c70a8cd3018e391a5d0c9330a1625625caca8b258e2a3a5c8d2f10216516a5c3ca8b1ffe53625c1cea51ff2484a5c0c4191f9211e4b05867d29ee45e40ec845496f7097437b4b5b894659825acc4a100612d4ea3c84349673009405f87291b592cc635295911f12043c9788b138ba219fa08fc11f227d2bde053839b1da12bb635382db044e0b749368f8919a240841844a2d8e5217443824a058486516a4fccb13184127be98a89ef064127d620b838b19e927be1c8841719e927ae9038a2d206d277e1d59285276125c629280a51ee11e6e29280a51ebd07fe4b880050d5607fc787830f13d63c749c041ff800a1aac6bc86ab061e0b2c4b880050b36496c4f583db08fe277c0fe81ff0f3654448e7479b9dea3ad42de859116f644fc3158efd0076104c4838be3088a1e6c82449df92e21aac18789eb08fe00142cd857d13be4ee24f5c6ab0b3618849fc8efa93bf149c2928df3298a3f124e5c25d1081027e7ca86290c5e027c6b44971800a25a63558e1691fb105c01848e1815214948ee8841003e474c0d8825904ba444408682d124c64a6c21e48db84be5a2c47e831c86870d3433e8342905b1494a5493ff082e4e0237bc51925aa1bda031c0632a1d208e20b838b0b2e4e2a3a0c52524aa04bc8564721893e4d9a38fc48120191c66209845719e917f673884da877f0f0c1df442b8ffa18ac1338030869b10642b343438a4a10644848de502f24004390400382f214648bb95e700050c863f18c02862f3b4c32b8f3484973db4946418d88323cb20b0c16717c104de80f943d25c10016355859b000a181c2fe93f920b6544454b88a1114a271419781371596142c7b986372a060584aa68a8482c32d6c18b81670a4e2b4c3b3847f25ed04de19786ab0b3654442c8860720b64fe48d88b2302c22ad44088a850a221c3c97d9502800b1aac2cd8137000a553487e86ab0b222e449094005826e164435590750fde1fb43d78f59000a092c37086d121fe141438c818d13ea354c5c18b9506562e0424689e6831b41d43f787af0f42497c9278633031a2b4a125c00520ea1fb47ac81370b221aac2cd832113ba092c197832723a239dc5ac86392a4a5502125c32113ba3d3c36586c90496001409b85910d56166c1a1901f25c218e4a9f82ad2a8250744f8832b0a6e28121a1c55b20ea1fb47ac90f50d56166c1a08b8111c2238c1a189af069a18e48a58822869b164487a913f2a7e070c1568bf31a2a51ca1a1d0750fde1ebc3d09533091a0d0c31c86d5279244fa190d0750fda3d6409b85910d56166c190924f14ea474419d8e772a8a18e429381e3227e54fc156947308fe15f2190c00520ea1fe43c087ef0d560d2c09b85910b361d044b4929506b2407c97081bf057218e489f953f055a51cc1ed847f061e592476e88db11ba33fa125c00520ea1fe43c087ef0d1204dc2c890f50d06166c4e6824b249e2bdc92f89ef1a76272c970914b16b2507428586ed173d092e4e6800520ea1fbc34483210e8225a45d086ed148d001683a87ed1eb204dc2c886ab0b362424a1286390932127c80f89af000a050c1c1837f25e60d347e4847f167504de355824b026e1b84368871f229e097c38b8b7f21b218b4154842b2d151c7e35581370dc21b4428290ff1fca1a2435687ed1eb21fbc3d787a10e321c7c4fa882d0c662b4c4b8818c8e3f04dc35586e11fca1b4428287190d121ab43f68f5915da27aa38cc9dd0e3d04de12586ab026e1c3c92341378d121ab43f68f5913be1c647a78aed065e0c9c09b89f895db3d3c82795571e460cac5c3471993be092c38c86ab0696166c30c8cfd13d71a2482789eb203e2a5c319863b246e1aba4efc24b0e321aac1a586890d5a1fbc2cd86190e8237844b4c9dd21560cdc59c47418d062d2c5a98b3113be18cc3a047198d56466c432867d0b3245e4293856b25c23f2438c942084973ffc355824b0dc21b4428283211fca1a242cd92dd24be0cec4b4954486433f64aa8424b8d56166c12590fd06421aac2cd8619069633f44e6832104961a2435687f90f021fb47ac87f50dde55445d08d3b28963c8c5764cfd861e4542190c24b0d561a242cd86191606298487e82cb0d5a1fb47ac89cd06961abc69d91f513d63afc28593871789092e28e86ab233634a433e85970b3245e429392e10666092c23f91b11f920dfc1cd83210009) (q (ReplayFast.packedGroup 6 0xc3c35c80210c1e24ecaeb81a302060cd4627815102a64e4c25c965d1f523caa19ac60f2bae1a7419a95d91b524be41028897037659740da889d235e3f940c143359fca55347904103840a040c19a8bad189d2f765288a8d057a2b025d4d57f1c6524ee0d182e0916b19fc45a93388347068c097928705b20c3c010869d12761aec36786df0b8e4b64af48cad0cfe22d499c960117ba324249dc1a316a20c3a0d1c2d90346030405a808f05a25302435ce3907ce31920d1d28705b20c3c010869d03461aec36786df0b8e24ec5d483a90cfe2fac01784b726720ab49058bdd10d524ee16c8021061e1a7435d85c70dbe4a1c93695e912762f7686083e89277081494394f5066a4a94551957f1c1d068e18786b921fe0c3c35c80210c1e4a1c34e926d2bd224ec61082050346225c871957f0369068e102830f0d724a1ca7a83350da23f940d18bdd1ca632840ad8dd298430c3c35c8f6897a7144c0d1857d2a3e521249dc60f0d3a57a493692871ed20814610889721c606d444ec34b274205ac85581ed1675225e10294d690ff033c85247918c662d7a010d23300410cd64c5893b130e25bc4bb898906761e420dace3d1c8e0f846354103840a2ccc43f834b1c66323c6b1815d0205055652a8a51148e292c19a8a4882272e8473e410382062272010c155061e186c010811328da4fec44b805505b2349c9418bd30a4a06d433d90e49a4f01541138525025a3ddc35a90f0912f00840aa8897022506d637386bb085e1b7c91b81b4912f0b84292830f025e57a435a86d0822700840aa861b061e044caeb8897004205540898bd384422f4a659d47701963e025e9caa3154e298c5448aa50676411a089c61b23be044c43b92768227477c089861b061e3184693411385c2254c16594f5149a186c5538a6315122a7461782bd26f504065538a891f0a2a92010c1550c360c3c089946d27f634dc0808055004243c435a86d1085a1b9a010c101022601540aa82d927f6186c010822711724392010c30f05b20084aec815128da46742a78bd28203055469b811302020b8225cc019196504069fd946d0c360c3ca7a940109721b9c21791191aca468c0809111051935969fd861b28da1b9ca0084b910ee0b2c8d181012cba09341a893089a6f26e4553895314c62a24552832f03d60cec7c24c6d863a0aa481b4c2b926614444aa498f8d061a145584877985630bc56e486b8696153c1028bdd166631b47378f0727c63c623b2ca6b027e2aea089c1550c360c3c3b282e12bae12fc44b8d370dbe081443b898f189e2eb47388c5502a221ac0898b3322f235924c7c98f12760cbc4bb4d37861e186c17095d7112e3da41028fe50a9e2f74abf8e52897f12fc261867b0d9e1aea693cc91112f34dc8fa476582aa0b643b28897250e186c93683d5038a2d04648c34b16663c547828e6d2452323a44bc1550eca4a1c16c861b061e46b487f86cf0dbe1ad41d4854f2bba48c40e2834b16662f747838e6f1e3248a46484765a50e0b6430d830f112e46b43b2867b2bba3f2c0e2820517ba153cabf8c6c912f4a1c30d926d07aa07145eb8897112626e45538a9b14c62a245528511101931b671f8e1118da48a472c4bd3840a3b8c10292a682ab2f4c0aa873f845e23820aacbd3061e506c2c58d2702aa15e4371823304563ddc36786b518e20dc433f8f03022a4ebc065873ea46f13d489c4d2797a60c3c16c8b510dc52f4e0aa830f0b162f4c11785b50d6e1ae4368919309724a825e9c58b02aa4fec1878bd3045616c416c8bf51a4e4ebc0808c209a4f0814a36943b189e245cb41854f132e528c4a94bf58dbe3da25e9c155061e1b8c1d182e100a61adc2d58e0a82ab0554187910516a31ae47bb4155a6b25694119822b25de575c187815523ea545c0e286b70d7216b433f81b90da22d445fa80b917a52d461a58b5082ab4d64ad282330456575c8c9830f0b16441435b86b90cfe06e43688d2706962ccc9d780bb0196440c05581551eaa313c653893a9a4f50ec5fa80cb01720334733864b01561474215820517ba04546278d26a3eb0fa479586b72bb92d469d090ab02d62d444d78143076a04746b84c219842254a8ecc94b12a216144b051d7954e2a242c28a4c9b2b298409f8a8c9a97352c63481591b2930865508a63151229dc19a8a9c913b25bc4c5897712ea227449d498f931a30844c751cf8d9e2fc40d981cd29f1470e22b864aa2ef361c201517180ca407a2c6c2dd00a208ac2c6892ea2a3459c8418288a29701943844e5b8c1e1af2712ca57057a2b62711ce251c9e396c32b8e22a21f46a455b50fd92c2252c15e8950a1eb1a8467f82dd025235a416d50ad8c2225e41df823f22f9116e22d855481bb0a2c06e828c820302ec0678487020201fc373505ba456515c18e458d8cfa16346e74a278a56289a6e7c6a729de00c214dc29b1b9d163e2c782290b713fb62958fed258d41268b893330c9e4bf27f5d1a11fd64b1a3a7c6a729490ede23f851d0e9e5a3c1db85589fb31a8436f86bc9f8b475c4bc83d506ea13ea7b9c6a127b93b5e2c58d2890173b5c36c45298a52202a7b8cae10c6a29727b6c58b25b53d7e1bf91049017123497a880b1eea0dfcb1a4d3986fe34e27a7c34312d53cb62c589089dfb14bc76ec561238644a2769d37522091c4631d871090bf) (ReplayFast.packedGroup 6 0x228a3c2c497125a56223adc1650ecd1d1e5aa81ff16791c0e19d8a628baf135c26c84a321950ad62eb82b5243d1c063648f5b0ca21eda372c52f245a4bca2e1c67d022d170664c8e4702ba35c22b4c1ed0a1e15a20c7c18f1a0916de01883710fcd0d763198683057a0cb4a6a9055234e1de42af835c89ab1a749a244758dc6441402a822b26ed10fe15694d088673fd49db802127550fee28f912b0a8209bc2bb43898d3a396a177c58b20ba5692161d27103d6584a13ac22f070d08ee1868020844734ec16e4207a6e619620aac43f225903d67128a9281e703cc24b84990cf603d43098155040a440c28d86df0d7e041c1038f91124e0e94b2d81d11172040c106c67b29b9081e36f84970932513a0aac0f516a20b72096c5c106c103d6079867b1f96081429182ef036605c410480bb01f219ec2918fcb0936125c33e9515262a04b499c824313d503ce048808f0cfa18ba06cd255040d005e00b946881930cdc5c7407b8cf236c4a4f403d95124adc4dc401395320cdc543400780ea3b7c0798155007a001c0094041852608e2009c2e5134e39b417b80d91d09001e01e80f52b4e088c0798edf00ea011c00395d71f160fe44d38f051e223a1405a80b905f6017c03d867d0192064c1068d630082004a03dc03d01e63b7c4d382fb0cfe164476f803d01ea269c07982fb0cfe16b403d8618807b3b7c01e82d91cd900f601e928681b30a4c11c87470e921c043ad8d0d01c609d485d81eb058500f607a83f907b6569c111815500f601d47868d0d1e2200f406c8f050e061e1482c8365213e0e242de962a81eb08ec07a82a59f16203c02382e084773c440aa80f300f608ec78a422387f63c440aa80f300f6088c11dc65f00ca2b82111d46d07fa3c520aacebd0f3a3eec170401388ca343404180130e061b92079cedf061e01ee76f82a500f6575c80986130d3a01d40f186bb2b020b645f8407b80f617e4152869d00ea078c35d86cf0dbe56045f881b1101e1e74826810d017603d41468155061a39c41568095206e094c80d9681269603ca0aac07b0bf20a9434e86bb00ea078c36f958117e21e74146880f01ea02f405d86cf03620434022928724663b1487483c907860c840888c1526960c34079cad30eca05549b68da680f70a942de80751e2a184c03d928700fa269c07982f71d0a3af46868e6d041e088c11d42a5861a0a9403a81e300f610cc16c8045101e1e7405a80bb017a03d412684d512de170c33d869f0d6e305478a934b08ea435c4bc85b7281e301c78945c3854a01ec03a8433008a13544b7812f101e53fc35d83f9090a008a26ac075054a10cc0f1879d024a203c05d80f5017a0934a7f904d008a1b3c36f86b90d6a135460a939f269611d226ac1b1016a121488d89470fc6406c24f8686890b137426c849f1f6510ce0f189a71ce206b2152c1e32b020a949f595d6854b560436f81e3054a1aeca7686a100f610cc4d38045101e413424280bd01ea144c9f042a5ab021b7c03a81e32b4e439c2bf857d0a260a9494389a722de135465392c513710a960f186df2b4e15fc28d86b707f20a944d380451c160c342e18022854b078c36f95a70afe146c62082e0818b0a2c14682a518ed004e3c28f05258a3c340628365002525164a289a303da2f2203dc07d00f64a1c05c8019029a269e6de81571ac5264651e81ed23ce2f2a4c6d23f09b5262e0458091087126261f49117038921aeaf28c3287bf21ac1ef83ed18cd1f2e31987ca930f027c1a146738a2e2194694434d8ce63d1c930409f8a3210641a68de5200219f42b5809e92ef43aca85920c92eb14bc286848b25e64fc440888170f421f049c491c892770e7484d490387921a8cb0248b58fde1fb43d78f5913cd188e91594bd1d2d120634e93dc886705440a9801901723e2a063c4f52b2a40cc32540238d72008c0638045209a46bc7bb8a10818f008ca7a82d90d721adc01086150c2624ec7bb8119018e3b2c4af895b12c225744aa89570c76240c34b40c792ea08142fc957f018e119424084332646188c6cb89a72759188e55e8c17116910cea5786d0818f5804063897907e64e7c21b80cd00964f7a063d57f040a0f6c20192a100a61b442198a110646188c063497596820b2a49dc0230d72008423f893a916b299c546833b116924ee5e986d0912f0b04a424023912e53d416c86b90042184c1ed893b101e0fe41fe80bb2b2a09341a5904f004525be28f84849277046449d816b28364b0249dc34b1276413c6e8493b83521b4245acabf274a2b0244bc6b906961b4428e904f040a2ea20d1c259051500861878021034622d42c4860f112e0b8245ac1a3061e040c010893b22a62d4465e869d097e01546938235216a085c45a493b861e008434e893b12ea25bc8128591116925be18780210d3a24ec8fd89752bae040c0d189770d7622743678a0912dd25de18780210d3a3f2c4bac30f0d723ddc081496f86962f5c5999443131625d44c8896f1312261c4c689770a1a0c9c319950c912f1a7433f88b51e7e370406795ee866b07ac4a9410383460c3c010869d12760cd435d86cf0206317c25f84bd0426015479f849d1ea5040e18780210d3a0cd435d86df0d9e24ecaeb81a3112e040c8fd889d87d206ec0e248978d3a464c62d8f9d2bde06ec9864335861e1ae487f8c21040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c13e925880730a0c01982db01da0854028928700e2481c82d85bd0d4a24141838b61030a2cc48d28e0b0b1217841488ff921e23c0475b8c8d1a0a36e47748ef115e637ec14b80df01060d940e0806080670b6c0768215250e01c49038311031604bc0928fbd00de09f401c951f034e0c7c14182ff18e2446c7728df91a06322c6db803302090a0e03892f10c3e3ad4b3f8efb255e452a13ec2db042a481c07b827d1bbe552a13ecbab1a3d03de82d82fd06024f0c454403985ca0b6c10a9287240e03dc82d86a5278631c41838039063637e47158c8b1b6e156c39e40f785ca5112037c2db01da0854028818b250e521ca1d80f70c420a4411a8ff9191a3414606826b00dd03deb00943b01ee0ccc16d8215045e1efc8d78e6703d337e461d950f1df2060c272895881ef01c42e440ed85b601449438071063a25b4191920b081e547c086818b01da07a407b943b206e0adca688621052230346468d0524e601ba07bc2db00e2481c18882e51bbe03da0f4c0d51a063a4ca87806f191503de3108291216a3a7475b8d0503d211ca076d27900e30b2c03882db050609f4636878b05ba0c8c08682db044e01448cb8bd7192e482a038c2cb04d621fc8499575240e0c3c172878b170a03dc0768cbd063a0c8c17a82f3246a18841488cff05b20a6c37c870f257e3d54016867f2262164431694b91a4e16fc0384d278972109c25e4cff8596481c849887f061e2e1407695d2997b097c1654b8597aa2e123c5c87f212603ec888878b26093266307952a992718e40aa4bcb8c76180499f40db81b62f2a5bec19f16f92fa67248e4107c231ba5f3d3251fa91c4677e86c70e21269630789a497b751bc8864bb188fe3e1c03a8bb6975f19ec24e8d68961351942da418f9bf6063c716444d889a171492844ff8a8a13fa30ec3a3072e187257ecafd066e2c22130c26126092e9648b83aa8f57082c5f444cba9ea4e4c2b740b78d2614bc245868525a602dca448805215241540de80e50f561114151955d09950ede8d883b6971b13e47aa4a3986fe3b02515c337026d287624688b4939712640bb954f22be17d2468c4832019213634683a31d82362c9518465081a3f32236c6a12709024ea5086331562024c36391690fde1e843d787d108da28aa416d3ff082e20b416c89cb027911b63f787a101521b1c2368119096a0dfc752446d8fde1e8405486c71d4a11b4292911f11a22ebc8bc47d1891a2132049c093143a1f443448a2b0c6640d44e04a2b8c662b1a50ec6331561024e31987d101262ac23e8c63312b9024e36387d122d21fbc3d084af0cda024a3e8c6330335024e7f387ef0f4218cc363809306fe12d40cdc11d1381024e24584891fce1fdc3e086330d8e024c08e8a2b26ce466c51c40939fce18cc3fb87c10fde1cd436386c922f253dc7e48ea526ce15ac0b28093033628e22e5c68b0fa2172a1f6cae1138a397c0f88ad286cf0d9c1bd90c486cf446c26b40c9a1de31b2051c0a3051100e6aeb83bb05b2046401c846506ce2a7495e80c90d1a3d5c3f787a12392366c557436799163b9c77283ed2a2e438c1ba8fa91df5032654e8bdb17ce2ec43f291c103e20ccc50e80c880730b647738c8b0072046477a903b06ce2aa250ed2cf14390d9e95e84e3153a0eec7ab87ef0fda1e847ac91c9155e2e941b3852f2be23bcc77c93571719324613e8c6c98cb324c6df8e3698bf0cdc8b84c5b8c720ccc8b84c4187764bfa610c33b257130567388c55272613f2603d0df06152f7e23084570801170e05f81d90b8600c21b9d39d1b12032cabe4183929625448fc8960828b0dcc22c8f9d1f5e2f7c0a2968103052f7e8d58f9d012200ac00c933a812f11041ee80968ff7114c1fb87fa97af04cc02882da8e5736942be454b88c60342239c62105223a0a04bc0db08e6025a046c08d2532103c2a58bd4806700cc3954bcba77e3a52019c6fb00652f2634186330ffd2cce747850da59e02c4199852716010eee76583bb068639d21ddce751666143418ac4190d960d041dd86390e4618b429382511fee41f418a4b33966639d42828ecb1cca05dc2538e16874f183c1d344a78d420c3416d82dd00a2129c343849f1ad12e3e34c833b0c764ae24bbc41912ed143653f850d14f123460548ea502ee106448481c30c5a19f433c825929ee2344638828c96a32cd410a8c7895ff2bfc5a84b7ba0ea599419b87ef0ff2078c3b487811c860d6415c81651eca49e25a8ce171d952c0603292e095ff2c04a6544a7861a326c58690c315fd05de0bb84a729ed2c0673a8b511d9614147328b011d1e2e3c2868b7b14fd2e3e76585051cca2c047478b5114f22dee054941111c20eec11682270c722f7a5a8cecb0a0a39945808b3394ca14345354b018152504435095fd061a089c6389381082a4ffa420c5a50b4608844204a67851a0a1c0518b7a87771a5436583410db2380c40843b3919e318a1d3c6a1076647342c483a70cfe06e41dd9266947b1a8418690d319fd269634e86ba9323368c8818357216e045a4c0c991134925164a2898091a31494a1188d109f5282636a8fe88963126428a820b09622c024f5c63523f24e3c7b549e782ea39847439504934f30e4a9b49a3923a1e6c8cb496f84be3db2496c1ed1fd5249e0bf89168fcf14ac85394e121511e7638b914f056e) (ReplayFast.packedGroup 6 0xbf654489b905d62a840f8850f0d0a1c74080ca8906760b944dc82eb154207c41978127154e0404319815515450bae5fa8126825b04b41758aa30c662a9a175c22f149a18d4553412d9372049c09685f905fa0bac54d82ff06270c3416c80210603461436790c885ff2a2455389b9065e049ca758fb51c562a7455087eb251e3ec4a0b86931e4a143c60e8c3d21510bf619a8a8885d72a2409685f9137228643bc812725ca11b4531412d951226e419a89b9044204b41178aa30d062a24197812705d64b9c7d58aa10a0a468a175ca8906660cdc8a78a76825b2a9c54489b9065e29348eb812d0c7218ec3bc8aa50eae164442387d6851f0cdc1a641279552049c4dc828f05d641d43fa86ef0fe229345448681154e01bcb1f86352c322f2c31c850b154a59cc54f42eb851e29340938a8915521a04441806503fe1c0c5518ec117b22a9c64e83a300c221248fc428f9512049c4dc832f05d62a845548275051e2a8a093c2eb15422aa454481270e7e2a8c0ff806505361fbc3f687c91eb22a9c1478633064e21044668a76824f2a24526832d05d62a84554868111062a9c037828f0c6a2f2c5518aa505fa01945ec812714c6018454d92ff0a122a7a17ecaa70c6a2a241968689110641d4740933f05fa1fe4232863914ee1e0478d87fd06420ccca9642eb8ab62a845548a8910fa22044a981f505d626e4102832f1c560c3c0329075252a379c7e087f70da61f04587908b0cba15a2175caa915122a840fa91692bbe1fdc53b87c123420d0c54f428f9552166c1488aa70c66497c1478a9b0a12144454f89b905fa027c53b428f9512166c1488aa9154e18cc92f862105d60bfc4dc850b153e466c54e828f14ee56ec4a9428f9552220c14742ffa0ea1fb47ac87ef0f922a9c319888322c22a744e58a9f268218e431d87fd154a1a942c883132ae10bf654490750ff21e045bd806f20fd0556a808a630d2a05541178a8900de293419d946282ab1a742c4860f110618e42f7821302a90ad61658eae8537019483a428f8d5600cc378428385725a2a13ecbd5229d092e3d087af0fa107a62c186330c76204440988150f921f4c377871b075e0f7433041c18d3218ec0e041558b22183c58481551e8a3cda0e0c33b17c1063e35687ef0fea1d5c37781858fae14f4b1f40ff871e49ba076c3a30a4222e474c40718bf2181423a829080d70e5c879847f237e0edcae7849926462cac07f406188324b7c28b967319ee174c4938500807331441798d66806f00cc16e830f05c2481c310861f0b5a08ac9ad937d03262eb401b831f2a86045415a88cf06f218a201bc62100664df4170822b240e0b7418785ad0326187c9ad85b1292608bc01b8bad0d4a17e4aeb903f0692222c7aa86390646189401c87311ed100e6102957f189e476201bc03305c21884115937d240e0b74187861f26b616b40c986a5006e0de40188c03022a40fc1918625111500de310803326fa0b84115920705ba0c3c2d681930c3e1a94875950b227e0ad432386590636456c70b4033806601c490380370e9a089c116825f23024664086885f006100de01c8033240e00dc1c3806b00a233dc11580ed030a51640304185806600dc035896b01db481c5ff893080c32844a7b4037806600dc16c8051046a552c63c4037852218840768039250e01c40308aa711022a24551889300de1a241968c81267e3a0473486ed0c7a0a8c01b833f06d1018616d830f250e00cc310818526e65464076803900c22b6456e931f07062ad4082c12f1699018601c91690fde0b6c18782e505221884076803300e2481c1888635020a018454a86a50b222faca0c94fd170d041615e8ed481db00e40199287240e0c445268a5b0c1a03b4310810505b60c3c172806114b20616352859117d651c4af4889c820b295c11082d900a242d4125954b1cfe1e3c74e40ed94b6183406fc3870b1633dca12403994ba00e454c406b8b1600cc18782d90dc6569430f80530d4a4514133939880731c2403880390c420a4476a40399ee21c240198039093201ac9dc935b28bd01ae097822b169900e6196807100720b6475a40398b1600cc08c82db0dc65694187861f06fe014c352910f1c16027c1dd403380e200cc16c806b0c420e1c01c8a99159a2adcad2874d06fe3dc45a48a5c807300cc16c806b0c42460c01c401f803e4ba4146406b80660c3c01c86a505b2046403885910dc61d3433f829100d6037c76a80f522d21fbc3d08b9501da0af4a6a8acb0a122ad2076ca53258e293a06fd20722a614e4980406f954e161c544406b80660b64371829100e21d343848ed4807300cc16c928700e2187c9b282910e9a00e456f8adb12c62b8454c8acd0e12297434186910c7632043f08be10b0a056c283850b0a120ccc0f1828f15aa271c55b8ff3175900e601982d900e20c3c17293730e9a54649b28291023200e408c831100c22b2c8de8ab522a62d32030c68b0d5a1fb47ac87f50dde1f5431d94a11e4e4cf479191f7088603d42c1806b1852547402f88811002475a01ccac9152a2b7452c91bd29420cb492f8ab30a16454c4e14033a50e0b6c02880ed006600e4a1d8061142246bc18f94851cce0ccc037862105223fe40c78c0d126501be16d822f03d1018601982db01da0854aa5822f169900e601982db01da085490380391f12)) (q (ReplayFast.packedGroup 6 0xdfc6458ee50376484201ac3db152e0bac55a8961000629c403281970316156c77d803f1916025c560848b08fe3bd407084770f321bec8ed8073006a080a04bc2fd08fe025a17ec96105d62ad454b800314e201940cb8efb05361fbc3d0837f07e611245ae8aca812f2a5c1758ab512c2000c53881970316019477d803f0d56229c20183c1079224c430c403f80ea569c1fe83f91a063bd47738eed007e025a175c19727550b16560803d15ba187c7e2897e832f065c112ca71152e05f60be8960832f0b140cb8ab5061a2b8403282250a122b2c54b8a2b013e2a12112c29b0fda3d643f78a9714b6229ca6a8ad9044a162c4978ac105d62a144bb852d15950bae04f93db15950b161868ae10152147c54b88a711c21b4416c91d303c615d483d927f11b62a120cbc1970a3e229c0978bf322a607f61138dba832f229c1868ff3025e2b848a98ac100ca3d5c3f787c9032e08cc115947501d9065e110812f15b2305c2d4837f020d058e570819702c62ad20cbcae1138a229c0fe8ad9032e0014032829b0fee1f041628ac126562b4c54b81eb065e59948d98a85066600cc18e8dff04b601aa162cae103fa2b640028197025204c445384970d4e1a1a0fecae104ea318c1158233114e0e8c4e780ec832f058c55a8689138a2b64002806505362a5c3f787f903d60cbc3c091592cca0d841998a8505720c741708ff92a7a5a2c9818a5b1596142ca6a41638d12271408e8511206a45a456587ef0fee1fe43d087270f0253a41bf896b15b200141c18e51070a019454b81eb065e46cc1b082c502c505f60be81f503d62b4c4e28003156a065c7f98ac0832f000c55a81971cee204c3b1833b06263f8a001c003158207f424593d4800705f40fa8ad303d6271428f81e306761a5417280030dbe15ec17e8527159639dc40887a10f5e07da001c1e315c20c3c37a85270006001c641955902ba39c435894091595000e453834b05ba000c08c86b1159507f60cb8ab50a4e05f40fa8ad303d6271428f81e306760b944538ac1027e14dc5658c1503fa36cc001834a83fb0b9417541978a4e05f40f589c5032e2b0429b8acb1b862a141938d32832f05f40f589c503ea3fcc569417d83fa2b040be8ad3066a0da455a8a8506ca0c9c718852b159505f60fe8ac105ca05f456581970a4e152473b8ffb10221b2c193832f0f5e2a144e28ff3235e2ad40b29202832f07f4560819706f23fcc55a4379832e05f456582e528362b8418790732379065e0be8acb03fa2b0419d89c525ca1de439a87a1032e55b455a4197938a0cbc565850b05ca494c73d81190dbe23fc0cb830f150a0594a428e2a86d307f4560855b066a2ad41b285270a562b2c28a8dc3123227140b2832f25ca143c3bc8735264204648c24365a56e3fd44e241fd867607f4569852f069b38a4189c67527a907f60be8acb092614dc9ea417d85ca0c4c560817d06722a140fe8545211d0ce6a288ff12c5d07f60be8313158204fc1728513182a05e46e191af156a07f46c782eb85d60c3a0bec3131582144c19d89c5065e4b947fd87790ef6149c3d087f10ec649c47ab961d156a2b8454289190dbe05f4a89431385ca229ca04912b0a82059418987672d262a14570830f135a001416d841f119e2b6219ac33b0d2a12ac56983bb03ea402c8e28ac10a4e14ac565849f0626271408e92e50ef21dfc39a87c106710c4e28c8e7323761d6c54242fd8dbe0fecb4942eb952e0cec17284ab098a122c09f93d520e214dc5698acb0dbe144c60a82eb15ba1a74809803d00420e2456c82dd070657a46da42eb827e122c54b833b0d2a0bac3cf8f590ebe1e9c26691d085d72a5c09f833b20e22b4c938941b1389049e09386bc82ab149c7db412d867600548e081e323aa55fa093c30d202653b4010406f8b1252545848a16807b00f4093941b007a0bac0aa80211fea254c0378a630d2a2a243818aa3154e18cc0968aa1077607d47d591c5064e0bf20aac03d02aa4eac54d415592a601bc1758a630d2a2a243818aa3154e18cc096803d0956055455083bb03ea3eac80591c5064e2a7417ec5270a5629dc7398a9e82ab049c0aa822100de2a9c5518a8905d61c0c823848115490bae01e8127276e4e0c54d811905d60bf454e91c128362a8217ec127061a055401e822100de2a8c55386a1046e2a9444193830256049464d8119276e2a6c4a98a891cbe127c5508a9f03ea3faa07bc30501ee0c1a175c03d024e4e0c095830d0d4205545448333066e0c141838a7701ef084c07b8ce482ab2a9c0aa8a4d11c200f20aac1272bfa298c34a8a890e0604b419682bd23f22e3c6108505154a18e434e85910c561b4489f82db055a1ae484c406f9512049c17595fd154e298c0aa8aa505fa293403782ff865a2e3a17ec73f00790bae093803d02022a240968883045e08ac52682eb1f7a0bf42fc8aa728360eec3f086390ff90bf6441822b007a0bac7568fbc85d708bc5268127007a0404186802105d653b41dd8aa7151204b438191f885d7049c1868155154a298c1178a4d151217e40e08aa6825b00f409386830d0a2a8c54d8101a136454c9d585b1062500f601e8a63025a57f4093403d951226e41758aa103e2049c34a833b05fa2a6c17f8a9d0d3e125c080803d25ca52c4293877b0cd2263217fc9b905d62a845448f25256d) (ReplayFast.packedGroup 6 0xb6c1138cd087530ea44a8413b81da257431981131856040409d8962875303b44ae817d0c66044c615895502020aec4b186df076e1a74809803d07060ea434188050f4a3e8c6e582210ce212cc17043b7822630ac0be82bb12c603b44ae863302021a0c4af8a3d101a25321d4c5f91f950aee076895d0c66040409dc60724bd044e499810101da25743418831075200f44a881130c16001434490750fea1fc43ea817d0c6658546e48ba112b612648cd895726522e9c4af4113875225444998963022604ec7b9895b2afe143c01e810101da2574341817d0c6618242358fab141248e209dc96302260ea44a88933129a05f4076895d0c660404341833b0d2a0aec36f895b0a1e04ec5e489591eb22c8a15dc0ed12ba05f4319803d0d06598c4ad82bb1f69044e186894d075208ec4a88933020203b44ae868302fa18cc19d86952962256c28d86df1e9a044a1d4c3b707520fb44b1830d129a05f4076895d0c66254449981010d064f9c38e895f202655fa1f6c3b7020203b44ae800500ca497c1efc63302f90ea61db80ed12ba0f7c4b1800500ca0ea21efc3ed27520f7a1f6c10101da2574a758fb51f1e255c4ad817d0d2e257a1efc10101da2574341861302fa1f2c4af43a987520ede8d88ba0875341d43f7810101da257441892fb1296082c5b34101876e04044aa8831075224cc2919153025e40f44fc8951240a0cb44a54101820203b44ae83df12be17ec0be43df82020f7c4b184ab10622544196894b07da0c3473543ed92a20c9c4a7832d12960cbc3ce893287bf03b44ae812d8c0e05f2080c101025a253c1938950825b04b44b180ed12ba07fc14d87ed1eb21fbc3e486c9119a2544420832f126504b64188951065e0cb419389331296253cae6812d12ae14944f380e10f3a31841138192825b2544262832d12960cbc49980ed10622fd44ad812d129a1a84afe839f061a533c16e43b7876e00f4076895d0c1205f21dbc0ed12ba00f44a88327129e0cbc49983b7086625541c1832d12961b2c36483df044216a43e787a507da4e0c3ce43ed81da25741c1811909690f7e4a88327129e0cbc499832d18c2252a1dbc951064e253c196894b065e24cc01e86cb0d9203b44ae89630c162ccc83a89590fde4f6c3e487a112ae54cc4aa852322a64eac24b912681db0f7c1db80ed12a20cbc19683271266252c4a7851f16c6468c01b43df876e0f7c4b18275020304044a543df8c2a0edc4a8832f065a24cc5b1894a876f0edc07683df0a3a47341cc8bb087bf0f7c4b1817d007a18341db89570d1a0e1c13a82211296063c4a843b7ab7203b44aa83df076e1a148cd89590a121f0c3f7916912c50ede4b1817d0c6a0eda1efcbf501d90ea6197895083074dfc62b40ed81da05f2080c32d12a103b6080895701da060c4af83a9200600f21d4c3a912b5060e8e6823b09a904064ad80ed200600f4235810112aa1a141dd83df0c1e25441f6893307f61cfc4a8894b03060cb4b29866487f718d439f894a87db11ac0c581f12cc65614102865b1ca90f7e01e846b0d3e257c76e85270a56256424f968109ae46ac27d85030d9e401c7384101820256e44ab410192b60404499850f02fa131407683ff007a256c23583a90dca324c4af4101820203b21d4c46b0d2614bc388410187fe0402076c3a912c620c41c38275045608cc45c80ed077f0e8c082856e81db20c459b80ec876f09d44a543a992c60eec4aa895b02fa0efc01e83a9239a0e644ab83b712bd0efe8b487ed1eb21fdc85091ef12ae537c4ac43b7a2d21fdc3e08f270a561c844ac43a992c6256c417882b07b60ea41dd91cd0732257c760868d0d5a1fdc3e087ed1eb240a499993790a5e511c3218641279e15821d4c39d235a21344ac439f861a43d21b3c3df17d1089606e8bf082fb2a5c01a817d14e100d601a8ae1061a000c54b822515820d9c9db83ed24410d9e01a8ae1061a0b7401a8ae106ce401a1c4c58d0b1224ba1b3cab5006a2b84afe86cf02322a5c1128ac10d420c340018ad3114e25840fa8feb1c562b2c10284f5033a127c2a6812506ce35021bcc4971f3e0ea2112c00315a608944e281f1065e0de4565838906b641943bb4389806a2b84350830d114e0ccc182837d066e2a121bec31d063e0b7416d8215245605fc0288b0c86f3000c56981f1065e467c3de87c50f5e1e0484394c706b605948bd8a84844b13140018ad3006a2b84350830d114e4edc16d82dd156a0eec4b08119025604940fa91c928b635a43d082130f7a2c348cf8aca806b2a5c355800315a61b840be8a7105361fdc3e0803512c207d48d092b1159500d635580348007000c1124369839a2df21b2c11d12590cd61ed88768627126c1be42fd8b222f8a175c523073d057e196815e858b1424889429d8a2613fa13cc5951689080e32395aa83e7120ca0541e7a40e53f20ddc6931435065e250939682c71a5440e415f8c6a09e20a0c597077d03862c88a36812f1a6c0a04073a40e0cf201fc32f02bd000e0019405006b058c4b04003952e065c1758ab512c2000c53880351ee62b8201ac19705d62ad44b08a97000629c4839851f0ab62294450806505361fbc3b491bd159600d401f84c528124fd40b28a85232a0c9cb32964318be0a740f981e70a7d00fe01e8065156a1aac56082c50916357c3528203250e))) (q (q (ReplayFast.packedGroup 6 0x165e16c9380894f14649c18125094d16360428089010e240447789211fbe46522c3c085010e41842c388f7232a23aa2c3cfdd010a0224745458581c2523a2b5cce31a5e171468b455387c200f22a4c9a501e9151e457869528550a0e0af93c710890986012802d16ce5762103c20715be57f49c180510d420c34903828304c2089c82d8309060a076c085803106f6446c2868a3d0d9e151c36f839f0942159c2a9832303420a2443f85488aa7159c140831b036213d42a4c5552249151e1038adf0506098428686a12bfa089c9c1830d20b60c240858bd68a1b0f141cf42618506081c56f95fd2706014411a821704c230cc96d4283840e2b7cafe93830d420c34903822b0712416c58542078506296454a829b0ff21e041968207066614341ac4207952a0a0c103838704420a6c3f78757063a09443eb80348a1b0af401a428384ea2b5c14d87f90f021fb47ac86890a1a2a54032920704be23348a7870f1f424c141998bc722e20b8431c82210c5a3dbc20986c901a20d6405082828a1b3674286829b15922acc3f7824b8a12092a103c2070a8e4b3c1998b171601151e14d87f90f022a5452c8035013e36bc4e14207840e296227bc1f52341081e54a829b15922b5c10387ef0f920194196833125f618dc2848ab322c22afa103c4c50536151c2a48ac9083219cc33e86790b321d4c27b82070e0915269ed850b1385151e262829b0fda3d643f787af130e2b249a085370c722c04199831d063e48ac0b2865909e219e4a64451b9e921e3ca5d43b78a32299c6f986f68663146c31b8331076e019414d87ef0f9227fa1dbc33123fe146a198c3b7066226dc1988637137e53ec4da43b78a360cc435583b7000a0a6c3f789b729aa27548ce91b100650ede28d86890c6e04bc1708221025a1ab43f787c9076e16a228dc1ff0662146c1968969136d146e03283bb087b18dc92f40a58a4a33d421e80a507e50cc60c580050c6e0cc4032925f0316143cabf8a9105361fe43c0884502f90dceadc90812cae0dcc21090f31fea466c92983c5092e46ac30b8bed0e561524af0967b23020c3c3a38ee086e75134929851b011602842a985470a9203441b98d908aa7595c2178ff524a643cc24b857d103e368c2c2451b8a3610e42b5851b08725134b2b90f3078a125c2a98da101c248bc317825d0f55161626c935309b515d607d921a8a9b31346a54539aa5e00c2294cc51013d0fce04888fc87e31fa401e43c58d4e125c5f99289210216642c5859707e6494c17083f1078a05245ad85c3091e13dc18585290c5a54f48b34529856e419c0bf920889ef48aca16862c87e7125c9448bf306e50fc624b92890b2e2fcc1f880250f090fc624b928917e603821e2c68720ee4d1a1b9c12901c101ee0a484a321660dcc5ad83f3003200ac01281930d4e536c1f883c50a52136c0ec82e121ba01eca79853880f74e0c1108527189e13dc03d83332a224b844d544f783b203f406884f704b20c2c144942d085218b227bcbd509e62364b3584f70c5914e61b482051f2a189c144452987ea536a1f9c3f3003200ac012852903250fce00c8025005616bc0c943738a72052435394db07e60dcca7684a309b60fd4859854d0dc61474a8886d10ae215a6952809e8a9b0b6480a43738a7205243538025003200ac1e284a32166136c08694f706e5152e4c289488a7f0b6429e4539805a14e409492848a7b128cacf874e8a73128c9ad85ba87430e841e486110b1209e450b45298b561b8a1e2c3c529b62d6426e43cd8d460f32281c1d30a9513fe0e78c550af51396156870b050d135e05d908c89ab39c470284d8899b127c7aa44b38b6247ea241c6e727f60fa2078cbdf2c1101e603a90a3051901de03b80f12ba201e2240c9a9143d012603a80f100923e1a23bcdab02b231fa23acc371ef511ce0be957f1c4511b6086819d17ad0ff61939654875b143c29783ad20910fee34f830d2bd203b47dc861a87db05d42fa831d1e8218aa1b4c369033e368a1d4c68320a10d7630481e91e450aee11795fc8203543c04f40ed8cf6125c11d86be816f1194293963c813f254408982bb12c60404afe894d075202dc04f895b02fa03b44ae88e112961a5419d835c82030aec4b183a9016e05f404f895b01da2574319811302021a0c11094b31022254440289651f4a1ecc2c0866b06fe2e0c4ac852b0fce39dc1fe42bb87520aec0be43a9813e256c08983bb0a0e0ea205bc09f02fa044c076895d0c1200f405b91b7077502de1f6894b02fa03b44ae860712c617ec4af89510c1200f42fc809f12b618cc08981010d0620bc3e1881107f6255c98e80b707fb25349db895487f71644a75936323f20c34b00904e816f4c7405b43ed81da25740be85fb12be164430389630d3a182401e809f12b618cc08981010d0620c413588e10e822bfc113822d12aa4ddc0dc89570a52256204fc3ed12aa05f408980ed12ba506c4a889630c0e0aec2848959013e28ac4a743ed822605f4076895d025e3fcca8a82e112ae0b74110823b12c61a3490083b786fe4d3a1d4d4e712b104ee3e6803c82270ea4abf895102fa03b44ae8633022630ac499868302761c744a6413b82fa0ea44ad80ed12ba18cc49981010226255481587792afe254409d8c2b0d0620bc41882e5061a02dc7d5884512ae0ccc4a58aed278a) (ReplayFast.packedGroup 6 0x2b40ba943b001e02040418cab033e1f6c0b7837b02e600c20b7c083195601d404480871a6a355c6a48c4b04ca056c81782531ab1048600080ad02e201cc004812b290e103c090816f112a07d4417417384ce0fb20b7c0810112020c0438cc9199e099c18d837b180504860448083010e3e6c44a882f03ea332466a8ccf0636189466586d519b102b60008009001e0214044831f290a0c8c8d793fd04ce02b4092812b105e04841f98ddc824307d444a40ad9ade2fbc36787db0e0d01ce0008081094e20fa004c001001201cc41f88f680e7002446588fb000202140448507107a3a2c2958be70f661ebc47a88170f7a3fd47fb88f106660c7c3f1856126ba05d4232837f0149002647d800101121a84186800911ee0b749db811922da23c2004c081010a02240418519259e05e41a483471bee32e4191841d11e6099c31395e703710006000830d000200240428089010634041418df68003002400780890106021c1a58073000222c4463833b1d3e342447782bd26a23aea000c00f001201cc1a580850112020c0439195066e1db43b88dfd1d3e342461f8759103206840cf8d611c5e0004b20817302dd00060428087232a1dc440c876f0f660224293800111ae3a2caf888d5286a234a000c527010a021c8ca877110321dbc3d9876d0eb21dac3b183370316022434a91d10c72000445f8e8b263a22f4a1a88ba80030b5419380ad0002020c043815f043a0eec2ae84ab024108763668637043a542c4944073810a022445988e311f6232c1948341208a1dbc3b887b310323a2c7fb906d11ee149ca1a88f48013003c04280730a4e002411288b311c6232c194904520fa5902112c00900e6149c00780850106021c0b78871232a50ac3b686950eb205ce0af88dc82df02140438547116100260048073091e04e63508081010a020c9c18125061a57f465c837b119e3fe2004c073091e0214043800902720c346f4413991c60214043834b11960d046f5400980e6123c4388527010a021ca1583370d221a543498deb0696077c1a782b31bd2378c17980091b0501ce0078073010e05bc0b98139010633bc0cf8e19044a238c0fa883a844b021c0b9816f0272020c67781a1044a4e0c1a588cb06823a82112c00f02e604e4041808702de33bc0cf8e19059e0cdc11242cf917e22cc0fa883282e7003c042808702e622fc45988b1232a1da43bc964f106505ce0b98a7f0a5610644754173801e01cc0b9852b044a106447b4225810a021c19483190eda1d6404181d982be05f20b9c16f027208940b981d9050706849c14173844a05cc0ec4225867642420ecc8cb066e231a0b9c083010e0c34673416f8272485400786250c4e05cc039816f033e1d740ec934b06c616ea0ecc1a50da2189c0cf86b30d7201d40ec80cb100e19fa0ecd223020213e40c4416f801e18940b78173027248540418d0f1a5e34842dd8657059633ea0b9c16f0c4e189409c8451084a020c69792151a1e003c70081730b760b3c67d86551a5a0764112848683b3020c15583f70ad6227a0b7c627001e1894700813903b20a0c0b78173801e01cc0b9965d0b1a0aac31d889e85571a747d6416f88a2189c3128e01100e05bc34e85ef0c2651ac911416f913e201c03986270cfe1a7c31d816e85070a0c0ec800f02720b2c90a8083055633e468686570b750aae04186d51a150a0e0ec8627001e04e40d0819f084a01cc3ae8283033e39349a686570b1a16ec0b991671c650a0e313875d0abe4d34763825302ba01d464f4253906620f415e884a849f18ec0be41d983b204e2112c0bb12123a6a0ecc1d90c4a020c69541d9801e01cc312819f084a395c2af8f3882df14bc48d41398272189409c800f010a020c043862702de331470681d9084a38243ae8df50cae163448088ef0a3246eca158693123505be0b7808501061094661416f810a05bc70341d9801e01ca0b7c1390c4e003c039816f0b1a14bc28c91bb123505be2af81d902de14ac48488f683b3242429588bc82df020c0438282827302140438dec80e70214041808711f629fc45f91950eda1d640af8924801f02a404180891a3601cc20a80a90272003c51d816f24f2424c80d810d1f02474a0b7c2ab0511003e0548a3b00e6003c8428288801f02a400785c88273003c03984150152020c312816f0d3e1a8434e834b113e25e412781390ad606240ec416f80e618940b791670272201cb224139801e02a40428083198a04e4663416f8c4a02a404081c30a4a1ff40b7813d036505be3fe81c3015202040e6816f0df200c402888e083b307642d580830daa34642638cb483b3020c6878d07195e131c489852b121d003e00781d903a6390a007c41500e602a422d8f9b001e406c129802b0cfe15540418089019e118c22f85910b7e227a039c0a900e602140418087017203340b88cb71c86241c18f407381520214041808700e6170a09cc6d5197501ce0548083010e01cc18d8cec80e7554c09c80bb019e01ca09cc17501523ddc09c8467232e25c40298224827302040ba89a30272149421085752d1504e6040813924c51726041808719e633bc36a8ce88b87097c65b45bf9a3a092467044158dfe02a420a817322a2020404480830832129c8278d08882b14640408e430366003c8ee84150b2d16ee480833711dd16ae47a833711d1)) (q (ReplayFast.packedGroup 6 0xa4410ec039013d015e05a911721c6021c18680570062326c269820d21be0874112c03305c1015e043805721c60b6488b822501f203beacc81da80af03ec0779599222e438c043830d00ae00cc86f8253aa8608962698591251103ee07d80f901de02e405d80b52b32445c8718087061a344c12185dd0bc617a4acf82f105ee285cab9947109c20894ae594b7063e0a341348cdd1a4a2bf40328568844b0bdc10ec0f92b320b640edcc4f013d021e0ed821d1a26445c87180870e5214f412185e3006255cc7b39590843b344c88b90e3010e1ca429e92f109a60b746a082da83b70b8c0ed4087a31e021c18241db8fd208740ed861b07aa0f4c06183892bf9076e3f48d131f52173c2ee94412a364bc40ed84d3029d08763f48d130c3e18842c4935b0bba4abca20951b05961ca4374893107661c22104c6a10bb2187a0eccd9f09c90696a9f8ade833f12841e0912481db1b7c07691be833306640f681eb177d06664bd81f1133506562ff8ac88323308c8098c1a82e74e1c529415f97e622e20a0c227048609743c941398b1646ac99883cb241d048631a81f12a920202083cc0f14d1022633e849f261617ba043c4d32b3d021686c82b712de0d4a041c6190c3e16c42014059a4ba0e7402c81290106126ca564059a31a0e748fe893b020e0164605854f0a96081438482cb1c41020e1ce91bf01060214566852b15a9021604185270a2a13ec20f839d025252b2041c39d025246b4879839d0262315c04188cf0b71020ea4094d3073a46fc2a782d90cfe2b7c35483130c460504b058e7f1dde171477f864b21124f62040c779108901ce2c892128013453c12f82872ba60aa405082d08003000400487ef0271002643c8085010e1da4004919510e1002603980090f3a0202004c00902410206000807304ea001444c4009801201ce3ab88790106021c0be815f10cd0026039825f001200043558081229e46045f9896d01124ee463082db24fa0bd42ed8686811301cc004822702e60b74110914f04be06440408bf3117219fc2c8889f0b02000413a87c90d56021c2b7808906fe0e5c30e8065078a169c55195dd1d520ed448a419185ea02220b9c081025e217c5b0407390e21da403940ad88261c643144089a00a0002039c0ad10f10026000887901121fb47ac80090ed202140438689232a23948a7825f066601cc485408980121ebc0428089228e05cc0ca888d00021aac0408227045a3f940c886e122f2106404480870ada3e547fc8eaa832b022404287af228e1da443c8087032a4654475825f18c2482c17041958e1e238469182e082e7002413a800080131ebc0408085011205cc2c580091112451c0ca88bd0a2e3cb490982b1241a261c0308ed6832b1d5c43c8083010e07620b9c88902e61d5c43c8083010e076404480850f5e451c3b48879010e22f48ca88b1130e231442b8633143105ce3ab88790106021c460815f125104e67f386890001048614d800080e71b6479186392a7e227a004c387000321e4000800900e60cbc0428083106607ac09088af25ca1de439a8199032a142c2888119117a467445b412180120004455830d02423dcc45f412180120004455830d106601cc0f5832f010202140448087229a1ccc39d87391fba41843e2877f1d164654995835b117a22c445d833306fa200a000c073000207ac417400180e60cbc0428083000206640ca850b0a220464446919d1111000639c877f000221b49728072800301cc19780091156000404080850106021c350817d057a057c16587590efa0d64199830d1bde0c1c182913506fa45ba039c00110a5003e1868f788013002409088ab010a0224039800f11f6247c2858173155e04e439b87330ec63f7427884ed09de371448985270cda19d434f83c509b6235c09a918682730024007812100e6247c28588fb065e02140418139033105ce48f88fb065e02140448083091a1eb409cc1eb108503de0f5809e80e700040048863001f2fd44554009824200040428089001221744308e8b00e61ed442c877101ee048445580010271002609088ab00020024195832f11c623dc8a78bc706664e0c00788ca8013143c09080850112020c00488f71d161ed439d819903da20f2004c121115600040428089229a07c439987391fba161c3bf8e8b001204e615d830d2a610026004835a824321e40b98085010e048409c914d0e6641848ca870f11dd05ce0428087024204e48a6873320c246547ac873b0a1e0cbc4558001010205bc3878b2311da231c2c583a710c905be3418f0a82731c3c090800110b603dc3b4877928a207d441441219156225436f955a81ef0004042808710b6465442e40ad810a021c8ca40a58a3205e48cc95cd13ce096c0c885390ace4a74ad740019156506c00040738676003e04280891d16403ca55400986762352000c0730002020c04380090d424e0c18695fd025603dc1a4800f0646103c673400f8d420c34afe9383025603dc0428089063604e46fb400982420b7400486b51eed0026000812105c202b40ba817100120204007816f2922082481b80f904ce31c4052416f85c20b740ba943b010205bc0b981a50fb617d431782671ff231c4afd910482e7022404180871962333c6758157063620e419d8d0882df0b8404086f902ea0dec46787db1ff20fb2007c0010242) (q (ReplayFast.packedGroup 6 0xb84af491b516c100be013807d00ae0c342e38290804f01f402b830d28da0094373802705ea00bc371946d17da027caf49368805f0174964802e80bb454c39482e100a604a462b80c0805f2fac33f8d8705c1009e012946d0dce01f402b830d05ca035c02e830b0cf2009c000946d18b200bc91980e9027a0db43718bed1d223c547988ca31baa39e4799829f013e01b40e38239088e40b2074c5b5280100be91989e0804f009c01780e922a61b8c060d46d17da44642b4405d81ae015c17c805d0492009c017821b01d212dc33f405da456015c06b937305f2014c012946d0dce01f418680c10196033c153824100ba0dc409e8b61006210bc8dc92850842043c1429143070e33742ac8b212945035e03e82e08113470c22b84211b2101f602b830d00fa1a949b582d928da0094373808927ca385a044c0250dce44640ed407d811216bc33f80890456035c394946d00ae01f4186936b05b2009463881150dce10b421781b32232018c04f40d7a8da015c03e830d26d6022411585af05b20094185921f018219fc63881150dce10b421781b3013e030e8818c4e8113015c186807d26d651b4012808908421b9a044c05700aa0b6404482351866085c3174089a3f60154290808703f901f602a807d21e201f402b80250112015418682350c4209e2044c05700fa021c16c822702be4392043c055004e3c3c11a407d8b5e00942d89499048a17b403e808f0122030c87b407d8b5e00942d885ed045631c42d780250b625264122805705e208bca36935b022a1b9c18f8ccd0842380487b405780ae1a9497883070e520b6c12186a528da0094234807d09663c7c77d407d9d4e098202bd46d00fa0c1c18186a105b601549b5921f0426030402b90b5122e00b47de9103020101f603e80870c3d01f603e80878d420c2481095fc80fb0b6c03e803305b901f6a36872921be015c04f807d0456245c0168fbd20ae543a03ecbed26aa30349d5905680af4abc5f68efa80530194926402580ae0224014836b1a260094043872900f9021e014836b1a26021c04480570302061c1e980250616035c2f1957303ae48cc63841d786d60f4ca9a8146830300941b58d131ea60154a9a402586d6021c68980250032060495993fb1f3a02f406690190616178c5f2934307550606043836b1a2606040c3c0cf20320f3cabe418186d650a400c802507a6162425c83c501f649f202bc02906d6344c02b943f0302134c94440578cfa00a402b93fb0302162408590e50971015e01480890292015c1b583d30b12344c0c385890cfa0f149e592332095061e94291fb05c1015e1b58d130186015c7d340898052021c1b5801b004e00ac04485950436315ca2a83d32172033480c8809061a187c19a943283034acc066814e811300ac013801b010e0dac689868701120f4c1e882432102050426983ab01d20834a36860f1426087c1c382af282a447404f87091b31022601380bd019a116469f4087810e166404482670c61021e1b58d13010e0604a03942904064aca0c0c01906d616442c594b9097254f493e40e98056006c5d240898056006c903836b07a60f4498d8243092e134c97883ab061a00dc48b4087a40e01f6018805798e254d2014c057005e00b40148375003a326c1bb819307ae02f403e951707d2015c104911a80af000404380570112208407482f305e20b940c080cb017203340db81d100fa0f4c1f58c750b7a31741688ec3052654843a281d7047906060438057011203a41798d130302061c91284da830f06040438057011203a4394830d0946061c31088cf05c1075e64f84451949061e043805701120c340844181810e015c04480e9061a0f440678037069d03be28f857681d3344c07783d107aa03a4066889d0bba173c6b940ef80ae021c186808901ae0f3c30f40d781ae0f4a044d1e107d1015e87191170112015c122825281af3ea42ee84d32a85015e02b845301ae48cc06840d7810e438c88b805708a6022405f814b2a86090c2f1959f285251c450b84cf01de0b640c081e101ae44620c0d59906ae076a077c30d2b960b8488c81e10066061a046c04b05c1022602b90f900ae114c3948bd5010e445c871808d011203bc0eb818122a203ec015859528e251720c0c45300ae03bc27987290112445c9cc8031021a0b82077c08700ae0234229872917aa445c87180ef03020b6409e93990a4a525a0c0cb5b2cee06cc2b9934881df021c02b959920ae060402b84530e522f54043808d051a415c88b959921c60c340778dc72bda09a404f4089810e015c04684530e522f5417982f1222e438c1868d130036022406b8225013e0a34134c3331fa23374134806514b909a666e89b114ba46cc5254225810e015c229808d1a26438c88b82f105e61ca45ea808901ae415cacc818185b203be17981da81af572c29295e48113006400d872903ae37c4a2e81810a32022426491092b11023687180d703ae02341b482f301dd03ee50b85890469035e39482f3222e5664871830d044a035c07d804b267503ee186959921c60bcc11280d70e522d6c3c3803081af114c3948bd5222e0c3400d80d70862042407d8f7d2691089639491171a22177c2ea85b3013e0a4495240fba40a06bc055405781f2566488b90e3010e0c3407d8057094605243fd935b2a860ccc86f82250a7e) (ReplayFast.packedGroup 6 0x29a45478173171e1a546108ac90c72183c34e814681a3041407e80d104d205f452986352a4e497c002810704822b1c14a8282820b03f40be89d5176a01ac013826d14d103f613b8105050a18cc14d87f90f0203445cf80fd146a586c4cf410584ee09a4a938505050a009c08282750d560a7c23f82a117fa0f141cb829c85430104564429f84ee09a4a938505020a2ed4013847f1316043c80b429d8c322d4a142c275146603445ce827705361fe43c08bc12c36267213bc27504ed041613a810504ef0014563410584ea034414d87f90f0204145ce8a33183659345e04105820a0a6c3fc878101a20a140cc945104ee29fa142c9f31462577c49f427785361fe43c0964d14f9041613480fd2622549a07ec633178903463448269240e0a1400280650536009c3f687f91eb21e04082914f04be2f1c466833306920d1c170917116020884a4e86390a4e3dbc316863304ee081448e841301a203f415c8359178909de903847d178a4bdc94a4105850a001414d87ef0eae009c2cd82690dd60944082829d0d8e0a7c13b938715950a7e4e989d100d701aca8a429d850a001414d87ef04d20ea497d8b28820b0a142cd86eb04ce001414d87ef0f4201941348221151e0b8408c8105176a497ca6a85a1096a2c6a14ac27514a618d45e591cd15910a160be82830d121a04134828500da0e1c13a822102e62a3c529818f13d63a8c5da428582fa2b1c344838704ea08845478a5314d201940c742838d1200f4013860d04da2dac5a5838704ea08840c78ae884db00f4306868900da0e1c13a8221151e063c5294269951e0cbc4de41bf845e0bba045c5990056099c2f592131a6101b61728005152601b4045817d067619547ae408b85ca022c19787b722aa1dea045c005138101b6134833b05ca001434786810d5a407c97087ef0fda1fe431c875f0f0201b41ac89d713ee0cbca668a4080db270414b8527089e18e419d832f25ca06fc071806d0c8a19440c48723158d01b63ba87b900da022c02f82e884d30cec8ba817c84c30164013425384761ae41fd4249a766009a122c6030c1a2b7a121c46121c1090632a865b1a7908f612c946f051108e61939564815f184493780ff015e495c09e817527fa2dfc4839042844b05949e0421f823a378210dc1eb0671082691e8dd081af07ac938929325c9025e19d87610ef220447df8fe3012e0d6473b91d10542038c29d80d683fb18ec9b841e18bf607020ebc6bb0d861a7c11d41d5804e552c81b80e78c9218aa03ec29501ce01f20e3c48d0a5634e422441c5858a3d0c5fc41b5951645fc0fc84ac8313142c3e1418786e210ea0c0c58b1efe108c11085f90309042651383b8810f042401340559e4e072c31a8bcb267a0a5415f844300aa0d12020c63b0bf6160c31982e50536172c7938bcb20d645c43fa80410faa1bbc3a483af267a1104073808682bf14ac7e341478b1210fc2f74123a39a009a087c14102bd04261d0926e80ab1dcc02a40e9a5ee0d6a000c0010899035e00090da8183000481c40b380020b32045c001253d021e0008eb880fb000484e406d80021c52031c00101650176000878280ab00043894029824a35a2013c03d004b47840138063192a009c01281c500520c340848027004a0714014830d0c42018c01380251e5601748c982cb1efa44dc87e805502ba35aa031c027004a0714795805d00520c34031807d0c42464c1658f7d00da170487e407d82120712036d13718f9018e0138025038a00a4186810907c2009c01281c51e560174014830d05c2147431080370c3e464c119822b0b5a3da435282cb1efa52a40dc8c7f21fa018c0c49483035e16da02ec05d040a55fc02a405d80520c3470b4055804e00940da8e3d1c8e56641ee8e4c8053009c01282e31dc9009e013802500521a9402a858900ba0c3417b92ab0bee16c49ad8371070e00dc03684b725421cfc70b88ad027a4e6431282b1040607cc068814b03aa0a746c3406d80aa00a401286a5004e017417b8579255501762c486a526b60b741b884b7254248cc498405580521a94013802500ba015403682df00a6042caf484b70cfe28b464d406d80da017202ac05500db0c34310405580aa1a941b884b30b9a0984987808700610176014955f004a009c1488efb05ee1644a4c40298052186c02e830d29d643d202ec05d05c200a4013806d05f60174012805523f6021c29081fd00aa186ca3690dd1866576433e86e701124ad2036c2dd00bb00a4b3f80270216014c01482fb2bd212dc02bc0e10cfd00a602b802900ba0b64371405d8b1600a4170802729060bec2cd822b2ad631c2014d46d00ae009c02e80291df50176012830d1fb23ca4935810b2705015e30f85b12bf900be9e582e0804f015c18680270c3e009c03e8057061a1a9401782e100ba550c12185d100a618848da94590372506458a812280bb0c3417080530d4a1ca417886210b1259c41d18371027a382a017c0d7004a015c03e8027005e454c35285f9061a0dc4af4935b070e00dc4568b47027a4c3c106863906661c240be8a991ee23b62017c0530d4a00bca0081330b125062017c0530d4a04a425b802f06161ca464d402f8d4a2c4a013c07d004a009c3528279005e0dc402e82e128da014c0a3915316c2023c04580b5017e0b24100826d254a20d202ec3712a56))))) (q (q (q (ReplayFast.packedGroup 6 0x29840c78a4680bf00f4306817c800301c413a925d0d121ab43f787a1200a0b2c030800129c63ada000c6ab00e209d492e9005070e08cc0c8818704561a2435687ef0f42018485792810c3e39fc07d92cd006e017c35687f90f020d2c4d78edb22b20d64071906305263d74a23800080c31aac13a8387032206040308172830f4014038838724ba09d435586890d5a1fbc3d08187032324c459b80371d59061e1198a8b0456060407d806103f22804afa41818b1619cc30f8ed3001d05ce3c6800e824f293c50e8a5481fb0e1c67b918880e307fc07e86ab1af201c207ec06d14d901c60388127169e0cb4193832f01fa2792093c07100da2a4c196832701fb295c3ce8a8080e3027c53691690ff21e040388a931c4a1eda038ca9300da45a43fc87810fda1e9c7ac87ef0f6e474490b8e7706760ae431c81e30a4e070c1db800f1fa6092c355830f17ee228c03886212c6503860038e2681b707a4894400f951e03840078ac6816b1a7436f8126801f02d406d800f19321aac529832d01f902d606d800f0b12183c211400f830229a40b98ac902fa003c05a82ff14a5003e39f800e8303036c186802703025a240b94181801e036c9c18125061a009cafe86a11ad247340b9cac701c3064406d800f030e05ccafe822d0d424e0c092800f1e1e03842cb837b291e29f20b9c18114d2003c06d859b0d424edcafe9383061a04ac6aa8173059602d486e90b51cbe546c1dd833308ea0cb4529418781b6166c0078337064e061c0c886a1276e0c346aa8173059602d472f83bb08e9061e00780db03221a841868186832b06c4a3f8288830f1494054941b030e4b649c0419194d20606007819502e6036c341941b1eee02d40c8832d030231020c8c0db001e506c0c88639032a02d4172859b165218ec593869d0b2254fc89f8251055a3ff484c82ab15ea1ae40ea4191832a036c0078a5323a220440c894d4832b05f406d800f28360cec0ca888f001e2384110822d044e411c99d8ac8832b065419d800f158a2ab455c801523c647020cac00f0e82036c219800e83230eec0c0c12f27563fd4a8a823a82e718dc3198b28820b180c01e40db959a036c534868f151e05f40828275070e02d452982210676063ca96860d0ef21df401e87570dde0602082cac701b607fc56640db81b62b340828387158d041606d8027001e385c919847f158e162c49784230732473470990ad0105036e566829b0ff21e0400780db0442041405a8a8f004e572c83f92331c2e3c74529800f2a5a29f41998320820b036c007822111c1036e566829b0fde1f24032800f004e036c2c18e890b4e04141bf93a31c2d036e0078acd0536036c4918c270d4a164433f81052b9a05042928e170152080c0c38947047a239a082cbc50ff21e043f78757016a2ca483f86372a5a0cb49c68b9e81b72b34344802707b6003c14d87f90f021fd437787ef0eae01940c586332402041405a91330cce18f4529809f151e4e9c19680db04f505b619f91e4820b2b3414d87ef0f920194319800f1e1e04120a9c027004104865ea833c820f11e41c64105815216942d4858106fe08f4416883681a31a9491d9419022a06ca05fc6390c76069205bc3830079005e34193e6801f041400b8241137a003c05b80d10d06404c05f8a69151e294c562833b0c6e52c2068c0d116d502de0828ac7020e003c1348bb5016d041e08380170cf6405a083c241001e02fc08281070d7617e4090817d151e29a456481e114a504865928bc1184a308c0e08b6a820f090436f800f020a09a456389d5016d003e05f8241020a0c343508249001e2ce4afe900721ea1b3c1bc9184817f090400b816d2026184c0a98f0f020e28d45b68bc5183e5944b1692b70eee02fc60441078482005c0b6901302e654544f092312afe0484319824102da005c809815302421a0c1348a8f13aa041c7d54173824218cc120816d002e404c0a98683077626f40cc8a8f0e3a29a20b6c24102a6048413480b717ea27520a9c1210482041418686a12bfa4e0c78782210232054c2868aad147a1b7c0b68173146a307c0f887e515da30220b9c237159105b65e282371785054e12482408243041456340d18b7a184c0c88bc12ca258b495b8777180a02fe2938f5925d647b205bc68302fa2a3c53493e71591005e0688acd002e009c01e8105137a2b1c5478aad176a29a404f81eb070604749cd92e4802f02dc2fc8017004e00f408289bd14a62b1c5478a69013e18dc341819503d6425434e8fcb13a902de00b8027020a09a4165809f016a02fc61b89bd14a605f45638a8f182e29a409081eb0f124aec05b8ac4817f02fc0828017016a0b2c0a98205137a066470f4153804e0084b2b825324a502fe00b82cb1daa02d60b98aca802f027c0e48105002e48cc01e83350d3a1b0401380211b8e0c0200bd1e10392041400b80b517ea081205ac027254a075c36786df016a008435a8301092e44546d0915702621d2c1c88cbf286d02d601e94eb02a63e3cb2e8482802f009c05a80bf0e52481c917801711f208040b68c648393223c0e4822d044e22e44f090e483930b6c35c90fe820b041411795f702fa041411781c9020a09b45fa83bb004e00f41348a8f14d22b14abf833b089509b60138b0484830344566410581a22b3480180d104d203f60138acd02fa) (ReplayFast.packedGroup 6 0xa6c3f787a10225066603289d924bd044e08989b1149e49c452840418ab6000423f8005006a0014020819180020f6c14d87f90f021fd43778065151633c4b1f8f4b108a0a8c22280e508e206f43cb888500b901060af80050c6e061c0078001000a010410386a501163f242c8839b2289061e284952683034f6c58f415f83fe057c0c08af900822e220c0c14f02be25cc35589cd03fe0a6c3f780650a4a1a243d087c900021b2c352818105c2572c08c81250d6212bc00784892892326a0c0c9cd0d92166c11095d91b5216942d4858106fe19fc5c1871f1c2e12a423f90a32c49057e7ff81ff05361fbc3e48065029e1b242cd815f05ba0b8411095d91b5241ac2d282070b021a9433f8181130e12a20c0c1ff00ca0a6c3f787c90d9208842d28581000241ac10383c90b520dfc90386ab0302011c0c3831f063a05c413294671c2d061e0ff86a528f9060600081ff0d92088483582070792166c6d495d9240e42d44438c5b0641057e90381ff025604940af82d902d600c40c3903105ea065c0ff815f030e0bd4092814f05b204ac903829b0fde1e8436585f503ce433c0c0800e830f0494903812b029e07fc0af82d902d600c408c829b0fde1e8436592cf001e4e54963818195160cb49ed8b1882d705ac3f141739d660b4c944416b85e254620afc12b03fe1b242cd82db044208d410b8213186641ac192820706661a9498d8b9125e2134c7b0414f8036000209fc27514b1040e8419167050d02c600d8033804e00cc9dd40a5804e040a04ec51902f246649678e8f0162095c052854311ce02745ea40a382ea097c2c2948f0c5a028c2c884de826f1a0cb34402587b60092084c4b72509035616e846d290902661a48b8c8003009c00040738036009a033c0730036035404f806702120262033c59b00cd03560358fef040a166c0698c551676044c6e880ab800e38ca039c06b14fe01cc28e847f013e006c05591e92d1e440c6d190c711e6496c66940ab8dbe0352039c1ff05361fbc3d0801b026e027a035c01b00d602ac039809f01aa0a6c3f787a1026f04dc6a989f124e226d209bca79136a49c4288912f173103569fb8b97173627f43c88ba280e702ac00d807327ee027c04c847f0afa078c09b8a8b01aa2f4209bd4510ef2027c9fb8ab7138e1e84938902b0c66306204ccaaf147e304c1618bcc80e701ac032829b0fde1fe43c08073126e02644be83372c8604dc4cb4099803611fc2be81e328a22a2c49c8099130501ce035829b0ff21e043f7801b021211fc2be81e300e627c4a288a8b1776026450140738afa440c7c081e305361fe43c087ed1eb21fbc3d0859b28a22a2c9388a0d0082282c039800f0a6e0c5c9a04073883201cc6918c011f29042614d87f90f021fb47ac87ef0f420194557810924e2281c296810f9456003a084ca292c362ee206acbbd0f22283a055c06b0b36034a035c59b0696019c7db820516762ea2033c34b061e1d1c76f401ba1e60e5c00d806b07fe46c4a8a9017001e122424d812f099602ac7db8205021e184c7c780d505b20d2c298816b0d06053c09f8a7f1676042410280671c6a56044a0413fa1e6006c03583ff2362545409780ab1f6e0e5c80b849b01aa05ac265800f027e057a0b5c34b040a408c4a18b3d1c6904fe4ee89f1126e04fc921415fa362003c295806b01563edc8d8800f0a0e1a0c87983972a2a04bc08786131f1e0b640a788050f82405c29084891eea103421a84652afe15920a7c2050c6630444c09052821f01ac0558fb700360e5c87984cb2a2a04bc8d8901709360ffc06a800f0a62043c295834b040a053c0b590ab03da394a0a7c205269638d423289431302057c4a2410f8696081453f8b3b021255fc71a4109801e265c0848dd102ce001c6ec40ab80d6545409791b10a4243cc2a793e90dbe11fc9e9406b803601ac08781ff236e46c48798f3b0155043e03591b7021e46c4007801b072e14848799317013e0164605814f145e124c0b9840d086a11942b092a90f7a2de45bb89e92cda2d0a0b9cbe704e207b44f4406b8a420e5ca54820b236e006c945806a829f29fc5b98e3b1825043e087801b1af1043e290839709860e5c10580d58a4252a40458b60815701b42b1401b815643cc00d80d384920e7a00dc01b08fe1b8487f40ab872e1484ab480ab190a57da055d1cd072e148487984bb175e57da00dca1500ea0e5c8798521176e006c29083972952043c25d401ba362405c00d83970a4210d420b8a1500ea43cc33e862b029e545200dc3970a4252a40b984c1093a006c3cd8795042a454a00dc521072e1304a548a1521e6006c0698c01009a1bf200dc67b0036099c10c80ab017203520b9d017142a012c1cb8521086a189c31294a921e619ec24e88b90856085410c9153009602ac81380d581aa301a0a7d1770486102a06ac0d5029e127426040e38cfa064a038d207229e097c13e88d9243100de28b800e800301c402f8001070e038c2d8909b0466497411588b904ea1aac30f817d02e606045728187006e27320c3c275070e08ac62983bf15e1060634486ad0fde09d41c385b12136162c34086351ffe26dc0c4954f001d05ce038805f02fa0e1c11081730d12063a0b9c07100be000407186ab0c3e0e1c2d8909b04ea3ffc5238c53006e2922071c05f000201c42c5855080c3)) (q (ReplayFast.packedGroup 6 0x5f411082750b1606144978123027e044c8ba833300ba300a035d16902fa000c02789c10a3e1a2444d8a930fde1fb43fc87691eb21d7c3c0806b15020c9ca28907f066e50340f182b901ea0af47668ad70a3618e42c88a6d0386047c315819505023f0a035c003009e270428f889b15260004355806b0d960cb452b89e7013a5734175800f156246f49e893db0232149c55e82e105ba046c113830f094232a2035c7ef02fa000c02789c100060004340801b1562024c3e1850900cf261c007404f80062a4c000818b065e01b4536829b0fde006c558817d012640aa022c01b156100961438bdb0515000e000801b000607fc14d87ef0f9201942cd86ab2466009430c804500d6013c03d809904b2097c033837f073603a420684130832109c21486d10dc203c4473894681e3003c000801b03fe0a6c3f68f590fde1ebc3d087690f9201940da844901e2160c1478b9281e3168c6c986c7038a14dc5fc40e98006000400d81ff05361fe43c087ef0f421f2403286290cfa16042d385a31b26088436382e111c2046448884b5221606d44ca961b1445019e2cd861901d24ffc033851d08fe10d2033c20517023954033854f127a3cf2074c97901d102662cd861900d627b4315862d0b020264074c0e90dc209bc20040e988fe101403a8ed081330dfc21490fb0b4d01ee2cd861900d6137c11f959500f201ecaa3828880f756542cd861900d608fc12c91c3258501ae3fe9165071603c2022c0030002006c022804f844e23846b64045800648cc0ff80011046166c35580250c320a6c3fc87810fde1f24032804501c600c46e78149009e00248a7825f040e46040bd822105b20ccc1a3949d1d12472c0ba86c900f6290c102898118a20d6c4c1404f83fe000c91980011046009402280310292038c6e786a7009e0b646bd830b0206077cac5404f800648cc0ff800110461aac032829b0fde1f24012804f00ea0284054804500620524071859b0c322644294404fa466208c02280310292064c2c086a7009e08841ef85a4809f35ec14681a3217a0c2a022c22d014e0e6c17095d31af60a3414581a3008a424c888834f1b1a05ca012c0032466000400d81ff05361fbc3d787a10d4a164433f848902820094007804f045a029c57b839b05c20a340d183bb222210dc867840d24f62aba027c003000207fc91986a50b2219fc0a0802500364cec027851d00ba3e5c01881152302209c0018591000211fc919805d00361a9433f8141004a3e5c170806b081a0884007829b0fda3d643f787a10ed21f24032809906fe3b44140862b0c7203a4319934113e21204a9340e9801e0a6c3f787af17fa071429b8d4722e102662d485a70c6606d4147910a80d718bc1408f9480bb11fc28e84171621013e0ff86a50b2219fc00186ab1c2e013c8a7948f01324602027c0030d56385c00081ff24661a942c8867f028200942a7800f09120a6c45a806a804b27ec0dc400589f6003a001c025000a04b40ff829b0fea1bbc001963f02f9000e0ff829b0ff21e043fa86ef004a0cc42ad800107b604b4002800302be013c04f817d1e960af431f863d1f9e11c40b6879710de017203ec919001d0016012833100fa003c8cd8025066201f400781ff05361fbc3d0800500062a34000801b1516122c23f801b02ee33f492d8fc916a20dfc9f782e080fb07fc0af859b029e0692012c025149501069b78b2e804b057c012812d0002006c52781ff07be061c087402580062922002c14f004a26dc01280031362001402789b4804b001414d87ef0006010401294d50a2229e4027c29b0ff21e0419b8cf1006900960028025009e1444527404f8006010414d87f1026e2bec14d87ed1eb2317ca1e92d680830a6c3f78003151614440208af12cda2c1a020c06502be10f2012c025000a057c5da8198804b003c002815f0b360694007850b0006001414d87ef0fe2057ca6a8137001e2bec14d87f90f021fb47ac87ef0ed201940b38c5f2cca4b5c83f8557232a113c14b81e503de0b5c46182548007000c012814f0775009600181ff05361fe43c087f70f8201942cd833102be0104319804f01d22764581896711864d848089163252e110c0e5802500f903a600180410c660cc4597404f808218cc0018331165e01042cd8967009e003c0ff920705361fdc3e087ef0f5e1e8403284f70a4a101c8d0852b20be11940f181f7066627bc545404f80060d0a020c1ff00ca057c92f40038082181c001404181d21b1c02081710b3607fc14d92070d4e1fbc3e49161009e0dfc1b885a904420b8416d816b0279013e903851f11a2048423d81070826013a074c15f225e07fc0b880010082481c2cd8ff527ea003c0af829b034a1fbc3fc847f1e3a53543c0879b163a0c849e883330a4e03a20b8c04102be481c0ff829b0fde0624007817107524bec0c041718082053c90381ff0312003c14d87ed1eb21fbc3d7855b0a1205c45fc8191163105c60008f1d0a3e14dc8048333063e0c740b2817104ce0994278847d081a31cc21c41a59606061c545418982f24b3c5ff96790bd60d1c09e915a8083001402086a70312595c1b89207297d06260d2800f000a0a6c3f787a102be166c34081b10a1606241d492fb12ce55b458e41b1834a156c007800502be2764a93818713a206445fe41a5a33601060a78041000a) (q (ReplayFast.packedGroup 6 0x541a0d2c0a90a4a279cae68e630062457401941a381c6048c948419983323914727818518d106660cc8189031a31ba0cccc67030e39220cac52f06760d32073d3fd16fe121a032c06501ce12f20adce571bae056c652419194de05f42fd8a6c820b04140be405383123bda00ec01d00324df402994ac831f0594007403d87ba00f20c6c3e3007906261f2803c830f0fbc01e418587ce00f20c0c46b007905fe1da803c82f7182401e417989c612a2007c4fd001d05de280800e82e71064007417189f2003a0afc41f001d04b62a2800e82471504007411382fe003a084c179001d040e252800e81fb146400740e78a2a003a071c513001d037e24f800e80470c3401140db81c632a2068c36f021101661ff8058813b02ec0f940978a123fb203dc6830f9501ce01381408043047404f400b86761de404b835a800701cc0af801b004e000c04f80af020e0274049821b0121000e0af908102be006c01e800302ce048c00595b92cae466c03d80008017057c00d803d02ce008400085ff01a2037c007850b0016036a06fc15f00e60632068c07302be1b1c36280e70206047c834818d001d0086010815e80f70dfc007850b01fa040c36385ff25a21f243ef81fd01bd01ce058815e800705f40af801b024601cc1b9803d02ce000c122800106ba036c19984b1001e142c005407380e6003c28580d10206003c285815f003600f40b38003185a00040f480db248a002c1e2807a80e7057c00d803d02ce1a440b8811301ce000c616863b000207a4039812c82e301cc18a809080e701cc0afc1070a2201da001c1230042057c0b8839908fe58e476883930822000c1ec8075080505c6010815f0c3e25ac37185af0ce5008600d80272b720e8c00d8033134200841a5814f02820ad2091c1230dc23f920b6c367007905ae6288c6f0fb2335a01fd097007d01a629580688003000456d40bf800202fa0b4c00104c10166000805880170004005416780022b7a009c001002505860008f7082bf0004512414f80021c220a0c00116a904fe000892a826f00045fd412d8002507a093c0012631048e0009316823f000460c411380022e2a087c00117a1041e00089c68207000452240fd8002276a078c00115a903a600088ac81cf00045d140e580022de206fc001141d034600089fc815f0004543409d80022b0a04cc00114b9024e0008a9881230004539407b800227a203bc001156d01b601e8f7d00ee1b9a032c499001d018e2cc81c304ba08f422e405f90d63f0a02ec79b13ea0c8202ac591055a039c123404f8b2202a40684045841a526c26c403f931200f2001c54128120da42be4001800609d40018001007e156c0228055001e0d0c42a804f01bd015602a803f0a56141c022800300020c448b484070dea0ec43f787f708ca1114199863905461ebc3e091a101ca06f48be840d012213a4276849502d21cb4031888513de213a02ac03f0f620002022c0450006000401f855b009e41d402a803d00360e640be86350b16049c7a7800e80ab00fc001804f20ea1fb47ac80450d9205f431a91ef075a0152027cec10732017a022cec9007e143c9244003807e000c8b487ef0fee1e843d787c102fa013c4e0805d001e47bc0e3804480bb000c02789c116ae0002022c0450079015652894df001d00060a7800300022a040be8055064e2a4a02ac03f0ab60eec0324001800200fc53c91690fee1f043f68f590fde1ebc3d0887300aa01b402e400180aa017413a80010652293c01f91690fee1f043f68f590fde1ebc3d0827510d201b60e3806c80031a2413a8387000200fc2ad83bb07323b04357907502fa25dc31a858b024e003a02ec275007e156c1dd89bb139a26c4035805c80ab000c0c58055139a0cac13a8a8080ab00fc2ad83bb00060154540827524922924035c63502f901560be803f0ab60eec02a80658126492202ac055239a0002030d5f3001d017692f8a3910a1015601f855b0776000c02a8ad7027e1a249564055807e000c34586011b9218d402a8ab104ea293a02ac68b0c021ab43f787af0126062c01f8001073225ac0b0800e807f000c02a8acf070e09d4110803f00ca05f452a868900062b3c0c78a90807f01545488003159e09d452a838704421a2404f80010d560c3c535833b02fa063c8ba8ea3007d015604f80010d5601ac1c38275046608ac110817d00aa0c3c92e8d1500ba01ec345860100c20cec8ba407b82fa00fe000803f239a2aca01fc27522d21fbc3fc87570f0200fc523832d19e218d415e833323d6413a01fd1690ff21e0492e8387045609d4000833b05323d6c3808cf10c7200fc09f8a4929a202bc4d8405d80d601540008387045608cc92e8d150d560c3c0be868914c22a2c02e91cd15290176a72917514ea0ccc16e831f023228440bc86b1001d0156000806b02fa0e1c115823304ea0a6c3f68f5900aa017443d8a4b14ea345431a83291516061c036c0fd001d017614d87f90f0200040be827500ba473409f90ed1505017614d87ed1eb21fd43778065281a18ecb1f8a4880ab01ac0be82750622017409182070d920a6c3fa86ef05ca45d45e5835510ea0154525405d800201ac1c3822b0466481c68a829b0fde05f413a805d14962a2c31a902b030e019c4db405d80020e1c1158233240e345414d87f50dde1fbc3d0875700ca) (ReplayFast.packedGroup 6 0x1adc0cb8063005e01ac73384d9104206dc099804b0912183c2de91e10a0a017489f8bd3081a01c44c9893521fa259c7ba8f7b27ad01c61658d9902b656049658c4502fa385431e80b280af00040248153298651ec35c80590066037c01396010d6e065c031802f059601ac73384d91042122430791e102ca015c3688505227e10342778fdd00e2366407a817d1ffe2f22038c993126a259c3ff406b899a46ba031d20700c354647e140598002012435c8f7700920b648f080590a3a08140ed405d800201240a986b7032e1ae40138f770a3a039cb2e831f09aa13343fd4059800257ec024404f845a046a024c04f0092000416e80d105b6481c30d8f830d3a164c2594049a3c20122027c2db23c216c4024c1010002009c06a843301da081201bc0010c263d42001c20521fa55fc0248041186a523452589b1000600bc00d820b23c206046358e4d1192438ca508e470746154c71e400380023ffc61a90fd20c604746a6926d06ca087c01b8bdd0d3e037c00180f52006060401393071c9a445cb0240038c6644f4001956e809330d415e863526da26dc7ff850f2c3249a410887a30a4e060400d9391009255b40308bdc80934e4415e848b1ffe337c4db4045a1460b8201cc2d9051900ce00082db0d6e19fa000c001005e00e4019805902a64aba019c001007201640b4814f059600cc18780732bfd00e6022804f00720124000801b005e01cc1488621014a3b82022c04f0072000400d8044809f000400d802f02a6053c14886211ae90126000801b005e04bc0a982dc808b009c1a5402198a21534624865f02f9004e97696472165000e293818e800305f403b8001020e024c00080030042004c01c80450d0a47e404c404586660c7c0b28001000601c434287f3013d004e0388a190ef2004c19780f706b500060008027012201740be852500e248cc70b847f1e3a1e6c02491cd009e018c03580451f16439c806406b846a3f0a022c05d00e200040be80910092149491980271c2e3c7423f879b009e48ec101802b04c6239c03583c9008a13442be406b8596053c23f809f02f205cc96f82e10afa07746cc4063804e11fc3cd8f1d2476080c2c886a5284e19244738f63166a09e41e4817902e601ac31783f5013a0f1c096857c8093009c70b847f0f363c7491985250da2020c30c809b0152018c93f8947009215c406d96228137059ca88814f0c76198c3ee8f59281a024a041c0271c2e11fc2c58399291658e449784231c2625e4041404f8d4a238402794cf02350006000809180ba02ba000c0010125022e0b98591227e18bc31c825110150006048831106960504038808b0002053c16589a680030c9c038826b0e7e000404d869502fa0ea40b7880d0ec21dc428d408b86220d2c0a083bb01161cfc787830f270250e431082911dc1022e0a7817d064e4cd47fe8251017d01c60be813f0c6600040b0873f00e2022a050c5270a560182045c22f0b1608c4a458f7f05b6285c05240718b16163c114825d1861014e0298185031a3222029c053191901b61028472809b353c6a886551a8500e6051804d230200e4ae9806d021a0144038406d80725a2c12f804d260a31dc8a7833323023e840df80a305ba0bd47c0887f1a8a2e3433f85910c32544410e4039814600e403682dc80e3460412f93051f4248cc2fa858525b62e3491d406da30248cc086885f0096022c0184039809a46048a7825f2466028c17a8039021a06c4025868702e2161201cd233009a02b40169181022a006491d8113229e0bcc0b2833304be4c147d081bf0146000c0508bd500e2104c316845708c2464401c85210a3a04dc09384eb0f66205c20d4039a46648ec19986d1086a1b8407283ab17da185c036809f008600e2072c6e10afa1d4430c8408815b097c051808b22ca311a026c0ad0146097c91980e50e9a0134045916500623e648c040e584be31b2056d14f27fa43e4b4540878212003a035c03702e610d2033ce27190655640ae874b1ab9015e0e69506805f015c879803300ae00bc5b440578d3e376c24b81310252015a017c02f00ce0ffc013406782d200be24b83c50d4e00bc098806702524a2407485f480cf4374afe402f8d4e0f1424b802f231501760bb81a5012605dc035805d015a0394051814f00ce040c03b85090d0a021c0bb40ad8146053c0338103276a01da043d3b9044227aa02ec177034a03fc18f833300ce040c03b85090d0a48cc02e8177010e47e42c585eb0a4a3ddc07886e103263f5c08f81210a6e1a4c2098203015a58e40b3837f02fe1d0a043c10f0c6a1ffc9258f59151a3c8c043816681ff019c08180770a121a14051805d02ee05940c181b32292009c1c780ff0b72059c0a78221036a0cb44f58034836b043cae08a8c830705d4919818300b906ce0ba923300ba009c4678f7e8207148c919805d26fe426c8a98169025e0e541158f0280bb017470b40b181fa017a02ec177034a02c404980a3029e0004033923302ee18dc34180770a123dec97f80910666009c23f805c80bf042408185eb240e017c19141a5865a024a0bbc0a30131057e15e8323063e0944199932e8207040c0af817681e3179caf285b88147028c90381a48147028c07e90cc81474604078852b01461ecc40b914f11460ccc31c86dc81470594745840d014506c64b68323021a)))) (q (q (ReplayFast.packedGroup 6 0x27c72686f92b0100ee01393fd054a027c2ad802727fa448c1a5943b0666153408c8e4d0ab60eec04f9509004e56040fa8a8b14c22a3404b869501be00eca5a4077804e5802039c02706964ff444b4071804e01c41a5806c80e3000404f8077004e5804a1d8e8d1b9a01c419982e7063a0c7c535901314de020c04380bd02fa5824039408785820b846bb90a302b2327a038c02728763734b00809f1e224ff40388027005247cc041ce4d0042055c6bb40718002027c0138765200600dc0be8acf15a217ec0384077804e0144002806c80e718ec79c40718c664e92037c153005101b68278f1080d70d2c8278f0480cf0004014802f003608ea00eca8b003a009c0338aaf2c5a2992033c02714ca0004545801d098a0cbc0148153013e07ac0aa8ffa80c3440c7c0401d803a0eec28580611555009e000830d005100760008067003a2ac4801802714c9019e04f801d156205f45558001151607ac197833b25ca3e143bb8ab31eb2183c8e894ed0c722abc8b9805d83024fca00ec00115161a0c02e8aaf003a0c3404f8a6503d60f7c38e406180021a7c36f80e301be048cb48405d80022a2c0f8832f00520c3402e8bf916ca02847fd405d951607c434186330e3a299202cc0df0075015e5278637156100ee293852b01fa021a01ac001049a025433e91008067042418f4029800200cc350802700c253ac309805d2bfa00a404f805700b200d4110900300c63b7c8108309003a434cab086cf05ba046402981f51c563faca48882508da031c06f800f11be00ea031c6db15610186000803300ba57f416e8125004e1a846b48a05239a3f8478794ce80bb0004019824900ba000401992af00b23c3c576839e80bb000402c8033004e1a8402e80612d12088a030c0591ef101760008249006501660008033004e00bc1ff80d280af00040198035003a015c56780292bfa0884823824915a1015e000801d00662a4401a802700520aec1ff82cb14aa4dbc1dd8c3723f1014e54a9047152500ce0298033013e1f1c9fe835103a20b6c851950e80a700a476f4051800a0d2a019c09f003a524406580bb00660d2c16d90a32876543a019c02901c2019a014c00100660924000803306661a841838305000248ac0148027003a0e7c01790d30292052cafe86cf2b22489c109921f25b24e0c06780511fc204f406d8289253a068486240298002009c35091cd2d120ffc16d938300523e22019c033209d012e0008005240e243430a91048067000416d82dd00a20ccc18e8215063e043400292070066243430a8e4a80670cccaa5831c803b000416d80330666012c00e831f063a0b74903810d042a014468a8031283649b200ec01d209e00ca025c033003a001482740499e0a3c342a98c8e8067000400e82db1cbe3b7ca78834b27fa0b74851889702010086000801d0dbe2f4c2bf401da80a0002002c001006608ec16e9287000200cc11d82dd004e0084002948501f20b02002c01d00090086019804a803b0004019823b003a3ed4024957e800b0004019823b05ba0124010801d240e009c0b6819900a6108421686df2cba46bc22a810d122e541c0688004806700040248021004e1a7ca1d803280a710b4368404b800208ec010801d0096014c778404b800208ec00e804b00a6000411d8021190d012e000823b004206140c38eea8093000400e804b29da1a7c04f91e1004e50ec0109601240e05f417e84850e1a17cc0248917185e4a92027c1f514d5012e000809f23c2009ca1d843304760354a874049804e3974a42403389b21374733806a80430004024802105c200cc0a9869f22360074a76802f004e50ec90381d70d9e012cb3a8c6d04fe424c43f82cb04b613248d783d300de0514af484368097000400e803302a61a7c024802105c2046488d94ed005e4784013943b02fa027c6cc92a50caa197c0bd815b0e5e17942e380df159e025c558404980020084170801d0066054ca768027290a00ae0ce82048043000401981530d3e446c00e94ed005e009c90382d90056013c467935500420f3c02485e503ae012c02b948506d2573a02bc03305b24784013943b03b5012e91b965d090e44840354049803a054c013960128050086000803302a61a7c88d920700560b64027801d29da4784013943b07a6445c27a94610042027a015c00100660b6400e815329da009ca1d84a3022e05d401580bd08a61184064806c8057000401981530d3e00ac88d92070032310c16c802709460074a7683d30bca162407d826b0096012402b80e70639015e000801d02a653b4013943b09460b6408b8175040a00bc8f08ff92afe05ac0be809f02f601340cd8ab08097009c6484049800200740a994ed004e50ec251811702ea01b2019c001003a53ac00082db05ba014400e80272c02481c019869d07ae4feca8b80bd21620fc2019d11b2bba57bc99b80cd1e123b1200ec027287600040139601240e01240a986b7032e0164019861b1f2601841709419005e0074099403380020164170804902a61adc0cb802f004e5804a61947b0066018c035804b2126007a025c0010092054c35b8197004e1ae402c82e1298600ccb00806300d6399c26c8821036e51ec0178133009616f48f08057290a01742bd8071013d01760008057063e0ccc01394850092054ca61947b00b20b8401980df2c02) (ReplayFast.packedGroup 6 0x9c005802901a6004c1a5904f1e29004e03383bb020a413c5418a9515a20046193805c8017036c033800b15162a441dd8027069605f4530904f14ea1a548e082d5151a038c5498d631e2a02642fd8e6d152a167c2ce8013091219da005c027002229fc59d800302fa005c0138067064e2abc1dd8a6b11222aec16a80d723921e84005401780ce2abc34283270776009c2628a6b012a0b5400b863301262b449718f3f0025004603383bb02fa07d400880e300ce00bc19394510ef20ea4558402f80ce29e2008c1f500221f94017401183ea009c0be80bf0d9e3fac06a80df001e149c00887bb0f8a3d643c08e772252514459f402f80ce0eec013834b02fa050c34281f514f60c9c11c8f85077a2afc00a8e36800705f406d80670596009c06380c307760104545804f26de01540018a8d0206122c4ba802f0cae4aa2001c06716062a2c1dd80bf000635f4ab0812b024a026473c8059091245ac1398a4a80b302a4343405580ce010454580c3018e0b2c027936f01ea009c2fd81bb0cbe041c5ee8097017e037c00186cf01b1013e549806715160eec013887b1522298434a8ed50bf606ec54a8a8d014a03541e48d5b2b02581465680df219e14ac36b404180ce0eec01380c301c21a14056863300820af4196932d25fe013a020c0670186009c07080ad0c661a141dd805b0082291c0fa81950d2a0cec7f580a1238a2f7402a80591ffd016e52a80670c661a141dd802703ea3fac9968239065e016c4e480b115c5016e0fa86330d2a0cec8e2835f001a14cc29a87790ef61ddc23787c90f421c943b18f59096a12bc02d91d1070a0e043388675092218fc32985a51f7e083c06040ad8d0a03d452b8067077618d419692ff015a4cb2070c0670776009c0618aaf03ea015a06cc9031afe42ca06ac0151fd6353406f8902818f019c01480c3004e0014069904f131e52841dd80fb00aa47e45498a75065204ea02ac0670776292c02a8a548187019c0be80270596038c037800500a203441dd904f01862b9c063805d14a9031e15e8c3923f1030e03383bb151629d452583290c6a3d7c8d440b58d0a27ac0af8509021102ce90391050fc6495a007c0a90bfa003a02acae7103500360fa800d22c500be017800500ee093c31c8a6f0b22039a017c17d005e0152056c1f516dd0156165834b14c2413c52382bd1d7900be127863914da02b40be8a6114de070c037802f0052164402a85ef01e61b442828a6514be0c9c09d40ad94de070c052809d2a7e015484c913e811f50ec5a0825f0e2e228ca4e8099018501f604780152b2a0ac4b0480c70a06470c6d180af01dd019654993ed150100a605a80288047008c0144043a3e600a201cc0ad0051006e0138050802b005406d8204802b00a400a80b31eed00560148015014a02f405782051966006c0d380388037029405e80af1966009ca488205002a481412385910be6010c00d83cd078601ba021c22d285d006e00a80a5017a02bc1028591240a5584367867f006204544134015804e005405280bd015e081409780a5017a02bc00a80ff005e13d4a0b8065040a036436780d5097a4104070801b074a0f441908043085e03c2032c065005601f203fc0af040a1b3c080405fa826003a01ac1651b5a042200ac113014a02f40578205004e03fc01a83bb0d9e078c8e680151516298434a807f209e0c7c02f81651b5901fe05281e3238e471454685270792175a00ac0a5017a00d405791cd004e0eec0f1801500af293c5328057131e425200ac0a5017a00d40578205239a044ca48921d004e03fc1dd86cf03c600541968ae7148e0c7c02f833b0449005605280bd015e473403f80150d0a02867d5833b148d005600a8633077a03d476a401595de00547fd80a1163d01fe34280f706c21de43e192fb0c6a01fc0508d808227029405e80af2922487401380ff0776078c5578685022e046c089811f014a02f40579275212a18e40a38b2c823f2cbc020933506764bfc3268ebe82370cb452a4117814a02f40578a9082272dc4575863526bd00d601380a5017a02bc089913909ae115c22980350be1044e05280bd0eaa0b2c0578113007605f40c0936e822731fc76781871da9020631a81eb14320202087d43b0695041e52c8a9501ef0af40be407f81ea2dd495d8bce807b03dc03f803c82072f74297936e820343446bf40f181ee03c429b814281ff4ff489140fb9516299453c90632a7103de7888c8f03123c3201ecf0d1e2200f478240f3816600a2078cf351942062479740ed803a288205ac0a902a5000605a800081d3326400040e785560002072c19f0001038e801800081c303cc00040db97ea0002011c0230001035625f800081a73f2c00040d1a9da0002067d41b000103268098000817f432400040bd8d760002059c6b9000102be36f8000815b1adc00040a98d3e0002052c69d0001028e3078000813b184c000409b8c2a000204cc2d900510256000900329da2b3a049cabb07922b42048c5490001020e00e8a2280e300744dd406d803a278a01dc0710106027c08c806d03ea2a2c04b803b0ab6024418f81092afd01b601d855b00da0c7c0158e4c810701c40418091807601b6013806c810700ec18e82e10106561c013943b00ee3c447678e8d1aee327c85f8dcc810f0004801953c81070b847c680750ab6)) (q (ReplayFast.packedGroup 6 0xb2c0838ebc801f004400582cb013e009c000801b27fa01cc007809d101e366412781068027009c000801300362dfc15b809d0c95004e0088017013e374403e831d0025005e00091e1101e0274aca40138c72002c1658027001208840f1807d1656336c5258a4714921a549f64011a0f20022007c02727fa01cc407815a801b009c738802d063e413c78b400b80ce002411080010016008c170400b80120884005800d02160b82005c067000203cc3688017004e002c04e81d9013e0044827834b001208848da80391ba2510c00981a924da003c0e996710032330200bc009044201d40624013800203cc36880dd01d606ac100400f80ce009c04f8011209e0d2c00482210172424c03c801f28850036013800b001208848da9107029a039406590931b0a0a3412e808d0061002e0048221236a027c013800500a24784037904f001600541e68dd10b220094a3d825d029a00c484980a70519002e0138005209e002411080010c36002c07986d12b4a109c8be400b8002028c04d9595027202142c595a5011200f2004c0670012003419d82e502fa0004005809f000a027404d8063001e00440838a590102270c19680b48023023c8a782b70e2d003e000800b000a026c0be8009001a0cec04f80f31e46411c40c8781001e0d6c0fa8f69159d003e0be8009001a0cec00085f90382002c002809b208e295c172832f0f3a2702005c0670012003419d817d0002027c005818b003a07ac19785110d0a4b947c28fab0eee3d648e886390c9e00ec00780a302c62a0a007c17d0c6600040798ad704de44fa005c09f00120b941a5800d06761a540be8001001e0044009800b049e3c8c823881300ca2a043b181e3000e0b54104400b813a0b941a58ad7150618cc19382d5013a027c19d869500162ecc1768abf026a39b401c8099288601d48518f8d07f244ec242400b81e61d8400594b28027019c00091e100de186c1e6801513be374402483cf21a90046033833b0d2a01c4a5389b513820b5431990471386027405b92f50115003e00482e50696003419d817d0002028c00794a713862e3c736822f058d003e00080f31eed0036004817d000203cc0068f77136d00360338a8b0a220034002809d01362a54549805300f60ccc8a78ec8801b019c5458511013e1a1434a82e5007250c453a834b06560b5400686cd20aa38745af86f30a4e2a3417680df026a136a006c6330c6a2a4c525822f1cd900260338009077600342888027019e26ca006c067001900260338009001b009c532400982fa0024342802714c2291c19691f9057a27ac8274009800203cc004800b8a0a1b42004c17d0002009c0048a6d013608bc0028051209e39b2004c02714c20024193832f14be1e744d9400980ce29942fc807b1f4a29bc04e80b6800729bc19d8a948003027c013800127fa010c0018119000200a40168c4e80030004001800b023a26dc004831d063e00040058003023200cc00680d101a6005c546400d804e29840ba82e1042a0594548804b006a1ea47fc81e3151a2fc405f400980ce0004001800b023a009c4db8a6114ea413c34a800d02ca39c400883bb152200249e08a8d01fa037c6de8157238a149c0074011804e004a006c001004e298416a800300160034008801381a236546de401180ce04744db811907762a440048a8d002203f406f805e80230b54295806902ae3f6a006c0030016047400089b7004e298408c813500223f6c0d7851f01fa14ac5484001804e004c738802d063e413c001800b023a05f40068027002639c4016831f026a04648218027136626d434a82d505da1bcc3b188190ef63c8ca2889c300025602016c027021d004e00680030232313c0018027023247840148013209e0b8418e8047010d00a601393fd0089004e055800d801a000c08c91f0801b019c008817d001a0af415c8015004e000c08c91410caa197c01d80f9002600a419d8a4723260642009d233004e2dfc2738ca502b2004a014c0111332000a008c0270021003600680291f1a000c013801108ed00a6a948002802301fc05f81ce801b32cc06780608017019c00181190016464c545802702fa29944c78ab106760034002807705c250ec1108063019200dc008400d80ce18cc5458a6506760d2c53c800d06720ff455580d1077500360ae8007191d002e03380270006046416594e300160344000800d08ee01d401491f1227500a60338a8b215e01b40418b8f01d9003603380af004e13fc28f80708017019ca7182cb1516009c0018119155e07d4014800d014a02a4170802d0016073c23b400b80ce2abc01380030232313c005943b135d00b67c68e1e801b00a40018119001a01d48e780bc8053019c038400d80ce538c1658a8b155e07d41dd800d004e000c08c80292876312410280ff0166015a014c06729c60b2c01389af06963af2006c0671516009c014800500a2478406989af18f63afc1dd8aaf030e003200bc0a5152a0c7c019824f02ca142433740139b5619546eb400b800604646278bab022231540a881ad269600b4217803e801341c40ab91c68007000c0be800b004e097c004914f0f3a1c5c636809922060adc02680db2b0100460338a8b155e29940ca8aaa8017019c0be8003004e0d2c005802901a60eec00980e9209e3c540bd8acf15260044540401382fa) (q (ReplayFast.packedGroup 3 0x39c418f904f00160b2c04f800101e600e400280091d7a538c006809d01460244af480b700d50036001802d004e39c418f904f00160b2c75e809f000a00243a580cd0196192c083824f001900266478eb11c65001600180270012088486882e08007019c04f80270012088400080f30022003c199904f000a481c18f8023013a0434001824f0026005444b81cd033a00ac05d950703450056033831f021a0004002809d004600e40cb831d240e01dc0ad81fb2c12546406f80cd027a541a009c0670046001401c95a707f241bc40780210909003e04f80010026003c00b8015013a47846e840178026003c78b824f0016) (ReplayFast.packedGroup 1 0x2fa009c04f800b0596000c738802d063e413c0008075000e4074a7f8ca7035a386c16389b68003019c0138003005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32539 : (runProg 6 (evenMask 217) (s32539,get4 s32539 0) p32539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h89 h90 h94 h96 h102 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32539 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4981 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1865 u108 108),(R Z5776 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2671,Z7370,Z2671,Z2671⟩⟩,⟨⟨Z194,(R (R Z4143 u20 20) u84 84),Z194,Z194⟩,⟨Z1108,(R (R Z5109 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u102 Z2069 102),Z6837,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4459 u96 96) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R Z5237 u96 96),Z1387,Z1387⟩,⟨(R Z2346 u125 125),(R Z6995 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7768 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R Z4833 u76 76) u96 96),Z646,Z646⟩,⟨Z1720,(R Z5513 u96 96),Z1720,Z1720⟩,⟨Z2507,Z7173,Z2507,Z2507⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5016,Z864,Z864⟩,⟨(R u102 Z1951 102),Z5821,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7441,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1148 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R (R Z6878 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z7657,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z462,(R Z4639 u120 120),Z462,Z462⟩,⟨(R (R Z1497 u94 94) u125 125),Z5283,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7028,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3428,(R (R Z7808 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z683,(R Z4883 u76 76),Z683,Z683⟩,⟨Z1754,(R Z5574 u120 120),Z1754,Z1754⟩,⟨Z2579,(R (R Z7211 u44 44) u108 108),Z2579,Z2579⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z954,Z5042,Z954,Z954⟩,⟨(R u7 Z1984 7),(R (R Z6637 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2842 63),Z7466,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4231,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1202,Z1202⟩,⟨(R Z2187 u122 122),Z6927,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7705,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z512,(R Z4744 u76 76),Z512,Z512⟩,⟨(R u63 Z1566 63),(R Z5428 u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2428,(R (R Z7064 u44 44) u108 108),Z2428,Z2428⟩,Z3471⟩,⟨⟨(R u7 Z716 7),(R (R Z4915 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1793,(R Z5626 u96 96),Z1793,Z1793⟩,⟨Z2623,Z7265,Z2623,Z2623⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1060,Z1060⟩,⟨(R u71 Z2022 71),Z6782,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2899 u64 64),(R (R Z7508 u44 44) u108 108),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4369 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R Z5190 u20 20) u84 84) u120 120),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2241,Z6965,Z2241,Z2241⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7739 u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5451 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7139,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3574⟩,⟨⟨Z754,Z4954,Z754,Z754⟩,⟨Z1822,Z5680,Z1822,Z1822⟩,⟨Z2652,Z7313,Z2652,Z2652⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4985 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1869 u108 108),(R Z5793 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2678,Z7389,Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4151 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5115 u20 20) u84 84) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2083,(R Z6843 u28 28),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7613,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4578 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1391 u89 89),(R Z5245 u96 96),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u62 Z2354 62),Z7003,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,Z7776,Z3380,Z3380⟩⟩,⟨⟨Z651,(R Z4840 u76 76),Z651,Z651⟩,⟨(R Z1735 u38 38),(R (R Z5518 u96 96) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2535 121),Z7181,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3975 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z5022,Z897,Z897⟩,⟨(R u102 Z1957 102),(R Z5840 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7446 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4182 u20 20) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1163 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,Z6894,Z2131,Z2131⟩,⟨(R Z3069 u127 127),Z7671,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4683 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),(R Z5289 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2402,(R (R Z7032 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3443,Z7822,Z3443,Z3443⟩⟩,⟨⟨Z691,(R (R Z4891 u76 76) u120 120),Z691,Z691⟩,⟨Z1758,(R Z5591 u96 96),Z1758,Z1758⟩,⟨Z2586,Z7243,Z2586,Z2586⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4038 u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5059 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z6737,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2864 117),Z7472,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4316,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5167 u20 20) u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2210 u44 44),Z6934,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z3192 62),(R (R Z7714 u44 44) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z535,(R Z4749 u76 76),Z535,Z535⟩,⟨Z1591,(R Z5434 u96 96),Z1591,Z1591⟩,⟨Z2434,Z7076,Z2434,Z2434⟩,Z3501⟩,⟨⟨(R u7 Z723 7),Z4922,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1799,(R Z5633 u96 96),Z1799,Z1799⟩,⟨Z2634,Z7275,Z2634,Z2634⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4124 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R Z5094 u20 20) u84 84),Z1070,Z1070⟩,⟨Z2036,Z6788,Z2036,Z2036⟩,⟨(R u57 Z2937 57),Z7520,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4387,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1362 u28 28),Z5214,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2316 u61 61),Z6973,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3326,(R Z7746 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R Z4781 u76 76) u120 120),Z620,Z620⟩,⟨(R u1 Z1672 1),Z5479,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7147,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3591⟩,⟨⟨Z768,Z4964,Z768,Z768⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨Z2658,(R Z7333 u28 28),Z2658,Z2658⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4992,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1899 102),(R Z5799 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2695,Z7408,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4161 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z6853,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7628 u44 44) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5251,Z1447,Z1447⟩,⟨(R u62 Z2367 62),Z7016,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,(R (R Z7787 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4846 u76 76) u120 120),Z657,Z657⟩,⟨(R u102 Z1743 102),Z5543,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7193,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,Z5029,Z909,Z909⟩,⟨(R u102 Z1965 102),(R Z5866 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7456,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2160 u44 44),Z6911,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7689 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4722 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),(R Z5418 u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2408,Z7036,Z2408,Z2408⟩,⟨Z3449,(R (R Z7828 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4904 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1770,(R Z5596 u96 96),Z1770,Z1770⟩,⟨Z2602,Z7247,Z2602,Z2602⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4050 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5064 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6746,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2882,Z7482,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z333 71),Z4334,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5173 u20 20) u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2228,Z6941,Z2228,Z2228⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z7724,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5438 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2449,Z7081,Z2449,Z2449⟩,Z3519⟩,⟨⟨(R u71 Z739 71),Z4927,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1813,(R (R Z5650 u96 96) u120 120),Z1813,Z1813⟩,⟨Z2643,Z7286,Z2643,Z2643⟩,Z3784⟩⟩,⟨⟨⟨Z163,(R (R Z4135 u20 20) u84 84),Z163,Z163⟩,⟨Z1082,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1082,Z1082⟩,⟨(R Z2052 u38 38),(R (R Z6802 u44 44) u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2945 57),Z7547,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4431 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R Z5222 u96 96),Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z6980,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,(R Z7752 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z628,(R (R Z4810 u76 76) u120 120),Z628,Z628⟩,⟨(R u65 Z1695 65),(R Z5491 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2490,(R (R Z7154 u44 44) u108 108),Z2490,Z2490⟩,Z3596⟩,⟨⟨Z774,Z4970,Z774,Z774⟩,⟨Z1845,Z5700,Z1845,Z1845⟩,⟨Z2662,Z7346,Z2662,Z2662⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5814 u120 120),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7431,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4167 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z7641,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4610 u120 120),Z440,Z440⟩,⟨(R Z1471 u61 61),Z5268,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2384 126),Z7021,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,Z7794,Z3422,Z3422⟩⟩,⟨⟨Z676,(R Z4869 u76 76),Z676,Z676⟩,⟨(R u102 Z1750 102),(R Z5556 u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7199,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3991 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5036,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6497,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2825,Z7461,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4218,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5157 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2180,(R Z6922 u28 28),Z2180,Z2180⟩,⟨Z3115,Z7698,Z3115,Z3115⟩⟩,⟨⟨Z497,(R (R Z4738 u76 76) u96 96),Z497,Z497⟩,⟨Z1559,Z5423,Z1559,Z1559⟩,⟨(R u63 Z2415 63),(R (R Z7049 u44 44) u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3456,(R (R Z7845 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4909 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5618 u96 96),Z1788,Z1788⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7255 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4063,Z88,Z88⟩,⟨(R u117 Z1053 117),(R (R Z5068 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2016 71),Z6757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2890,Z7486,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2237 u108 108),Z6945,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7730,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R (R (R Z4760 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨(R (R Z1628 u28 28) u64 64),Z5446,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2453 u127 127),Z7122,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3531⟩,⟨⟨(R u71 Z746 71),(R Z4934 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,(R Z5669 u120 120),Z1817,Z1817⟩,⟨Z2647,Z7298,Z2647,Z2647⟩,Z3824⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4139 u20 20) u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1100,(R (R Z5105 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u102 Z2057 102),(R Z6829 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2955 121),(R (R Z7562 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4440 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,Z5230,Z1376,Z1376⟩,⟨Z2339,(R (R Z6988 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3352,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z635,(R (R Z4829 u76 76) u96 96),Z635,Z635⟩,⟨(R u65 Z1703 65),(R Z5506 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u108 108),Z7165,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3615⟩,⟨⟨Z779,Z4974,Z779,Z779⟩,⟨Z1854,(R Z5758 u120 120),Z1854,Z1854⟩,⟨Z2666,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2666,Z2666⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u76 76),(R Z4982 u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1866 u108 108),Z5777,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2672,Z7377,Z2672,Z2672⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5110 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u102 Z2071 102),(R Z6839 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7595 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4462 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u89 89),(R Z5241 u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2347 u125 125),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨Z647,(R (R (R Z4835 u76 76) u96 96) u120 120),Z647,Z647⟩,⟨Z1726,(R Z5514 u96 96),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z7176,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3963 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5018 u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 Z1952 102),Z5823,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2758 117),Z7442,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z290,(R (R (R Z4178 u20 20) u84 84) u120 120),Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R (R Z6879 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7667,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4640 u120 120),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5285,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7029,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3430,(R (R Z7812 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z685,(R Z4884 u76 76),Z685,Z685⟩,⟨(R u102 Z1755 102),(R Z5584 u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2581,(R Z7217 u28 28),Z2581,Z2581⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4023 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z5044 u120 120),Z958,Z958⟩,⟨(R u7 Z1986 7),(R (R Z6673 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2843 63),Z7468,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4241 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),(R (R Z5163 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6928 u44 44) u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7708 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z514,(R Z4745 u76 76),Z514,Z514⟩,⟨(R u63 Z1571 63),Z5429,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2429,Z7071,Z2429,Z2429⟩,Z3489⟩,⟨⟨(R u7 Z719 7),(R (R Z4916 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,(R Z5627 u96 96),Z1794,Z1794⟩,⟨Z2629,(R (R Z7268 u44 44) u108 108),Z2629,Z2629⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z5090 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2023 71),(R Z6783 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2900 u64 64),Z7510,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4371 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5208,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2295,Z6968,Z2295,Z2295⟩,⟨Z3318,(R Z7740 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7141 u44 44) u108 108),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3575⟩,⟨⟨Z758,Z4956,Z758,Z758⟩,⟨Z1824,Z5682,Z1824,Z1824⟩,⟨Z2655,Z7320,Z2655,Z2655⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4986 u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1870 u108 108),Z5794,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2680,(R (R Z7392 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4154 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5117 u20 20) u84 84) u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R (R Z7614 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4579 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u89 89),Z5248,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2358 62),Z7004,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z4842 u76 76),Z652,Z652⟩,⟨(R u102 Z1739 102),(R Z5519 u96 96),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7184 u44 44) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z899 90),Z5023,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u102 Z1959 102),(R Z5854 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4183 u20 20) u84 84),Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R Z5148 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R (R Z6897 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3071,(R (R Z7674 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z483 90),Z4688,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),Z5290,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2404 63),(R (R Z7033 u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3445,(R (R Z7823 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z693,(R Z4892 u76 76),Z693,Z693⟩,⟨Z1762,(R Z5592 u96 96),Z1762,Z1762⟩,⟨Z2589,(R (R Z7244 u44 44) u108 108),Z2589,Z2589⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4039 u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5060 u20 20) u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7475 u44 44) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4319 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z5169 u20 20) u84 84) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2212 u44 44),Z6937,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3193 62),Z7715,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z538,(R (R (R Z4751 u20 20) u76 76) u84 84),Z538,Z538⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5435 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2438,Z7077,Z2438,Z2438⟩,Z3503⟩,⟨⟨(R u7 Z725 7),Z4923,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1802,(R (R Z5635 u96 96) u120 120),Z1802,Z1802⟩,⟨Z2635,(R (R Z7279 u44 44) u108 108),Z2635,Z2635⟩,Z3778⟩⟩,⟨⟨⟨Z156,(R (R Z4130 u20 20) u84 84),Z156,Z156⟩,⟨Z1076,(R (R Z5095 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2047,(R (R Z6789 u44 44) u108 108),Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z7532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4391,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z5215,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u61 61),Z6976,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3328,(R Z7749 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z621,(R Z4799 u76 76),Z621,Z621⟩,⟨(R u65 Z1689 65),Z5482,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,(R (R Z7148 u44 44) u108 108),Z2482,Z2482⟩,Z3593⟩,⟨⟨Z770,(R Z4966 u96 96),Z770,Z770⟩,⟨Z1831,(R Z5695 u120 120),Z1831,Z1831⟩,⟨Z2659,Z7334,Z2659,Z2659⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4994,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5800,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2700,(R Z7413 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z247,(R (R Z4162 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6854,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7634,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z5252,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z7017,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R (R Z7791 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4862 u76 76),Z663,Z663⟩,⟨(R u102 Z1744 102),Z5546,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2547 121),Z7195,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3983 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z910 90),Z5030,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u102 Z1968 102),(R (R Z6013 u44 44) u108 108),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 Z2783 62),(R (R Z7457 u44 44) u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4203 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5152 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,(R (R Z6913 u44 44) u108 108),Z2161,Z2161⟩,⟨Z3102,(R Z7692 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R u63 Z2409 63),Z7042,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3451,(R (R Z7838 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4906 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1771,(R Z5608 u96 96),Z1771,Z1771⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7248 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4051 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z5065 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6751,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,(R (R Z7483 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨Z334,Z4335,Z334,Z334⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2230,(R (R Z6942 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u63 Z3230 63),(R (R Z7727 u44 44) u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1605 u127 127),(R (R Z5440 u96 96) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2450 u127 127),(R (R Z7103 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3521⟩,⟨⟨(R u71 Z740 71),Z4929,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z5664,Z1814,Z1814⟩,⟨Z2644,(R (R Z7287 u44 44) u108 108),Z2644,Z2644⟩,Z3787⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4136 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1087,(R (R Z5100 u20 20) u84 84),Z1087,Z1087⟩,⟨(R Z2053 u38 38),(R Z6808 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2946 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4434 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,Z5225,Z1373,Z1373⟩,⟨Z2325,Z6981,Z2325,Z2325⟩,⟨Z3339,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z629,(R (R Z4813 u76 76) u96 96),Z629,Z629⟩,⟨(R u65 Z1698 65),Z5492,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z7155,Z2495,Z2495⟩,Z3611⟩,⟨⟨Z775,Z4971,Z775,Z775⟩,⟨Z1847,(R Z5705 u120 120),Z1847,Z1847⟩,⟨Z2663,(R (R Z7349 u44 44) u108 108),Z2663,Z2663⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3895 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4999 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1909 117),Z5817,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7435,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4168 u20 20) u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1143 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6867,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z444,(R Z4611 u120 120),Z444,Z444⟩,⟨Z1487,Z5269,Z1487,Z1487⟩,⟨(R u126 Z2386 126),(R (R Z7023 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,Z7798,Z3424,Z3424⟩⟩,⟨⟨Z677,(R Z4876 u76 76),Z677,Z677⟩,⟨(R u102 Z1751 102),Z5557,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2560,Z7200,Z2560,Z2560⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3995 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5037,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R (R Z6553 u28 28) u44 44) u108 108),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2830 63),Z7463,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4219,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,(R (R Z5158 u20 20) u84 84),Z1191,Z1191⟩,⟨(R (R Z2183 u108 108) u122 122),Z6923,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7699,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z499,(R Z4739 u76 76),Z499,Z499⟩,⟨(R u63 Z1560 63),Z5424,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2418 63),Z7051,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3458,Z7846,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4911 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,(R (R Z5622 u96 96) u120 120),Z1789,Z1789⟩,⟨(R (R Z2612 u118 118) u122 122),Z7260,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z6759,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2891,Z7488,Z2891,Z2891⟩⟩,⟨⟨(R u7 Z338 7),(R Z4357 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5181 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2238 u108 108),Z6950,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7734 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R (R (R Z4761 u20 20) u76 76) u84 84),Z551,Z551⟩,⟨(R (R Z1629 u28 28) u64 64),Z5447,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2454,(R (R Z7124 u44 44) u108 108),Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u71 Z748 71),Z4935,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨Z2648,Z7300,Z2648,Z2648⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4140 u20 20) u84 84) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1102,(R (R Z5106 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u102 Z2058 102),Z6830,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2956 121),(R Z7588 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4443 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1377,(R Z5232 u120 120),Z1377,Z1377⟩,⟨(R Z2342 u125 125),Z6989,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z637,(R (R Z4830 u76 76) u96 96),Z637,Z637⟩,⟨(R u65 Z1704 65),(R Z5509 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u108 108),(R (R Z7167 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3616⟩,⟨⟨Z780,(R Z4976 u120 120),Z780,Z780⟩,⟨Z1857,Z5759,Z1857,Z1857⟩,⟨Z2667,(R Z7360 u28 28),Z2667,Z2667⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4983 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1867,Z5790,Z1867,Z1867⟩,⟨Z2674,Z7378,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4149 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2074,(R Z6840 u28 28),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7601 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4566,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u89 89),(R Z5242 u96 96),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2348,(R Z6999 u28 28),Z2348,Z2348⟩,⟨Z3376,(R (R Z7772 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z649,(R (R Z4836 u76 76) u96 96),Z649,Z649⟩,⟨Z1732,(R Z5515 u96 96),Z1732,Z1732⟩,⟨(R u57 Z2515 57),Z7177,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z5019,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1954 102),(R Z5825 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2761 117),Z7443,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1158 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7668,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4663 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5286,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7030,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3434,(R (R Z7813 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z687,(R (R Z4886 u76 76) u120 120),Z687,Z687⟩,⟨(R u102 Z1756 102),(R Z5588 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2582,(R (R Z7223 u44 44) u108 108),Z2582,Z2582⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R Z5054 u120 120),Z961,Z961⟩,⟨(R u7 Z1987 7),Z6716,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u53 53),Z7469,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4243 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R (R Z5165 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,Z6929,Z2189,Z2189⟩,⟨(R u62 Z3189 62),Z7712,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z515,(R Z4746 u76 76),Z515,Z515⟩,⟨Z1574,(R Z5431 u96 96),Z1574,Z1574⟩,⟨Z2431,Z7073,Z2431,Z2431⟩,Z3498⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1796,(R (R Z5629 u96 96) u120 120),Z1796,Z1796⟩,⟨Z2632,Z7273,Z2632,Z2632⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4122 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z5092 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,Z6785,Z2030,Z2030⟩,⟨(R Z2902 u64 64),Z7513,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4383,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5209 u96 96),Z1341,Z1341⟩,⟨Z2299,Z6971,Z2299,Z2299⟩,⟨Z3319,(R Z7743 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4771 u76 76) u96 96),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5470 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),Z7142,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3579⟩,⟨⟨Z761,Z4960,Z761,Z761⟩,⟨Z1825,(R Z5684 u120 120),Z1825,Z1825⟩,⟨Z2656,Z7325,Z2656,Z2656⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4988 u96 96) u120 120),Z811,Z811⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨Z2683,Z7396,Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4159 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5118 u20 20) u84 84) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z6846 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R (R Z7623 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),Z5249,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2360 62),(R (R Z7005 u44 44) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R (R Z7778 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z4843 u76 76),Z653,Z653⟩,⟨Z1740,Z5522,Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z7191,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z907 90),(R Z5026 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1961 102),Z5855,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7451 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4184 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u44 44),(R Z6907 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7683 u44 44) u108 108),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z484,(R Z4698 u120 120),Z484,Z484⟩,⟨(R u62 Z1515 62),Z5292,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2406,Z7034,Z2406,Z2406⟩,⟨Z3446,Z7825,Z3446,Z3446⟩⟩,⟨⟨(R Z699 u94 94),(R Z4896 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1765,(R Z5593 u96 96),Z1765,Z1765⟩,⟨Z2590,Z7245,Z2590,Z2590⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R Z5061 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2879,(R (R Z7479 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u71 Z331 71),Z4324,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5170 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2213 u44 44),Z6939,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7719 u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5436 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2440,(R (R Z7078 u44 44) u108 108),Z2440,Z2440⟩,Z3505⟩,⟨⟨(R u71 Z733 71),(R Z4924 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,(R Z5636 u96 96),Z1805,Z1805⟩,⟨Z2640,(R (R Z7283 u44 44) u108 108),Z2640,Z2640⟩,Z3780⟩⟩,⟨⟨⟨Z159,(R (R Z4131 u20 20) u84 84),Z159,Z159⟩,⟨Z1077,(R (R Z5096 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2048,Z6790,Z2048,Z2048⟩,⟨(R u57 Z2940 57),(R (R Z7535 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4399,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5217,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u61 61),(R (R Z6978 u44 44) u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3333,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z625,(R (R Z4800 u76 76) u96 96),Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z5485 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z7152,Z2488,Z2488⟩,Z3594⟩,⟨⟨Z771,Z4967,Z771,Z771⟩,⟨Z1834,Z5696,Z1834,Z1834⟩,⟨Z2660,(R (R Z7339 u44 44) u108 108),Z2660,Z2660⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4995,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1902 102),(R Z5804 u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2706,(R (R Z7419 u44 44) u108 108),Z2706,Z2706⟩⟩,⟨⟨Z268,(R (R Z4163 u20 20) u84 84),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R (R Z6859 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7636,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4599,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u61 61),Z5253,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2380 126),(R (R Z7018 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R (R Z7792 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z673,(R (R Z4865 u76 76) u120 120),Z673,Z673⟩,⟨Z1746,(R Z5548 u120 120),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z7197,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3984 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z5033 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z6333 u44 44) u108 108),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u62 Z2787 62),Z7458,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4214,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u44 44),Z6916,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3104,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨Z493,(R Z4734 u76 76),Z493,Z493⟩,⟨Z1554,Z5421,Z1554,Z1554⟩,⟨(R u63 Z2411 63),Z7047,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3452,(R (R Z7843 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4907 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,(R Z5609 u96 96),Z1773,Z1773⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7249 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4052 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R (R Z5066 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,(R (R Z7484 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z335 7),Z4339,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R Z5176 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6943,Z2233,Z2233⟩,⟨(R u63 Z3231 63),(R (R Z7728 u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z545,(R (R (R Z4758 u20 20) u76 76) u84 84),Z545,Z545⟩,⟨Z1608,(R Z5441 u96 96),Z1608,Z1608⟩,⟨(R Z2451 u127 127),Z7107,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3524⟩,⟨⟨(R u71 Z742 71),Z4930,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1815,Z5665,Z1815,Z1815⟩,⟨Z2645,(R (R Z7288 u44 44) u108 108),Z2645,Z2645⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4137 u20 20) u84 84) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,(R (R (R Z5102 u20 20) u84 84) u96 96),Z1088,Z1088⟩,⟨Z2055,(R (R Z6814 u44 44) u108 108),Z2055,Z2055⟩,⟨(R u57 Z2947 57),(R (R Z7557 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4435 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,Z5227,Z1374,Z1374⟩,⟨Z2334,Z6983,Z2334,Z2334⟩,⟨Z3341,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z631,(R Z4814 u76 76),Z631,Z631⟩,⟨(R u65 Z1700 65),(R Z5496 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2500,(R (R Z7159 u44 44) u108 108),Z2500,Z2500⟩,Z3613⟩,⟨⟨Z777,Z4972,Z777,Z777⟩,⟨Z1848,Z5753,Z1848,Z1848⟩,⟨Z2664,Z7350,Z2664,Z2664⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3923 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1911 117),Z5818,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2716 u84 84),Z7439,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z287,(R (R Z4170 u20 20) u84 84),Z287,Z287⟩,⟨(R u7 Z1145 7),(R (R Z5129 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z7650 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z453,Z4614,Z453,Z453⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5274 u120 120),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z7026,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3425,(R (R Z7799 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z679,(R Z4877 u76 76),Z679,Z679⟩,⟨Z1752,Z5560,Z1752,Z1752⟩,⟨Z2564,Z7201,Z2564,Z2564⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3999 u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z5039 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6557 u28 28),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u63 Z2833 63),(R (R Z7464 u44 44) u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,(R (R Z5159 u20 20) u84 84),Z1197,Z1197⟩,⟨(R (R Z2185 u108 108) u122 122),Z6925,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3119 u122 122),(R (R Z7701 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z500,(R Z4742 u76 76),Z500,Z500⟩,⟨(R u63 Z1562 63),Z5425,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2420 63),Z7059,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3469,(R (R Z7849 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4913 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R Z5623 u96 96),Z1791,Z1791⟩,⟨Z2613,(R (R Z7261 u44 44) u108 108),Z2613,Z2613⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5071 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),(R (R Z6760 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2894,Z7503,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z339 7),(R Z4359 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5184 u20 20) u84 84) u120 120),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2239 u108 108),(R (R Z6955 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7736 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4762 u20 20) u76 76) u84 84),Z557,Z557⟩,⟨(R Z1630 u64 64),Z5448,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2458,(R Z7128 u28 28),Z2458,Z2458⟩,Z3550⟩,⟨⟨(R u71 Z749 71),Z4952,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z5672,Z1819,Z1819⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4141 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1103,(R (R Z5107 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2061,Z6832,Z2061,Z2061⟩,⟨(R u121 Z2961 121),(R Z7590 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,(R Z4450 u96 96),Z386,Z386⟩,⟨Z1384,Z5233,Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z6990,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z641,(R (R Z4831 u76 76) u96 96),Z641,Z641⟩,⟨Z1706,(R Z5511 u96 96),Z1706,Z1706⟩,⟨(R Z2505 u108 108),(R (R Z7168 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3617⟩,⟨⟨Z788,Z4977,Z788,Z788⟩,⟨Z1860,(R Z5765 u120 120),Z1860,Z1860⟩,⟨Z2668,Z7364,Z2668,Z2668⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R Z4984 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1868 u108 108),Z5791,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2677,(R (R Z7388 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4150 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5113 u20 20) u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2081 u120 120),(R Z6841 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,(R (R Z7608 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),Z4570,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1390 u89 89),(R (R Z5244 u96 96) u120 120),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u62 Z2351 62),Z7002,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,Z7773,Z3378,Z3378⟩⟩,⟨⟨Z650,(R Z4839 u76 76),Z650,Z650⟩,⟨(R Z1734 u38 38),(R Z5516 u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2516 57),Z7179,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3974 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z895 90),Z5021,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1955 102),(R Z5829 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2764 117),(R Z7444 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6892,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),(R (R Z7669 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z473,Z4674,Z473,Z473⟩,⟨(R u62 Z1504 62),Z5287,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,(R (R Z7031 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3437,(R (R Z7819 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z689,(R Z4887 u76 76),Z689,Z689⟩,⟨(R u102 Z1757 102),(R Z5590 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2584,Z7239,Z2584,Z2584⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R Z5058 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z6727 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2863 117),(R (R Z7470 u44 44) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4315,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1206,(R (R Z5166 u20 20) u84 84),Z1206,Z1206⟩,⟨Z2207,Z6931,Z2207,Z2207⟩,⟨(R u62 Z3191 62),Z7713,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,(R (R Z4748 u76 76) u120 120),Z519,Z519⟩,⟨Z1590,(R Z5433 u96 96),Z1590,Z1590⟩,⟨Z2432,Z7075,Z2432,Z2432⟩,Z3500⟩,⟨⟨(R u7 Z722 7),(R (R Z4919 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,(R Z5632 u96 96),Z1797,Z1797⟩,⟨Z2633,(R (R Z7274 u44 44) u108 108),Z2633,Z2633⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4123 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z5093 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2035,Z6786,Z2035,Z2035⟩,⟨(R Z2904 u64 64),(R (R Z7518 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4386,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z5210,Z1358,Z1358⟩,⟨Z2310,(R Z6972 u28 28),Z2310,Z2310⟩,⟨Z3321,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4778 u76 76),Z609,Z609⟩,⟨(R u1 Z1666 1),Z5475,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7143,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3589⟩,⟨⟨Z764,(R Z4963 u120 120),Z764,Z764⟩,⟨Z1828,Z5691,Z1828,Z1828⟩,⟨Z2657,Z7332,Z2657,Z2657⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4989 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z5797,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2694,(R (R Z7407 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R (R Z6852 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R (R Z7627 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4591,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5250,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2364 62),Z7006,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,Z7779,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4844 u76 76),Z654,Z654⟩,⟨Z1741,Z5530,Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z7192 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z908 90),Z5027,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1963 102),(R Z5860 u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7455,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4195,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u44 44),Z6908,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7688 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),Z4702,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1516 62),(R Z5295 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2407 63),Z7035,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3447,(R (R Z7827 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4901 u76 76) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1768,(R (R Z5595 u96 96) u120 120),Z1768,Z1768⟩,⟨Z2596,Z7246,Z2596,Z2596⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4049 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z5063 u20 20) u84 84),Z969,Z969⟩,⟨(R u7 Z1997 7),(R (R Z6744 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2881,Z7481,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z332 71),Z4330,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5172 u20 20) u84 84),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2226,Z6940,Z2226,Z2226⟩,⟨(R u126 Z3202 126),(R (R Z7723 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5437 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2448 u127 127),Z7080,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3517⟩,⟨⟨(R u71 Z736 71),Z4925,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1808,(R (R Z5640 u96 96) u120 120),Z1808,Z1808⟩,⟨Z2642,Z7285,Z2642,Z2642⟩,Z3782⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4133 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,(R (R Z5097 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2050,Z6791,Z2050,Z2050⟩,⟨(R u57 Z2941 57),Z7536,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4411 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),(R Z5219 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2320 u61 61),Z6979,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3335,(R Z7751 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z626,(R Z4801 u76 76),Z626,Z626⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z7153,Z2489,Z2489⟩,Z3595⟩,⟨⟨Z772,Z4969,Z772,Z772⟩,⟨Z1837,(R Z5699 u120 120),Z1837,Z1837⟩,⟨Z2661,(R Z7343 u28 28),Z2661,Z2661⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4996,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5809,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R Z2713 u120 120),Z7423,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4166 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z6861,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R (R Z7639 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4602,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1470 u61 61),(R Z5255 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7019,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3413,(R (R Z7793 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z675,(R Z4868 u76 76),Z675,Z675⟩,⟨(R u102 Z1749 102),Z5549,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7198 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3990 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5034,Z917,Z917⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6493 u28 28),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u62 Z2790 62),Z7459,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4215,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5155 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6920,Z2171,Z2171⟩,⟨Z3106,(R Z7695 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z496,(R Z4737 u76 76),Z496,Z496⟩,⟨(R u63 Z1557 63),Z5422,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2413 63),Z7048,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3454,(R (R Z7844 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z705,(R (R (R Z4908 u20 20) u84 84) u96 96),Z705,Z705⟩,⟨Z1787,(R Z5617 u96 96),Z1787,Z1787⟩,⟨(R Z2610 u122 122),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3754⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,⟨Z1051,(R (R Z5067 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u71 Z2013 71),(R Z6754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,(R (R Z7485 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),Z4343,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),(R (R Z5178 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2236 u108 108),Z6944,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7729 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,(R (R (R Z4759 u20 20) u76 76) u84 84),Z547,Z547⟩,⟨Z1614,Z5444,Z1614,Z1614⟩,⟨(R Z2452 u127 127),Z7112,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3528⟩,⟨⟨(R u71 Z745 71),Z4931,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1816,Z5666,Z1816,Z1816⟩,⟨Z2646,(R (R Z7289 u44 44) u108 108),Z2646,Z2646⟩,Z3823⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4138 u20 20) u84 84) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1098,(R (R Z5103 u20 20) u84 84),Z1098,Z1098⟩,⟨(R Z2056 u38 38),(R (R Z6825 u44 44) u108 108),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7561 u44 44) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4439 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,Z5229,Z1375,Z1375⟩,⟨Z2336,Z6987,Z2336,Z2336⟩,⟨Z3351,(R Z7761 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z632,(R (R Z4826 u76 76) u96 96),Z632,Z632⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u108 108),(R (R Z7163 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3614⟩,⟨⟨Z778,Z4973,Z778,Z778⟩,⟨Z1850,Z5755,Z1850,Z1850⟩,⟨Z2665,(R Z7356 u28 28),Z2665,Z2665⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z859 u89 89),Z5012,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u117 Z1914 117),(R Z5820 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7440 u44 44) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4171 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1146 7),(R (R Z5130 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3047 121),Z7654,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4623,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5282 u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R (R Z7027 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,Z7801,Z3427,Z3427⟩⟩,⟨⟨Z680,(R (R Z4880 u76 76) u120 120),Z680,Z680⟩,⟨Z1753,(R Z5563 u120 120),Z1753,Z1753⟩,⟨Z2576,Z7208,Z2576,Z2576⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4010 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨(R u7 Z1981 7),Z6577,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2834 63),Z7465,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4227,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1198,(R (R Z5160 u20 20) u84 84),Z1198,Z1198⟩,⟨(R (R Z2186 u108 108) u122 122),Z6926,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7703,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z503,(R Z4743 u76 76),Z503,Z503⟩,⟨(R u63 Z1563 63),Z5426,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2423,Z7061,Z2423,Z2423⟩,⟨Z3470,(R (R Z7851 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4914 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,(R Z5625 u96 96),Z1792,Z1792⟩,⟨Z2619,Z7263,Z2619,Z2619⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5088 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2021 71),Z6762,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,Z7505,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),Z4362,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5185 u20 20) u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R Z2240 u108 108),Z6957,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3302 126),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5449,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2463,Z2463⟩,Z3572⟩,⟨⟨(R u71 Z751 71),(R Z4953 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z5673,Z1821,Z1821⟩,⟨Z2651,(R (R Z7303 u44 44) u108 108),Z2651,Z2651⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4142 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5108 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u102 Z2067 102),(R (R Z6835 u44 44) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4458 u96 96) u120 120),Z387,Z387⟩,⟨Z1385,(R Z5235 u96 96),Z1385,Z1385⟩,⟨(R Z2345 u125 125),Z6991,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,(R Z7767 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R Z4832 u76 76) u96 96),Z644,Z644⟩,⟨Z1712,(R Z5512 u96 96),Z1712,Z1712⟩,⟨(R Z2506 u108 108),(R (R Z7169 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3618⟩,⟨⟨Z799,(R Z4979 u96 96),Z799,Z799⟩,⟨Z1863,Z5766,Z1863,Z1863⟩,⟨Z2669,Z7367,Z2669,Z2669⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32539 ok32539)
