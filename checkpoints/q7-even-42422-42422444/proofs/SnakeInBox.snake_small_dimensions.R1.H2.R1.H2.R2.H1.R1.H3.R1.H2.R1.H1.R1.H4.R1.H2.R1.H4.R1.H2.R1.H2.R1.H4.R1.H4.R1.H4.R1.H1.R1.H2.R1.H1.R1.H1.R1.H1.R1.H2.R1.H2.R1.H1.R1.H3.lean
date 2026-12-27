import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34374 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264898035527627112476) (lf 155653) (lf 155653)) (node (lf 1044931881915957412) (lf 8486367063997741006900) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132676) (lf 1117010363385938006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143666798638) (lf 7305586267904576503816) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 139271) (lf 1035913683048022044) (lf 139271) (lf 139271)) (node (lf 131954281685160) (lf 8633941017687197483062) (lf 131954281685160) (lf 131954281685160)) (node (lf 52232641372183) (lf 1130491476527284232) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7969885227341442498568) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 116559507521576) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124061) (lf 8634031091878768312378) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 1130496975293464602) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8560262109091584475156) (lf 3211559) (lf 3211559))) (node (node (lf 55528357437477) (lf 7896071249239915102252) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 9150666030031676768320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 1130531061630828592) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 9150359765465805717532) (lf 1089541) (lf 1089541)) (node (lf 128655344099490) (lf 8486457135990288580660) (lf 128655344099490) (lf 128655344099490)) (node (lf 1712209) (lf 1080990361923141722) (lf 1712209) (lf 1712209)) (node (lf 1657386792259289136) (lf 7969714090555602108424) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1812111379) (lf 8264916056523206393896) (lf 1812111379) (lf 1812111379)) (node (lf 4228309015) (lf 8634031089679745056822) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 1130484879725854732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 5534689831825006821388) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 1080956277062664232) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325111) (lf 8855473085556978401338) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315872) (lf 1130512368859136032) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 7231889371298733047830) (lf 3424565) (lf 3424565))) (node (node (lf 810742502202318980) (lf 954857685714108460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047012361) (lf 9150593979034708475980) (lf 7047012361) (lf 7047012361)) (node (lf 7047274537) (lf 1130514570432561222) (lf 7047274537) (lf 7047274537)) (node (lf 3285391) (lf 7969930285327948841008) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 7527091322972686172188) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1008905279289163828) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 136354475212896) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 8191102041038283653128) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 98967321215016) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421737) (lf 12214550582) (lf 3691421737) (lf 3691421737)) (node (lf 8120901719) (lf 1130534357749841932) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 7231799293808627335180) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 7896017206044386557996) (lf 1826977) (lf 1826977)) (node (lf 12953452704) (lf 8634031095177303195712) (lf 12953452704) (lf 12953452704)) (node (lf 1859683) (lf 1130511269615927332) (lf 1859683) (lf 1859683)) (node (lf 3424585) (lf 8191327228716233981974) (lf 3424585) (lf 3424585))) (node (node (lf 1384489) (lf 1053936877919043628) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 8634040113371674230868) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582760) (lf 1130534363252768862) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473785) (lf 8560226103384309628990) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 7822284264148849655836) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 7084387493895012302902) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 9150666053121420951658) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056419) (lf 8781442887394336833544) (lf 2056419) (lf 2056419))) (node (node (lf 1543675913) (lf 8486367057400671240232) (lf 1543675913) (lf 1543675913)) (node (lf 991297) (lf 136351656640566) (lf 991297) (lf 991297)) (node (lf 123159866687700) (lf 1130491477466808342) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260687) (lf 7231844334202947633172) (lf 3260687) (lf 3260687))) (node (node (lf 15101075617) (lf 9150404810258172526636) (lf 15101075617) (lf 15101075617)) (node (lf 5167947843) (lf 8634085138372831739968) (lf 5167947843) (lf 5167947843)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 8191246169420499304480) (lf 3408215) (lf 3408215))) (node (node (lf 3288670217) (lf 8633895980591412068404) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 8634112170965712289876) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498218) (lf 6124985639985762959368) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 864791188308672523) (lf 8781650085962545086532) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 286731) (lf 6641602571436743295004) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 126458199326806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436268774) (lf 8191029983444245594120) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1140957193) (lf 9150593952646429409308) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 7822338321638029361206) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1130500272620437512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 7674755336560062316552) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404369013426366930954) (lf 9150548923247225389096) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074925) (lf 117660227125306) (lf 4094074925) (lf 4094074925)) (node (lf 52232909938767) (lf 1130512368456482842) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 6272613643467817746454) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 8486367059599694495788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200121538) (lf 8486457149184428113996) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266394278) (lf 1130514569895690302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457381) (lf 8560199068592405823526) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 7084360458003596869660) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 116560312827956) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 15704342618) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 6272631650169745866760) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 8855211866882985787432) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 963870381855916086) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 720652914447876108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 6124985642184786214924) (lf 2056427) (lf 2056427))) (node (node (lf 86322065875085) (lf 9150620980841263448104) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 9150666026733141884986) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 936836691678330912) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 7969849206241004863510) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 8265105209906579554348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159877) (lf 1117004865827799116) (lf 7047159877) (lf 7047159877)) (node (lf 8121032805) (lf 1130534361642156102) (lf 8121032805) (lf 8121032805)) (node (lf 3441009) (lf 7453367415764194721854) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 819740900799725596) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 1035926877187637300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1080992560946430052) (lf 14430134467) (lf 14430134467)) (node (lf 1007699) (lf 7231889363602151653384) (lf 1007699) (lf 1007699))) (node (node (lf 954848892909928580) (lf 8264961092519480180776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705079) (lf 1053942375477182518) (lf 8120705079) (lf 8120705079)) (node (lf 8120901717) (lf 1130493676355878932) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 8486313016404165951532) (lf 1564823) (lf 1564823)) (node (lf 5033746499) (lf 8265105220901695832128) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1130525563267301412) (lf 15772475619) (lf 15772475619)) (node (lf 3375437) (lf 8560262112390119358490) (lf 3375437) (lf 3375437))) (node (node (lf 57727112241189) (lf 9150620983040286703660) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979607107) (lf 1053958868151517268) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 5682227753418909384712) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375485) (lf 8781623061066245931070) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42334217805837) (lf 8633941003393546321948) (lf 42334217805837) (lf 42334217805837)) (node (lf 91880723694654925561987088) (lf 837769592289312822) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237781) (lf 137997837049864) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 7969849198544423469064) (lf 991349) (lf 991349))) (node (node (lf 5972959255) (lf 105564391079976) (lf 5972959255) (lf 5972959255)) (node (lf 34638710399003) (lf 864793389076840506) (lf 34638710399003) (lf 34638710399003)) (node (lf 136354476007636) (lf 1130500273559961622) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293463) (lf 6493992585651732906004) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 7822257251347178405932) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 1035933474257403968) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 1130511270018580522) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 8191327234213792120864) (lf 3391835) (lf 3391835))) (node (node (lf 89464347790445215167578120) (lf 7084387492795500675124) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1495239061920104516) (lf 9150639019429028773972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177963) (lf 7305577260705321746440) (lf 16175177963) (lf 16175177963)) (node (lf 1008911876090232839) (lf 8191291226307494019142) (lf 1008911876090232839) (lf 1008911876090232839))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527046286976412385308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 918833286741590068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 136353804124246) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7305604282303086018568) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 128653330300956) (lf 2214731785) (lf 2214731785)) (node (lf 3557072917) (lf 918834386253217846) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 1130512367248523272) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929))) (node (node (lf 102265051635858) (lf 11275026472) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356244535) (lf 1116994970223067194) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321431) (lf 1130531060154433562) (lf 15101321431) (lf 15101321431)) (node (lf 3244331) (lf 7453205264187376533526) (lf 3244331) (lf 3244331))) (node (node (lf 99517413531813) (lf 105564659515436) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973270597) (lf 116561923440716) (lf 5973270597) (lf 5973270597)) (node (lf 9076870067985174806694) (lf 1130531062570352702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 7231979454286396899370) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9463472261) (lf 810733700873879580) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 9150548929844295155764) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 15033204832) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 7969732104954111623176) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3557007381) (lf 7084360464600666636328) (lf 3557007381) (lf 3557007381)) (node (lf 135802505322663) (lf 8855401025763917086774) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 1130496974353940492) (lf 5973401685) (lf 5973401685)) (node (lf 208915397509180) (lf 7231790286609372577804) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 121506840682637) (lf 9150666016837537234984) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362575905) (lf 8265060184905422045248) (lf 4362575905) (lf 4362575905)) (node (lf 123709890961569) (lf 1044923082735419424) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 7969876227838769135638) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707747) (lf 94564711612460) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973352457) (lf 126457528238156) (lf 5973352457) (lf 5973352457)) (node (lf 7584161833) (lf 1130531063375659082) (lf 7584161833) (lf 7584161833)) (node (lf 3359091) (lf 8781532989073698357310) (lf 3359091) (lf 3359091)))) (node (node (node (lf 139273) (lf 100066027552796) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 9150620987438333214772) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 16107044964) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 8560054936911655288840) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (node (lf 4362510377) (lf 8634112154473037873206) (lf 4362510377) (lf 4362510377)) (node (lf 794713) (lf 1103489670777962516) (lf 794713) (lf 794713)) (node (lf 3383707) (lf 8781505939988143390732) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 6863008545114027376684) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 9150548936441364922432) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1130500274633703462) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 7969849211738563002400) (lf 3178833) (lf 3178833))) (node (node (lf 2751782921) (lf 9150666019036560490540) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 8634085149367948017748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575549482) (lf 6493884492663606050824) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3473789) (lf 8191246189211708604484) (lf 3473789) (lf 3473789)))) (node (node (node (lf 95118293049477) (lf 8633995046589074866204) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491159056) (lf 102266795671606) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002018649834406036) (lf 138002266234954) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 7453367386077380771848) (lf 2040053) (lf 2040053))) (node (node (lf 270357) (lf 918826689671823400) (lf 270357) (lf 270357)) (node (lf 94905178124558541550665754) (lf 8633941019886220738618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002698) (lf 1130514567211335702) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440925) (lf 7969876226739257507860) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 837764095402262572) (lf 11476967587) (lf 11476967587)) (node (lf 116561924366530) (lf 12885721152) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608643271) (lf 1130525563669954602) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539291) (lf 7674737337554715590692) (lf 3539291) (lf 3539291))) (node (node (lf 97318121824393) (lf 8633913994989921583156) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 136353669906516) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 8191020976244990836744) (lf 16175177901) (lf 16175177901)) (node (lf 128649974726663) (lf 8191291228506517274698) (lf 128649974726663) (lf 128649974726663))))) (node (node (node (node (lf 1335443) (lf 774704904525938716) (lf 1335443) (lf 1335443)) (node (lf 102266125508770) (lf 7896161325630509187124) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731147) (lf 131948912345178) (lf 7449731147) (lf 7449731147)) (node (lf 62129454063665) (lf 7231844327605877866504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 6862963506918730334248) (lf 5436088337) (lf 5436088337)) (node (lf 134152566636692) (lf 9150503894947532996662) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804250415255) (lf 1130525561388253192) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905708437736) (lf 8560262102494514708488) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 33537319477275) (lf 8855446054063609479208) (lf 33537319477275) (lf 33537319477275)) (node (lf 1432179320012849198) (lf 1053944574500438074) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690018337) (lf 1130496975696117792) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 8781370837496880168982) (lf 3522861) (lf 3522861))) (node (node (lf 810742502202319010) (lf 9150503889449974857772) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7047094343) (lf 1053954470105006156) (lf 7047094343) (lf 7047094343)) (node (lf 7047274597) (lf 936856482887630916) (lf 7047274597) (lf 7047274597)) (node (lf 3391851) (lf 8781541985277836836906) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 9150395794262824747036) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1053941275965472820) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430988) (lf 9150639026026098540640) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919390896) (lf 7305658325498614562824) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99516339626131) (lf 8264952085320225423400) (lf 99516339626131) (lf 99516339626131)) (node (lf 135252682399894) (lf 100062269751350) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526963769431) (lf 1130512367516958732) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 7969660049559096819724) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489035404) (lf 6862999537914772619308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624206496) (lf 7896161332227578953792) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764448) (lf 1130494776941264932) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 7674755344256643710998) (lf 3211591) (lf 3211591))) (node (node (lf 126455112851618) (lf 1008900881242652716) (lf 126455112851618) (lf 126455112851618)) (node (lf 12101532535097922191368) (lf 131955086458956) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 132506789404841) (lf 1130531063778312272) (lf 132506789404841) (lf 132506789404841)) (node (lf 3252619) (lf 7969903271426765963326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11275411588) (lf 8633913981795782049820) (lf 11275411588) (lf 11275411588)) (node (lf 7449468971) (lf 128654940913716) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 128658296356966) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007267) (lf 7453277314084833198088) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 7896071247040891846696) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120606761) (lf 9150639002936354357302) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043093) (lf 1130525562193559572) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 7969669061156398088212) (lf 3293453) (lf 3293453))) (node (node (lf 6510092321) (lf 7896026213243641315372) (lf 6510092321) (lf 6510092321)) (node (lf 14161633475) (lf 1053947873035239488) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 1130514568285077542) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424597) (lf 7674728328156437577760) (lf 3424597) (lf 3424597))) (node (node (lf 57727649128485) (lf 7896026217641687826484) (lf 57727649128485) (lf 57727649128485)) (node (lf 15705145547) (lf 1053958868151599188) (lf 15705145547) (lf 15705145547)) (node (lf 131407411962059) (lf 7674476113383164837896) (lf 131407411962059) (lf 131407411962059)) (node (lf 810740295393411083) (lf 8191291225207982391364) (lf 810740295393411083) (lf 810740295393411083)))) (node (node (node (lf 112160656171140) (lf 8634031075386093895708) (lf 112160656171140) (lf 112160656171140)) (node (lf 132504104607913) (lf 864791190053584950) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 1103464381204840456) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 8560172030501967134728) (lf 8121147495) (lf 8121147495))) (node (node (lf 729121) (lf 8265096200508301541416) (lf 729121) (lf 729121)) (node (lf 137451504222362) (lf 7822338323837052616762) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 7674755343157132083220) (lf 3211553) (lf 3211553))) (node (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 126456722931776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 1130512369932877872) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 8560054953404329705510) (lf 3408225) (lf 3408225))) (node (node (lf 128104984289445) (lf 7896071253637961613364) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724033677) (lf 14362034262) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 6124994647185017716744) (lf 62129856929895) (lf 62129856929895)) (node (lf 6641584557038233780252) (lf 8781695128555888640080) (lf 6641584557038233780252) (lf 6641584557038233780252)))))) (node (node (node (node (node (lf 286725) (lf 756690506016423964) (lf 286725) (lf 286725)) (node (lf 1044928033423917192) (lf 8633941016587685855284) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 14362116182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143398363182) (lf 7453160220494521352200) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 385035) (lf 1053928081825939484) (lf 385035) (lf 385035)) (node (lf 1080969475564863656) (lf 8855301946572114755638) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 65427317907479) (lf 1130493675550572552) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130791) (lf 8191246156226359771144) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 963862685274521640) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575925) (lf 9150539925943575281722) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 1130500273828397082) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227943) (lf 8560289130689348747284) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 864785692495446060) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 131954281152576) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 1130534360165761072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 7674728331454972461094) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 94568469331996) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 8634031088580233429044) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 1117019159478976602) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107241) (lf 8191075019440519381000) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812127763) (lf 774711501595705384) (lf 1812127763) (lf 1812127763)) (node (lf 3691307031) (lf 8855392018564662329398) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 1130485979237498892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007723) (lf 5682263784414951669772) (lf 1007723) (lf 1007723))) (node (node (lf 10478020867438799962132) (lf 1116985074618499112) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105565935583414) (lf 126456320278586) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401457250336) (lf 909815093511405600) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 7674611229068567592982) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 8486457131592242069548) (lf 1368103) (lf 1368103)) (node (lf 5973352517) (lf 123158993305676) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642341) (lf 1130517868967493702) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309935) (lf 8560262124484747264048) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 7822239228152575868956) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 8855446060660679245876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 1080990361923141732) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 8560036922513145774088) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 6863008542915004121128) (lf 117110136348821) (lf 117110136348821)) (node (lf 450613) (lf 9150593966940080570422) (lf 450613) (lf 450613)) (node (lf 6510288981) (lf 1130485979774369812) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 7453160222693544607756) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 810742496966901804) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 8855392024062220468288) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130512369127571492) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 8560262110191096102934) (lf 3490121) (lf 3490121))) (node (node (lf 26940786663461) (lf 1116987273641754668) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829040083011) (lf 9150548947436481200212) (lf 58829040083011) (lf 58829040083011)) (node (lf 136355080093864) (lf 1071984262515638376) (lf 136355080093864) (lf 136355080093864)) (node (lf 3506553) (lf 8781587032269226901566) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 864776896402423836) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 7527109351664846848054) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 131957099724906) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403))) (node (node (lf 188437) (lf 8633941009990616088616) (lf 188437) (lf 188437)) (node (lf 991273) (lf 7527136375461634375738) (lf 991273) (lf 991273)) (node (lf 1117015867454570708) (lf 1130493676490096662) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293455) (lf 7305631310497920057364) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454621) (lf 100067101294636) (lf 123708011454621) (lf 123708011454621)) (node (lf 5704884293) (lf 8855446067257749012544) (lf 5704884293) (lf 5704884293)) (node (lf 61029942616135) (lf 1130500274902138922) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 7674755349754201849888) (lf 3424599) (lf 3424599))) (node (node (lf 7046832169) (lf 8855256909476329340980) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 8855473099850629562452) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 6272559592575707807752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 12214255627) (lf 8781695121958818873412) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 286739) (lf 6715389547731715719196) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898083468) (lf 128657222615126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16108085482) (lf 8559964864919107715080) (lf 16108085482) (lf 16108085482))) (node (node (lf 2214731789) (lf 123155772080156) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 7896125297933001785398) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 1130507969201946632) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 7969903241739952013320) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404369013426299748362) (lf 117659019165736) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4094074909) (lf 1008908577555562554) (lf 4094074909) (lf 4094074909)) (node (lf 1576312652513886286) (lf 1130514567479771162) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3424553) (lf 7010483406417541988374) (lf 3424553) (lf 3424553))) (node (node (lf 95119098552483) (lf 8633941012189639344172) (lf 95119098552483) (lf 95119098552483)) (node (lf 15436792007) (lf 8634031101774372962380) (lf 15436792007) (lf 15436792007)) (node (lf 8781695141208057757862) (lf 1130517868430622782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506533) (lf 7969930279830390702118) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630618117) (lf 7527082315773431414812) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 963869282344288308) (lf 33538124898341) (lf 33538124898341)) (node (lf 7584096337) (lf 16107044954) (lf 7584096337) (lf 7584096337)) (node (lf 132507191877809) (lf 6493992579054663139336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 94569274638376) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161703) (lf 963870382527004726) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798001593970114710) (lf 1130491476795719692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 6272559594774731063308) (lf 2056379) (lf 2056379))) (node (node (lf 121506572230805) (lf 126455112319016) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592289) (lf 136351925076026) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179297) (lf 1130517866417356832) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244351) (lf 7305793441184017317910) (lf 3244351) (lf 3244351))) (node (node (lf 88859811120682653817520134) (lf 9150548925446248644652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973254153) (lf 13691027532) (lf 5973254153) (lf 5973254153)) (node (lf 66527500738601) (lf 1130517869235929162) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457393) (lf 7674728344649111994430) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 8486322014807327686684) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 1080962874132430900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 1117021358502264932) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 7305676339897124077576) (lf 1007667) (lf 1007667))) (node (node (lf 954862087519248530) (lf 819747497869492264) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 450601) (lf 1080963973644058678) (lf 450601) (lf 450601)) (node (lf 729173) (lf 1130496974890811412) (lf 729173) (lf 729173)) (node (lf 3416479) (lf 7231844329804901122060) (lf 3416479) (lf 3416479))) (node (node (lf 1826967) (lf 8855247897879028072492) (lf 1826967) (lf 1826967)) (node (lf 13356277955) (lf 963875880085143616) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1130531060825522212) (lf 15504007363) (lf 15504007363)) (node (lf 3440973) (lf 7674638256163890004000) (lf 3440973) (lf 3440973))) (node (node (lf 3288670247) (lf 8855491092258906521644) (lf 3288670247) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 1117009263874228308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801067) (lf 5903588682303826657288) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391869) (lf 8781695118660283990078) (lf 3391869) (lf 3391869)))) (node (node (node (lf 80999653353768227677749252) (lf 8855301932278463594524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191848) (lf 837769592960401462) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311307415701) (lf 137999045009434) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 8560145008904202862600) (lf 958565) (lf 958565))) (node (node (lf 188425) (lf 7822338313941447966760) (lf 188425) (lf 188425)) (node (lf 34638576115739) (lf 8265006138411358617658) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 1130507970141470742) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 7305793440084505690132) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 7896044227642150830124) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1053947873035321408) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1130512369530224682) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 8560262115688654241824) (lf 3440987) (lf 3440987))) (node (node (lf 97318121824421) (lf 7822257255745224917044) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920104460) (lf 128657088397396) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 7453151213295266594824) (lf 15906726093) (lf 15906726093)) (node (lf 1053947873035026439) (lf 8560226107782356140102) (lf 1053947873035026439) (lf 1053947873035026439))))) (node (node (node (node (lf 1204357) (lf 7822194192156302082076) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 8855355988668131672116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 1117015860944044122) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 7969687068957837836296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 136349911810076) (lf 3288473609) (lf 3288473609)) (node (lf 93091568025196665124454420) (lf 8486421108292781178934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 1130514566271811592) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164312) (lf 8560226073697495678984) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1286173) (lf 1008898682219397160) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935570990) (lf 12482986042) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15034212566) (lf 1130534358689366042) (lf 15034212566) (lf 15034212566)) (node (lf 3309867) (lf 7969714098252183502870) (lf 3309867) (lf 3309867))) (node (node (lf 95119098552453) (lf 918828888023990316) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047012421) (lf 9150548943038434689100) (lf 7047012421) (lf 7047012421)) (node (lf 1908841) (lf 1130534361105285182) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 7969849217236121141290) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 810733701544968220) (lf 10000343173) (lf 10000343173)) (node (lf 11068316686594672508964) (lf 117659824472116) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 131956429430988) (lf 8855473106447699329120) (lf 131956429430988) (lf 131956429430988)) (node (lf 132506789224625) (lf 6272640657369000624136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704491029) (lf 7822230227550390878248) (lf 5704491029) (lf 5704491029)) (node (lf 135801968320663) (lf 9150548930943806783542) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 1130500272888872972) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056429) (lf 7305577262904345001996) (lf 2056429) (lf 2056429))) (node (node (lf 990879889489084564) (lf 131952670539816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362477601) (lf 918839883811356736) (lf 4362477601) (lf 4362477601)) (node (lf 123709890896033) (lf 1130531060557086752) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 8560172038198548529174) (lf 3408193) (lf 3408193))) (node (node (lf 127005875314855) (lf 1053936877918961708) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094281) (lf 9150639015030982262860) (lf 7047094281) (lf 7047094281)) (node (lf 8121032745) (lf 1130534361910591562) (lf 8121032745) (lf 8121032745)) (node (lf 3391859) (lf 7674737351848366751806) (lf 3391859) (lf 3391859)))) (node (node (node (lf 335881) (lf 7084387479601361141788) (lf 335881) (lf 335881)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 16643981412) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 8781415865796572561416) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659603) (lf 837761895707918376) (lf 5838659603) (lf 5838659603)) (node (lf 532533) (lf 8855473083357955145782) (lf 532533) (lf 532533)) (node (lf 8120967257) (lf 1130511268542185492) (lf 8120967257) (lf 8120967257)) (node (lf 3178765) (lf 5682272796012252938260) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 7084369473998944649260) (lf 4362346525) (lf 4362346525)) (node (lf 13624729795) (lf 117660629778496) (lf 13624729795) (lf 13624729795)) (node (lf 1053968771877191842) (lf 1130507971215212582) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3342673) (lf 8191210140623480274976) (lf 3342673) (lf 3342673))) (node (node (lf 7046766631) (lf 131952938975276) (lf 7046766631) (lf 7046766631)) (node (lf 129206375243971) (lf 8855446078252865290324) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355992207350703931434) (lf 7231754255613330292744) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3506557) (lf 8560181070686570725444) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112710479093893) (lf 9150503880653881835548) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766697) (lf 7527136373262611120182) (lf 106114751766697) (lf 106114751766697)) (node (lf 9002984002601856041108) (lf 1130480481410842632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 7674728314962298044424) (lf 2007253) (lf 2007253))) (node (node (lf 172041) (lf 8633995053186144632872) (lf 172041) (lf 172041)) (node (lf 94905178124558541550600218) (lf 8855301948771138011194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002650) (lf 1130517865746268182) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490077) (lf 8560172037099036901396) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 8486340038001930223660) (lf 15235063971) (lf 15235063971)) (node (lf 954875284410613892) (lf 8634112159970596012096) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 1130531061228175402) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277151) (lf 7969885242734605287460) (lf 3277151) (lf 3277151))) (node (node (lf 128104984289447) (lf 102266661453876) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 1053959967663145046) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 8559955857719852957704) (lf 15906480301) (lf 15906480301)) (node (lf 15033171975) (lf 8191327260602071187536) (lf 15033171975) (lf 15033171975))))) (node (node (node (node (lf 1597587) (lf 8486276978811053899804) (lf 1597587) (lf 1597587)) (node (lf 128654404575394) (lf 954862083089530932) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375989319) (lf 136347495727194) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662138960) (lf 7305631303900850290696) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436219409) (lf 7084324435803647606824) (lf 5436219409) (lf 5436219409)) (node (lf 134152566636692) (lf 112162400469046) (lf 134152566636692) (lf 134152566636692)) (node (lf 118211661586583) (lf 1130531058946473992) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437720) (lf 8781623031379431981064) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15944730714125) (lf 9150593959243499175976) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 1116994970223149114) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332689952801) (lf 1130500274231050272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 7231871356900223533078) (lf 3178801) (lf 3178801))) (node (node (lf 774711505958748292) (lf 112161729380396) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436399625) (lf 1080976068271882316) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642343) (lf 1130517868833275972) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 8560262121186212380714) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1080962874132348980) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107962577) (lf 128657893703776) (lf 16107962577) (lf 16107962577)) (node (lf 1085498367650955440) (lf 7453232278088559411208) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108525670547) (lf 8486313014205142695976) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252212498582) (lf 1035927976699183158) (lf 135252212498582) (lf 135252212498582)) (node (lf 6510288983) (lf 1130514566540247052) (lf 6510288983) (lf 6510288983)) (node (lf 137455329968348) (lf 8191020978444014092300) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1319067) (lf 7084360466799689891884) (lf 1319067) (lf 1319067)) (node (lf 12953567408) (lf 8265096213702441074752) (lf 12953567408) (lf 12953567408)) (node (lf 1013431976714698912) (lf 1130496975964553252) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227975) (lf 7969930271034297679894) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981128999074) (lf 8855446056262632734764) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12101532535098593296392) (lf 136353133035596) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 136904835915945) (lf 1130534362313244752) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408249) (lf 8560199081786545356862) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1376393) (lf 9150422815860589019164) (lf 1376393) (lf 1376393)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 9150666050922397696102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 7674638242969750470664) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 864783493472190504) (lf 14429905047) (lf 14429905047)) (node (lf 991285) (lf 128655075131446) (lf 991285) (lf 991285)) (node (lf 136904298930391) (lf 1130534358286712852) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 8559964871516177481748) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516209168) (lf 819749696892747820) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235375299) (lf 1116998268757950528) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 1130517866820010022) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473749) (lf 8191237162221244547104) (lf 3473749) (lf 3473749))) (node (node (lf 2751766537) (lf 819754094268170292) (lf 2751766537) (lf 2751766537)) (node (lf 128656552321218) (lf 1080980466318475348) (lf 128656552321218) (lf 128656552321218)) (node (lf 131407411962027) (lf 5534689829625983565832) (lf 131407411962027) (lf 131407411962027)) (node (lf 11274616839) (lf 8560226106682844512324) (lf 11274616839) (lf 11274616839)))) (node (node (node (lf 112161729912964) (lf 9150539909450900865052) (lf 112161729912964) (lf 112161729912964)) (node (lf 105564995944616) (lf 8265006136212335362102) (lf 105564995944616) (lf 105564995944616)) (node (lf 52232641470535) (lf 1130485978969063432) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 8781532959386884407304) (lf 8121147479) (lf 8121147479))) (node (node (lf 729097) (lf 954855486690852904) (lf 729097) (lf 729097)) (node (lf 4362575931) (lf 8633995063081749282874) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 1130491477735243802) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 8560199058696801173524) (lf 3195173) (lf 3195173))) (node (node (lf 1017906985415508131) (lf 102266124582956) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 116561924366468) (lf 8855491103254022799424) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805324288199) (lf 1130514568956166192) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440993) (lf 7969786164642314584102) (lf 3440993) (lf 3440993))) (node (node (lf 128104447385737) (lf 864790090541957172) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 8634085150467459645526) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856929871) (lf 6272568599774962565128) (lf 62129856929871) (lf 62129856929871)) (node (lf 6715371533333206204444) (lf 8560289168072744091736) (lf 6715371533333206204444) (lf 6715371533333206204444)))))) (node (node (node (node (node (lf 286727) (lf 9150341751067296202780) (lf 286727) (lf 286727)) (node (lf 1044931881915957384) (lf 8855301945472603127860) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707800064226900869260) (lf 8634112172065223917654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090855) (lf 7674521149379438624776) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647215) (lf 10469720092) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 9150449851752004452406) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1130494775062216712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 8560181037701221892104) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404224881745549475850) (lf 8265105207707556298792) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4362575917) (lf 116560715481146) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1130507970409906202) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 6272586621870053474326) (lf 3260711) (lf 3260711))) (node (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 14362927298) (lf 136352327729216) (lf 14362927298) (lf 14362927298)) (node (lf 135805189808295) (lf 1130511271360757822) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 7674737338654227218470) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 6715425576528734748700) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 8855392017465150701620) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965261) (lf 15435874394) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 8560009900915381501960) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422773267) (lf 8486276985408123666472) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680295) (lf 9150539923744552026166) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571222) (lf 1130488178260787212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 5903624713299868942348) (lf 1007707) (lf 1007707))) (node (node (lf 10478020867438799912972) (lf 11275108392) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1581121) (lf 9150639005135377612858) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 1130514567882424352) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227961) (lf 7453277321781414592534) (lf 3227961) (lf 3227961))) (node (node (lf 56628540153895) (lf 9150539918246993887276) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094341) (lf 1035940071327170636) (lf 7047094341) (lf 7047094341)) (node (lf 7584161893) (lf 1130525565549002822) (lf 7584161893) (lf 7584161893)) (node (lf 3375473) (lf 8781623053369664536624) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 7896026204447548293148) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 9150593965840568942644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 1117019159478976612) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 8781397851398063046664) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 7084369471799921393704) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623157) (lf 123157516910646) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 1130488178797658132) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 7674521151578461880332) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 4765294659) (lf 9150539929242110165056) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1130514568150859812) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 7231844337501482516506) (lf 3195211) (lf 3195211))) (node (node (lf 2751782949) (lf 11543543852) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 117661971955796) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465768) (lf 1130534363923857512) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3187075) (lf 8191327250706466537534) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 864776897073512476) (lf 614411) (lf 614411)) (node (lf 62125695672361) (lf 7822257256844736544822) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 136355146301546) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 2214780937) (lf 8855301938875533361192) (lf 2214780937) (lf 2214780937)) (node (lf 11511308769138041061416) (lf 7822284280641524072506) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 136354006221012) (lf 1130494776001740822) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227927) (lf 7969714097152671875092) (lf 3227927) (lf 3227927))) (node (node (lf 123158188531868) (lf 7084387488397454164012) (lf 123158188531868) (lf 123158188531868)) (node (lf 6778626117) (lf 9150593972437638709312) (lf 6778626117) (lf 6778626117)) (node (lf 61029942616103) (lf 855777395541000234) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 8191291205416773091360) (lf 3490135) (lf 3490135))) (node (node (lf 57727649128457) (lf 9150404814656219037748) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 9150621005030519259220) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224435015574619766954) (lf 6493920521460625080328) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 1008908577555300359) (lf 8781560015069509140550) (lf 1008908577555300359) (lf 1008908577555300359))))) (node (node (node (node (lf 548883) (lf 6862963500321660567580) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 7896125296833490157620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 9150666042126304673878) (lf 5436465227) (lf 5436465227)) (node (lf 16108085478) (lf 8781325793804024987656) (lf 16108085478) (lf 16108085478))) (node (node (lf 3288473613) (lf 10469802012) (lf 3288473613) (lf 3288473613)) (node (lf 3557187621) (lf 918834385582129206) (lf 3557187621) (lf 3557187621)) (node (lf 119311441748167) (lf 882780302010253320) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 8560199052099731406856) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 1008898681950912552) (lf 12550643867) (lf 12550643867)) (node (lf 4094009373) (lf 102261293006906) (lf 4094009373) (lf 4094009373)) (node (lf 1576312652513853518) (lf 1130517866014703642) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3162411) (lf 7231844335302459260950) (lf 3162411) (lf 3162411))) (node (node (lf 99517145063587) (lf 8855301941074556616748) (lf 99517145063587) (lf 99517145063587)) (node (lf 126458200121538) (lf 8855392030659290234956) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076843046387410583718) (lf 1130522266477199422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539301) (lf 8560262118987189125158) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483200005) (lf 7822230220953321111580) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 963869283015376948) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223377) (lf 16643981402) (lf 6510223377) (lf 6510223377)) (node (lf 132507057856721) (lf 7305649318299359805448) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 6715425583125804515368) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161687) (lf 8486466144289054965814) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777753) (lf 1130493675819008012) (lf 1777753) (lf 1777753)) (node (lf 1007677) (lf 6493920523659648335884) (lf 1007677) (lf 1007677))) (node (node (lf 88521223348365) (lf 8855491090059883266088) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 7822338327135587500096) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 1130525562998865952) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277119) (lf 7453367393773962166294) (lf 3277119) (lf 3277119))) (node (node (lf 88859811120685952419553286) (lf 117659287601196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7046995977) (lf 8855473095452583051340) (lf 7046995977) (lf 7046995977)) (node (lf 7047258153) (lf 1130522267282505802) (lf 7047258153) (lf 7047258153)) (node (lf 3482023) (lf 7969876249829001691198) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 8633895967397272535068) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1116991671688265780) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 15704342628) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 811091) (lf 7674611221371986198536) (lf 811091) (lf 811091))) (node (node (lf 954862087049461892) (lf 8633895973994342301736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120623145) (lf 1116992771199893558) (lf 8120623145) (lf 8120623145)) (node (lf 8120901717) (lf 1130500273425743892) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 7305631306099873546252) (lf 3482023) (lf 3482023))) (node (node (lf 1827007) (lf 9150395803058917769260) (lf 1827007) (lf 1827007)) (node (lf 13624713411) (lf 8486466149786613104704) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 8781442900588476366880) (lf 3457357) (lf 3457357))) (node (node (lf 26940786663433) (lf 9150638997438796218412) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 14227816532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 6051162634893771505672) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479)))) (node (node (node (lf 81000833945388945089052676) (lf 9150449837458353291292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 8486340043499488362550) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330671253) (lf 137999850315814) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 8781505937789120135176) (lf 958549) (lf 958549))) (node (node (lf 729111) (lf 918826689000734760) (lf 729111) (lf 729111)) (node (lf 34638576050203) (lf 864793389747929146) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130511268676403222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7453367392674450538516) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 837764094731173932) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1080969471202197568) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 1130514568553513002) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 6494001601647080685604) (lf 3473755) (lf 3473755))) (node (node (lf 92919941079177) (lf 7896044232040197341236) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495237412451287052) (lf 9150666041026793046100) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 7674512142180183867400) (lf 15906726061) (lf 15906726061)) (node (lf 1080969471201902599) (lf 8191327255104513048646) (lf 1080969471201902599) (lf 1080969471201902599))))) (node (node (node (node (lf 1335429) (lf 7895981168451274506268) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 9150503893848021368884) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 15033172058) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 6125039683181291503624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 6641602578033813061672) (lf 5435957257) (lf 5435957257)) (node (lf 16376045732) (lf 8633995060882726027318) (lf 16376045732) (lf 16376045732)) (node (lf 135804250415303) (lf 1130517864806744072) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 8781587002582412951560) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236565) (lf 8486511172588747358248) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179870104240174) (lf 9150593969139103825978) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8191075027137100775446) (lf 3375405) (lf 3375405))) (node (node (lf 99517145063557) (lf 8265060173910305767468) (lf 99517145063557) (lf 99517145063557)) (node (lf 4765294601) (lf 117661435084876) (lf 4765294601) (lf 4765294601)) (node (lf 62129454243941) (lf 1130512371275055172) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342697) (lf 8560145027595900534826) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074084997) (lf 8633886960198017777692) (lf 11074084997) (lf 11074084997)) (node (lf 11068316686594672459788) (lf 1008905279020679220) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15034097868) (lf 9150621011627589025888) (lf 15034097868) (lf 15034097868)) (node (lf 1085498367919587536) (lf 6494001586253917896712) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704687637) (lf 7896017203845363302440) (lf 5704687637) (lf 5704687637)) (node (lf 104465886920854) (lf 117659958689846) (lf 104465886920854) (lf 104465886920854)) (node (lf 5973401685) (lf 1130507969470382092) (lf 5973401685) (lf 5973401685)) (node (lf 2056413) (lf 7453151215494289850380) (lf 2056413) (lf 2056413))) (node (node (lf 990879889489084556) (lf 136350717116456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806208975238779502624) (lf 9150503900445091135552) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709622460577) (lf 1071944680097038368) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 7674737329858134196246) (lf 3522881) (lf 3522881))) (node (node (lf 127005875298467) (lf 1116987273641672748) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159817) (lf 128656551526476) (lf 7047159817) (lf 7047159817)) (node (lf 108807751488355205487820840) (lf 1130522267685158992) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424627) (lf 8560181067388035842110) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11275411588) (lf 7527109337371195686940) (lf 11275411588) (lf 11275411588)) (node (lf 3154468903) (lf 8855491096656953032756) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 8855491124144743727206) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023669) (lf 7231916385199915925512) (lf 2023669) (lf 2023669))) (node (node (lf 5838921751) (lf 102265856147496) (lf 5838921751) (lf 5838921751)) (node (lf 8120705077) (lf 126456051843126) (lf 8120705077) (lf 8120705077)) (node (lf 991321) (lf 1130512368053829652) (lf 991321) (lf 991321)) (node (lf 3195149) (lf 5903633724897170210836) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 7527091331768779194412) (lf 6509830173) (lf 6509830173)) (node (lf 14161600707) (lf 1008911876090445888) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1130511269750145062) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 7305793446681575456800) (lf 3375445) (lf 3375445))) (node (node (lf 57727112241161) (lf 136350985551916) (lf 57727112241161) (lf 57727112241161)) (node (lf 13691871426) (lf 9150593983432754987092) (lf 13691871426) (lf 13691871426)) (node (lf 130307900334251) (lf 7305541231908302716936) (lf 130307900334251) (lf 130307900334251)) (node (lf 3539325) (lf 7674755369545411149892) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112711552966797) (lf 112160655638556) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833321) (lf 7822284278442500816950) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002017000365523092) (lf 666607519493423112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 7969876220142187741192) (lf 2007221) (lf 2007221))) (node (node (lf 729109) (lf 8855355982071061905448) (lf 729109) (lf 729109)) (node (lf 137451705688234) (lf 9150449853951027707962) (lf 137451705688234) (lf 137451705688234)) (node (lf 12765696388194831515674) (lf 1130525562327777302) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 7969885233938512265236) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 8633913990591875072044) (lf 11476983971) (lf 11476983971)) (node (lf 112163408068740) (lf 8855473088855513284672) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726957799) (lf 1130534359763107882) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 7969930278730879074340) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402121) (lf 7527136372163099492404) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 1080981565830021206) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 8781316786604770230280) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 15033171979) (lf 8560262142076933308496) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 1597603) (lf 8633850931400998748188) (lf 1597603) (lf 1597603)) (node (lf 128655344107691) (lf 8265096207105371308084) (lf 128655344107691) (lf 128655344107691)) (node (lf 7449731143) (lf 819290) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138928) (lf 7453205256490795139080) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1204243) (lf 7527046293573482151976) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130534357481406472) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933528) (lf 8560289124092278980616) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537051025421) (lf 123156577386536) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575611) (lf 12483067962) (lf 12953575611) (lf 12953575611)) (node (lf 53332287299617) (lf 1130507970812559392) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 7674593214670058078230) (lf 3309873) (lf 3309873))) (node (node (lf 810740302977712260) (lf 7896161321232462676012) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159879) (lf 1117004865827717196) (lf 7047159879) (lf 7047159879)) (node (lf 7584161895) (lf 1130525565414785092) (lf 7584161895) (lf 7584161895)) (node (lf 3457387) (lf 7674728336952530599984) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 6863008536317934354460) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1116991671688183860) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 7674593206973476683784) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117110136283283) (lf 8855247895680004816936) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 1053942375477100598) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901719) (lf 1130517865075179532) (lf 8120901719) (lf 8120901719)) (node (lf 3187075) (lf 8559955859918876213260) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 7527082324569524437036) (lf 1319063) (lf 1319063)) (node (lf 12953567392) (lf 954868680830386240) (lf 12953567392) (lf 12953567392)) (node (lf 1013431976446263456) (lf 1130500274499485732) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293511) (lf 8560226081394077073430) (lf 3293511) (lf 3293511))) (node (node (lf 126456052383911) (lf 9150593961442522431532) (lf 126456052383911) (lf 126456052383911)) (node (lf 12101532535098593280008) (lf 8265105231896812109908) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 136905372803241) (lf 1130531064315183192) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424633) (lf 7969930293024530235454) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11275411588) (lf 102265050841116) (lf 11275411588) (lf 11275411588)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 131956831289446) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 7969786148149640167432) (lf 2023651) (lf 2023651))) (node (node (lf 117659959222418) (lf 8265006128515753967656) (lf 117659959222418) (lf 117659959222418)) (node (lf 532521) (lf 9150666024534118629430) (lf 532521) (lf 532521)) (node (lf 136904298930389) (lf 1130488178931875862) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 7231817312605183361044) (lf 3211535) (lf 3211535))) (node (node (lf 12953329821) (lf 8486322023603420708908) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 12885639232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604253569890156580) (lf 1130525563401519142) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490133) (lf 7453376406470775062560) (lf 3490133) (lf 3490133))) (node (node (lf 7046766629) (lf 819754094939258932) (lf 7046766629) (lf 7046766629)) (node (lf 15705137346) (lf 1117009263874310228) (lf 15705137346) (lf 15705137346)) (node (lf 131407411765419) (lf 5682263782215928414216) (lf 131407411765419) (lf 131407411765419)) (node (lf 11274616843) (lf 8191327254005001420868) (lf 11274616843) (lf 11274616843)))) (node (node (node (lf 112161730035853) (lf 116558702215196) (lf 112161730035853) (lf 112161730035853)) (node (lf 131953275011240) (lf 864791190724673590) (lf 131953275011240) (lf 131953275011240)) (node (lf 52232641470487) (lf 1130488177992351752) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 8634031081983163662376) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 9150503897146556252218) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 1130493676758532122) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 8191291198819703324692) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 7527136367765052981292) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9150639008433912496192) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1130517867491098672) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473761) (lf 8560081975002093977638) (lf 3473761) (lf 3473761))) (node (node (lf 128104984289417) (lf 8265006135112823734324) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323533) (lf 9150593984532266614870) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929839) (lf 7010438362724686807048) (lf 62129856929839) (lf 62129856929839)) (node (lf 7084306414808068325404) (lf 8781695132953935151192) (lf 7084306414808068325404) (lf 7084306414808068325404)))))) (node (node (node (node (node (lf 155659) (lf 92369446043676) (lf 155659) (lf 155659)) (node (lf 1044931881915941000) (lf 9150449850652492824628) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 9150621006130030886998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436268774) (lf 7969669054559328321544) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9961593105863934033926) (lf 1008892085149630492) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3959857203) (lf 105565330604086) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1130496974085505032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 8781541966586139164680) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368996933625331722) (lf 963862685945610280) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4362575901) (lf 963872580879171642) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 1130511268944838682) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 6125039690877872898070) (lf 3309863) (lf 3309863))) (node (node (lf 88253503491431971867082756) (lf 864785693166534700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15436669122) (lf 7896161338824648720460) (lf 15436669122) (lf 15436669122)) (node (lf 9076870068535266394310) (lf 1130512370872401982) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424613) (lf 7969885243834116915238) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630585349) (lf 6862999529118679597084) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 9150539922645040398388) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436448785) (lf 1117021358502264922) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074449) (lf 6125057697579801018376) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570256915) (lf 8633850937998068514856) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680279) (lf 116560447045686) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076770979996205891734) (lf 720652914045222924) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 6051198665889813790732) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397525) (lf 8855473075661373751336) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356260897) (lf 128655343566906) (lf 35738356260897) (lf 35738356260897)) (node (lf 1585320401054597152) (lf 936836691275677728) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359035) (lf 8781442895090918227990) (lf 3359035) (lf 3359035))) (node (node (lf 88858040197222780681601030) (lf 116559775957036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 1053954470105088076) (lf 5436383241) (lf 5436383241)) (node (lf 62129454227497) (lf 1130531063107223622) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408241) (lf 7305793463174249873470) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 819740900128636956) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 123157382692916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 15435874404) (lf 14295916691) (lf 14295916691)) (node (lf 1007715) (lf 6494019600652427411464) (lf 1007715) (lf 1007715))) (node (node (lf 810733704834072708) (lf 7527091329569755938856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532535) (lf 1035927976699265078) (lf 532535) (lf 532535)) (node (lf 6510288981) (lf 1130491477332590612) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 7231817308207136849932) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 810742497637990444) (lf 1826971) (lf 1826971)) (node (lf 5033730115) (lf 116561118134336) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130517866685792292) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 7305631313796454940698) (lf 3244363) (lf 3244363))) (node (node (lf 22542605918217) (lf 8855473077860397006892) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 116554944168020) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880488) (lf 5460866824533992112136) (lf 136355549880488) (lf 136355549880488)) (node (lf 3219847) (lf 8560262132181328658494) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155085) (lf 8486367050803601473564) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 7896044233139708969014) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 136355548954736) (lf 121510599237829) (lf 121510599237829)) (node (lf 1126035163149254866) (lf 7674701293364533772296) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 270359) (lf 9150449844055423057960) (lf 270359) (lf 270359)) (node (lf 1531963) (lf 7896071256936496496698) (lf 1531963) (lf 1531963)) (node (lf 136354476007638) (lf 1130496975025029142) (lf 136354476007638) (lf 136354476007638)) (node (lf 3277079) (lf 8191075026037589147668) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 7527109346167288709164) (lf 1335331) (lf 1335331)) (node (lf 5167947781) (lf 123158187999296) (lf 5167947781) (lf 5167947781)) (node (lf 57731273252903) (lf 1130507971483648042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 8781587015776552484896) (lf 3359067) (lf 3359067))) (node (node (lf 7046766601) (lf 100067638165556) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 126458065109076) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444022773874507946) (lf 7010429355525432049672) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 1053944574500093959) (lf 7969930297422576746566) (lf 1053944574500093959) (lf 1053944574500093959))))) (node (node (node (node (lf 548899) (lf 7084324429206577840156) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 918833286070501428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 131955757547606) (lf 5436465223) (lf 5436465223)) (node (lf 16040935654) (lf 5903651732698609958920) (lf 16040935654) (lf 16040935654))) (node (node (lf 5435957261) (lf 126454307012636) (lf 5435957261) (lf 5435957261)) (node (lf 4094074917) (lf 8265060179407863906358) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748119) (lf 1130511267736879112) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117028512710705334) (lf 7969930263337716285448) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 102814874558611) (lf 1053934678895706152) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1053944574500356154) (lf 1564735) (lf 1564735)) (node (lf 1576312102422495310) (lf 1130525562596212762) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3195179) (lf 7305631311597431685142) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499043) (lf 9150449846254446313516) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436399685) (lf 9150539935839179931724) (lf 5436399685) (lf 5436399685)) (node (lf 9076870068535266164902) (lf 1130525565012131902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359079) (lf 8781695105466144456742) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630814725) (lf 7896017197248293535772) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350181) (lf 8855401024664405458996) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298487312) (lf 1117015860944076896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057856689) (lf 7674584199774221926408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 6862999535715749363752) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8634040096878999814198) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1130494775330652172) (lf 53332287348821) (lf 53332287348821)) (node (lf 958525) (lf 7010429357724455305228) (lf 958525) (lf 958525))) (node (node (lf 121506840682645) (lf 128654135607336) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575921) (lf 918839883140268096) (lf 4362575921) (lf 4362575921)) (node (lf 123709890961617) (lf 1044923082332766240) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309887) (lf 7674728322658879438870) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120685952352403462) (lf 1008900880974168108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159889) (lf 9150621000632472748108) (lf 7047159889) (lf 7047159889)) (node (lf 8121098345) (lf 1130525565817438282) (lf 8121098345) (lf 8121098345)) (node (lf 3506545) (lf 8560172060188781084734) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2751537157) (lf 9150404801462079504412) (lf 2751537157) (lf 2751537157)) (node (lf 3288719399) (lf 12080414772) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1117024657037197412) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 7969759126551875895304) (lf 811059) (lf 811059))) (node (node (lf 954862087519248516) (lf 9150404808059149271080) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 991287) (lf 12214632502) (lf 991287) (lf 991287)) (node (lf 8120967257) (lf 1130507970007253012) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 7453205258689818394636) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619568790) (lf 98967589650476) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161584323) (lf 8634040102376557953088) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1130496976098770982) (lf 15772442819) (lf 15772442819)) (node (lf 3490125) (lf 7674701306558673305632) (lf 3490125) (lf 3490125))) (node (node (lf 57727649128487) (lf 128654404042796) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385855918090) (lf 1008922871475208276) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355992209000575549514) (lf 6272523563778688778248) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3441021) (lf 7969885260326791331908) (lf 3441021) (lf 3441021)))) (node (node (node (lf 81000834017446539126980612) (lf 105563585773596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 8633913996089433210934) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 138000118751274) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958517) (lf 7305793433487435923464) (lf 958517) (lf 958517))) (node (node (lf 2214764553) (lf 8265060171711282511912) (lf 2214764553) (lf 2214764553)) (node (lf 94905178124558541550665770) (lf 8486367067296275890234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 1130512368188047382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 7674728321559367811092) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 8264979109117012951084) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 1116998268758032448) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777123) (lf 1130517867088445482) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490139) (lf 8781505953182282924068) (lf 3490139) (lf 3490139))) (node (node (lf 128104447402149) (lf 837768492777685044) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495239061920055308) (lf 131955623329876) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177933) (lf 7969660047360073564168) (lf 16175177933) (lf 16175177933)) (node (lf 12885426187) (lf 8560262136579375169606) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 1597573) (lf 774704903854850076) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 112162266251316) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 128649974808666) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 7010483398720960593928) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 6715389554328785485864) (lf 3288604689) (lf 3288604689)) (node (lf 16376045716) (lf 8855355989767643299894) (lf 16376045716) (lf 16376045716)) (node (lf 119311441649815) (lf 1130522262853320712) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521933528) (lf 8191327221019652587528) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888236557) (lf 8634085125178692206632) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179870104207406) (lf 123157785346106) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 53332690018385) (lf 1130494776672829472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 8560009908611962896406) (lf 3457325) (lf 3457325))) (node (node (lf 99517413499013) (lf 918828888695078956) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352519) (lf 112156897656908) (lf 5973352519) (lf 5973352519)) (node (lf 66527500755045) (lf 1130514570298343492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 8781505956480817807402) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 8855247889082935050268) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 98962758123572) (lf 97318390292645) (lf 97318390292645)) (node (lf 16107839692) (lf 126458870415456) (lf 16107839692) (lf 16107839692)) (node (lf 1085498367919587504) (lf 7231871349203642138632) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46732801187861) (lf 810740297943646248) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252682399910) (lf 1008906378532306998) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510288983) (lf 1130511268005314572) (lf 6510288983) (lf 6510288983)) (node (lf 2007277) (lf 7674512144379207122956) (lf 2007277) (lf 2007277))) (node (node (lf 990878240020267148) (lf 6715425585324827770924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691323553) (lf 112163071557696) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764496) (lf 1130534359092019232) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567))) (node (node (lf 100066833784994) (lf 11543461932) (lf 100066833784994) (lf 100066833784994)) (node (lf 12101532535098593296452) (lf 9150666036628746534988) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136905372803303) (lf 1130525566220091472) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506547) (lf 8781541996272953114686) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122436) (lf 837755298638151708) (lf 1122436) (lf 1122436)) (node (lf 4228243499) (lf 9150639001836842729524) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 9150639029324633423974) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056437) (lf 7305703361494888349704) (lf 2056437) (lf 2056437))) (node (node (lf 10256777044238822162438) (lf 7822284270745919422504) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 434217) (lf 8855491097756464660534) (lf 434217) (lf 434217)) (node (lf 123709622509781) (lf 1130517865612050452) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 7674521155976508391444) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 7822239236948668891180) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 105559827890240) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170628) (lf 1130512369261789222) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391829) (lf 7453367399271520305184) (lf 3391829) (lf 3391829))) (node (node (lf 3288670245) (lf 7822239241346715402292) (lf 3288670245) (lf 3288670245)) (node (lf 128656552321218) (lf 123159530176596) (lf 128656552321218) (lf 128656552321218)) (node (lf 130307900137643) (lf 7453115184498247565320) (lf 130307900137643) (lf 130307900137643)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94568470126724) (lf 954848889621086236) (lf 94568470126724) (lf 94568470126724)) (node (lf 132504104607917) (lf 7896071254737473241142) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 1130484879457419272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 8191237149027105013768) (lf 2023543) (lf 2023543))) (node (node (lf 270345) (lf 112161460944936) (lf 270345) (lf 270345)) (node (lf 137451705688218) (lf 105565599039546) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101305045) (lf 1130531059885998102) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 8560181044298291658772) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 8855274919476792344620) (lf 15235080355) (lf 15235080355)) (node (lf 116561454579844) (lf 9150620994035402981440) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777095) (lf 1130507971886301232) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 8781650068370359042084) (lf 3375457) (lf 3375457))) (node (node (lf 97318121808009) (lf 7822284277342989189172) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323589) (lf 1117010363385856086) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 5903633718300100444168) (lf 1957999) (lf 1957999)) (node (lf 6346436651858344083484) (lf 8781623070961850581072) (lf 6346436651858344083484) (lf 6346436651858344083484))))) (node (node (node (node (lf 106663500726404) (lf 8855211860285916020764) (lf 106663500726404) (lf 106663500726404)) (node (lf 1053944578930204834) (lf 954862083760619572) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449862223) (lf 1053968763756265562) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 7674566185375712411656) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1543675923) (lf 7822194198753371848744) (lf 1543675923) (lf 1543675923)) (node (lf 4228309031) (lf 954863183272247350) (lf 4228309031) (lf 4228309031)) (node (lf 135804116066455) (lf 1103463281961631756) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905574121688) (lf 8781695088973470040072) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 18143888187405) (lf 1035920280117870632) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 8634112156672061128762) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 1130511269347491872) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326257) (lf 6494019608349008805910) (lf 3326257) (lf 3326257))) (node (node (lf 810742502000967812) (lf 8265096202707324796972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973270537) (lf 13690945612) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 1130534361507938372) (lf 8121032807) (lf 8121032807)) (node (lf 3260783) (lf 7674737344151785357360) (lf 3260783) (lf 3260783)))) (node (node (node (lf 11074183301) (lf 7084369465202851627036) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 12080332852) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 131956428636256) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 7969741112153366380552) (lf 974965) (lf 974965))) (node (node (lf 99516339626117) (lf 9150395800859894513704) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362526773) (lf 1116992771199811638) (lf 4362526773) (lf 4362526773)) (node (lf 729175) (lf 1130525561656688652) (lf 729175) (lf 729175)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 7822230229749414133804) (lf 1564833) (lf 1564833)) (node (lf 106115624206496) (lf 8486457142587358347328) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013430876934635680) (lf 1130507971080994852) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408201) (lf 8781587010278994346006) (lf 3408201) (lf 3408201))) (node (node (lf 126456052375714) (lf 123156845821996) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 8486466160781729382484) (lf 1663051) (lf 1663051)) (node (lf 136355549880550) (lf 1130531064717836382) (lf 136355549880550) (lf 136355549880550)) (node (lf 3449251) (lf 8191291221909447508030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 7527136358968959959068) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 136354877866086) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023635) (lf 8560081958509419560968) (lf 2023635) (lf 2023635))) (node (node (lf 2214780949) (lf 864783494143279144) (lf 2214780949) (lf 2214780949)) (node (lf 8120705065) (lf 131953610063926) (lf 8120705065) (lf 8120705065)) (node (lf 1117015867454570708) (lf 1103469879702585366) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244303) (lf 7305604288900155785236) (lf 3244303) (lf 3244303))) (node (node (lf 15100813469) (lf 8633895976193365557292) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1008911876358930496) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 1130531060959739942) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3359063) (lf 7674737335355692335136) (lf 3359063) (lf 3359063))) (node (node (lf 57727112224777) (lf 8486322028001467220020) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 14227898452) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 5903624711100845686792) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 837764092583575559) (lf 8560262135479863541828) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131954281685164) (lf 8486367065097252634678) (lf 131954281685164) (lf 131954281685164)) (node (lf 65427317907527) (lf 1103469878763061256) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798679) (lf 7674737322161552801800) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 8855392010868080934952) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124077) (lf 954865382295502906) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 1130494776270176282) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 8191327227616722354196) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 7822284272944942678060) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912925767) (lf 128655746220096) (lf 6912925767) (lf 6912925767)) (node (lf 127008828350631) (lf 1130525564072607792) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 7231979452087373643814) (lf 3490145) (lf 3490145))) (node (node (lf 792726454291169416) (lf 864790091213045812) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833871) (lf 7231799291609604079624) (lf 61030076833871) (lf 61030076833871)) (node (lf 756690505345335324) (lf 8781695136252470034526) (lf 756690505345335324) (lf 756690505345335324)))))))
set_option maxRecDepth 524288 in
private def p34374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44261518ad087eb1aa482f83d919720fd46d15107812e024c64051058d522dfa881c225195944063548adaa15f0524002813f120d408e6ac85691b411b563e386d484db42bc13647b18ca61ac481187b0a1ff412c2ac47cf8f9e1ac287ec03b00ed43ee031804902da437410787010f8e1c3a38ec71d0e0543e60b18340a1ef012486e50f5822e021c03690f38db61f1436950f180ae43be35a8031006604da876c419083a3682874c6df010d438e38387750e794386024804b1aad437e0b38220a1bb05b40d450b78d5242da590c20b1641241e355865b05760d04191470d869212041c046c18d52106420e8d7b20be35e2040c5cd069213b41e84005a18243a44838081027e001235ec03300ad001686490bd0d560d0419182af029a051436086b5026a096403181c121ba08a404690e121c6107c0238005010e1b6c35e871b04da185419990df03ea1c32002c0630452023400250eba0be3692874c081219242f487449078102432485e890721d304fc35583411a320c8c15780e719cd241e04090c90d6a1aac483813f06820c8c1578145026a437411490e919c2337419990eaa1c334b468790e121d7045c40750e981c6039c66386c50e19439e684905f1a15437665580e7194512a601a84a884df09bc043492d806a0162483c13f0d811b1601980548d831aac1a08d1b06460abc360408181024304359814d0292051409f83410d8a07b40f78637120e33846748cf7066618545c1490781ce1c360758c808dcb1ee437246c58e1a434486b816f007605f4331865b03721b1412990dd125a164c2be84ab0336088c8718047120e34b46d2841d21c9241e20f804704a6435c35090e51902348404984812162241c19783952099439604b83332161438e6708cf5012e0ccc20f8004a1c30ccc696492d86821acc35486610cb618dc2c3905f11d20ccc68c8d331a4a18542e6892ca1bf33dc0738d32a1bb00ec02c50db8dca1c763dc86de8e1b00ec0e086c500b21c340f080e7190109be371826f0d931b2438e470d83c231ea002c2530d5209a4858871b000a011c02586bd19ce33bc386905f041e43662e68cf0a1af01840318d00936704b48554081829204fc0408ce301ce3452040c13f02920204362cd1b0d83039c6744081a18243444d9816b027e05140a4814d0d66091411280810d560d04191829d0d8902063548081012e026c3608d2b216e3492362c25900c61aa486b8cfb19c234b40518047083e1b040438d250dbe417c3628d210dca120406b50d7866626424d9c13f0292339c0738d188d83096403186a9083217344d9820f0e1e1b0436e8087012e33ec2768d2c9a83350464183951a85435619190d3827e0d02868c6ab0d52367e0ba8220805f05ac03183f907ea367c6d9802f068e0042867c561070143361398058a1971f1c37650c98d661aac3548247218f092c862c1710441430609f8d3702924302861c03100b11b9e37387a10e0943060738cf8a17f025c85850bd8d561aa410e50bb813236ea85cc03100ad42de1fa83d8a16b1b2438347998f9a1e620d0c707010e1b243714199833200540d050b382da069a858c269215f021c856c71b0f8a1b6a66dc113022a045c66d8cc1215700e403b50a98d52106c20b90a79b52417c6d950a582de06da851c65b0cae1a62850c16f03711eae30e86cd8d9a1eaa84fc03700b14276354860e8d3719cc26c869a82ef05dc33346cf8d9e1f0a84dc2cf12b5426633986baa12f19e42cf8692a12b040c09150938d2619a436587baa12319d414b46d18da242063e486b08f97422428f44858cfe0dfc24245238d62148c84087caa11f1a1c83f508d82b2422e29090898ef21b2e36587cb0d611a5e3388696a10f05642905085a092007a841c671088613640618470a1031f343bc507f8ce21a6a3dac7b50ca51bc637887598f7e1d6283ec6710b6e1a0c34c507b8eaa1d9e3eb87668d2f16dc34b507982c614fa3afc7550fae1d7a17bc6ab05ed1c863df8720a0ef006400d8552a0eb05e410d50738d0212ec06a8486a0e31ef43df877aa0df19b4258843d08a941b6009801b06e541ae17c906982e2086a832c4f720c9419e27c906582ca418e09f833aa0c30d4c1ea505f86a60f7282ec6750529416e2b88666a0b3416474783991d01416682a8e93073a39fa82bc6ff0f8a1c6a17cc6ab05f141561d783971d09414e1c38689070941463d086e6a09f0e1c2b8857b0ccd4136335855f20971ac43c387bf0f9d41260b98666a08f13e420350458cba199425250438d061a72820c40d085d40fe05480c8a07b13e4205503b8be61aea34fc6710d3d14b6296843aa0731aa43558b26a06f171c2e086830d3540d60fb8058895307ec02c44a38952197c25150338a661aea818cc9309da3262817c4a509461a24816502b869a40aa816c34b070d40ae1f883d4a053140435d50278d4a0f1427890258d621d9c811c7d70f9140860ba8218a03f1eec3c2c7cd0f094076352901b84661ac438b87ad0fa140662f9901789f21aea80ac6a5078a13d2809c6650cbe06dc2c65011860e0c344c6486b90d60c1440f45fd888a111c00f45fb8bf617f4043500f84ce1882806c6a705120c4417d82eea01705d40df50098d4a141c22084f0a00f12dc2119000a00b099c11946938cd21a4a801c42508562e82800c37f076d) (ReplayFast.packedGroup 6 0x59c02f9161062d461e09d81470d6a45546b88d73230e462e3198d6f231314ec28d8ac4a30f4554354827d0c1608f46ba8cb1083e017c04383170dc246163d0872ca30734648aa8d14a2fb024404480951a2a34cc6558d2b047a18cc13e516984b645c407e87c9028e01148b487a10e5a0c5a8b8d17122f946068aa8d670d6a1acc354828113c218a43198d930b9a36241ec910b07b945f607e87c9027605140a1804519c233ac048825b22fa0cfc8b581cd065a1fbc8bfc143027633840a28ceb065a051c67a91730d5642c411190bd19ce082c57b517d8286051c67a9173028a33ac12d813b19c2024407e87c9008a1aa43559177010e1b6c3e286d301de328c0118cc9198602ac088811300da01ac1ef822307b242f46788ce707c617348bdccf3228a33e28bcc22304f50f0e0a1813b19c21aa400d809d01560f740088cc319e20f0c08f806c81df050c09d8ce1227a03bc661517780c6017c6739175a2ba328a8b9c6a9082e106c678905f19dd45c609d8145055245b28b7c145027645b60728d1ca2d735dc1548ce8a2d309540b680630d521b843828087035e15842ff860f215237028b3d10115e11c4e371820d0eea1c4a8b2c6290c11458e35486ab1a7a43146b151618d521cac39787b90eea1c0c37181af010e158420f860f2151457e8af8d12a2ab05c48aa515f85da35d28aec6a90d5608e410e515b8c52182a879d0f3010d456636e8086a2af358c1768d76a2ab1aa43558237043d33260708cc898d7198432d86a918d5454e1768104a2a30bb410651338882141c27950fd8dc61b640438411082e106c88e8d24999303bc6704cc58cb60ada3e4c0530f91278611e827a90f308f487e42c18582288c0598834858302c405a887885330a6489987c90cae1aa414b82c114b10a6614c913313c233140a180eb198527860798299853244cc63e8c770286038c63d4299a2661f240e086b50cae1aa43318055006a00dc14c8475159227845508183016a33228a5c013006204e40885133a2661aac8a380ab0222049c8809137061e0cf28a3c7c90382016c0298c7ca28b18ac30546cf8d9e1d72899d1450d52452c3e481c10cae451c4f08295052e00fc0a290a5226633fc68181d1206a31f28a3c2d70f9145168a59145228e34128a5c2cb0f911da63e68768a28b0b743e447bd8f7e1ef287dc6e3010d4356682814319d51f263548727125d1d5e3e687568e4f1aa43558727225e43543e48143228a35dc6758047027634740a38d8f21f6359c11090d1003a354c1ee824f1b12019420b90e4a1f7025c3548063049a452c6c9860b0c1e18442b0826d21f6106c6a985831b0d452e20f914aa29b0f746c4514b849a018c87251498442359a8a2c1432292451432d82b8a293196c15c9101864a440481c5145867644de35486ab226d1f2686a912f0e4e45143e48cfea28b1aa486891450366273c6818d050cae196c35986a9048a07bc19d86991a220ca45b5914d16e545166818d050d521aac19d8329226f440457847c9a25e43540d1833b225e340c86a8d050d521aac3e490d51a0a196c15b9100a1ab44bc0a290d51a0544be393912f0cb61aa435589cf04ea09cc6318323028a05248a282baa25f40e432d86a9225e341489b827504e6440463182b7228b07cc0d98d1118b2165462651378d52273a880c6a922020c445bf512f82861aa48978273139d44be354912f04ea273a897c6a916fe196c15c90390d5244bc1888adaa25f196c15c86570d5233ac897913703f21a646c88ac915b2168c56b51378d52195c14a82d313c144be32b865b0d520a8c15f82c91aa607ac0f98295229131ae30585888e4f1c9c81c47c986522bc2393d145028a44bc39387d70f920bfc6359136a28b45146828143229633aa8a7cd890832364a8a5c13b01ce34728a4c69914ad44be8a2912ea28f050c32d86a90572451c5405145a28a452c8a4514d8b2e2df28a4c6a915b64524187865b0d520adc0f58d0306760ca45bf514ba28a1aa41888b7f22920c3c19d81eb053e33fa8a4c6a919fa417452c81851899451618786a9228a0c445bf914782760cf28a2c143061e196c35482b915b544be17f86570cb61a8435482f105e60a241438adb14b20a5489781452277050c15c512f8cb634148978c7d2276052415d912903d60012897c65b03da44ba8a1c9b3068145061128cfca27f0394675513d8d5602ac0948110a27744ec19b80f719f544ee1118d03045232941a089b301e6331289cc3f900f51b463688726a26f1a843584907a1aa241c45551359a021734685490784c2241c00290d50396075c0f08d39125a3212899c1cb19fd40c68188c7c920f435413086a9029204fc3078341120e15e44c888ab03c60ccc699512b83c636fa86ac2610d56435489591318cb644be0a482baa25b0e6c6b7512b84c242bc86991298d560c8c0d9909ca24f039464351138836105c8895125a24a449c65081151949449e08f8117198944966638cfb023632aa891c0971955445e66480df19c5440e88b9103196144860728ceea23f1aa46b6905f1ad5447635483d907ea0f7c011806ca2371ee43815119838607346415117846208a469d51158d52324c82f8c90a227356482f8d56a1b7011c04390db01ad44461058a70a21f1f5c393510d8aca15a46d3510b869a102a602c4811809)) (q (ReplayFast.packedGroup 6 0x13c65c8117223935560308d55195e009c08b806c809f0184022856921ba013c1ca90f5196d2c3e6908327872a347a155c6a90bf6052409e841f008a018404386e10f421cb4152905f055634ac1cd8d20855709a42fd813d0d6a14ec3548149083e011403080870dc21e8439682a520be1b6c3e286d30d560aac176831516462c5c0ab851b223a15a46ad42ab9b160e6c6c342a58d522434152915b1b110a9635086a90d560bb418a8b1306322c9c19384ed09d6172c6ac8c7105560a943d8490d8d521aac4868d1c811317ec09e814904d203bc35486ab0122024c044809519f634746968d371a3632ac695915d216e3464486cd2505da17342768b0e8bf709a407580ef008a1aa43558cdd19ca33d403085fb22e643f46738221003a05c467181c7121a33e412e917b0342024c044917519d145ee2b08569070e33ba486c0eb01de33741348cf50d521aac87e8ce7044200741ee8cf109da33940b88ce3038e08748b985fb00c2011435a860f0c1615848d681a104b6093c6758ce9027e18ac13a8ce119e614ec28d890c834306840d450fd81d609a467a917319ca17ec0778cdd00c20114354825521fa33e4307860b0ac245ec0d487070eea1b8c04391ad81260254674862b19e545ee0e681d519d2332467b50fd81d609a467a80ef19ba1aa487e8cf122b713b436cc5cd185109a607580ef0cb61aac0a6814b057a33ac66e8ce504d207340e38ce919c6455467382ed0db2069453846d981d6052c6728269039a33a40ea8cf7199203bc66e814d19d6071c671915519ce0bb42fd806104b605046708091008a1aac8ad86d91645456e67c86610cb61aa43558213163e1c3c2c887c720be1b746788419010d3326354915a8db3198432d86a919f216442e6905f19e109a6075814b029a33ac0a08ce1065609a22ffc40d010d09a6075814b19ca17ec0778cdd00c20534675825b02823384048865b057a01143548269035215842ff860f19d233e42b48cef20be33c420c80870db61b743e287c70da61c3c6648ce705da173410945ff8bf603bc66e806119c20244675804504c20cfc89b91a719f217fc88245fb8d521aac0b3816d0442339a134c04501d6052c0a68ceb01de3374672814119c20244134806104b6196c15e86a90e0e1bfc3ba87c50dc61c6c36c916b067e09c489b86110bf6182c67c46d9829603ac0778cdd19ca0534675825b0e0e1dd438187b90e561b646648ce705da0c52664c0ef02963374030814119c2024435486ab043a45741119193194509a6030825b0d521aac66487070dfe1c0c3ba87c50f721b8c38d872b010e0c4c1768ce70442087400e822307ba09a46788ce9083210348bd51ab8e061ee43958316a3531aa420c841d230d4696354860f0c16158430891a50359441612e80450126021c36d86df0f8a1ee438d870304e206a42fc9104a34f093c354860f0c16158430881a9234b415c13851a3844234623e6c141029a34723d9c7cd0f66194a8d0cd8f027e34b28cfc223041946763198280a3371aac5608311162546661768312a32f1aa430785b70c15452635486ab02ce05b48a4519587f201e28c9c023022e01aa8c8cd7522aa3532077c0eb01dd093612b824d1aed463e655913d198d46363548415083236946e091898b06183a8c0cdc122fb17346d751138d52444a8bbc25f1ae945c61968270a2df0a846c44d41809a1aa46a2905f07ba0d346a050cf8d52362482f83dd1b0e00741a18481219e06fa888c48116111f8e1508d9281df03bc07e87c9028633948688ce721fa33c42e687e319f143f6354905f07ba33bc86fc34d072a33b23f1c6a90c1e160c1e18cf7074233ba3f0c32505010f0e35485790c1d03be07e87c90276051c0a28143008a196c35581a3057a45c43f18ce119d633d4048825b22e61f848bb80ef010e328c36d86dd0dbe008c3e287c70f721b4c35f87031992071c671915519ce05b41e18111022644440354cc98d521aac85981a721be339a3f0c143028a1f8c675825b0276338404891710cb6068c15e80fd0f92011419f8ce9039a0cb43f0917e8fc704ec02687e3199202448838d1a99931f8c09d8cc9039a039468d4cc9a2e204ec0a38143008a1aac8b7825b199203946638d2d227a02ac655811100be044c88587070eea43f2885c6a90d5642cc0d390df1a311f8e88587e2a2d303946965161a1be35c2885c13b01220224655913d01c3038466349e1883e42a23f1c9e122de096c8b88143028a196c0d182bd01fa1f2409d80450d52039446887e3221609d43058adf1a6e17e42fd871d8e3a06b2885c6ab14e242f44b1820b1a31278607e87c9028a07040e381d522c2278469f91811b2127860e09161050204ec0e381d522fa45c40a181450cb6068c15e80fd0f92051c8b4806302da46342e6910b231227846a4518d827603948c5cd330c5234da885c13b0382071c0ea917d01fa1f240a391710286051432d81a3057a4584140916902da018c35a86b30d5217348c48daf1b7e0f641ee86332215462612d917102760114354841f010e1b7c3dc8703035e15a407291879a4a417c69051698d6a460c8b491551ae2462c6b951698d6a35246a586332312351a8b0c13b0382071c0ea917d22e2050c0a2865b03460af40a380450d521aac192916f04b645a48c191871a7635248ae8221195a) (ReplayFast.packedGroup 6 0xc4a3f7c04501de013c07b800521a2071c19490ce89071aa43f742ad8d5246a420f8cac854f0ab415387b088fb028c27685c90216143c175848308fa1ec2656c41d028232b2876d05f1b5d433e86890d70d520a963e68d1d1a0a364c6b38d8f027a33ac051915b041f0a9404386df0f721cec3548d89219e417c14e8d870902436a012c04f21a2359c07790d7008a1aa4012816b0022083c1a185cd229943ae0a58b0f81ca339a37fd0ed1b5210546d945fb9b1e052c675426f8db6021a134c04d1ae2052c8938ce683bf363c0a5913e83ab0cb41768964838f09341288d668123021c13686db0f8a1c6c8b88d67044a34fa027c0ef008a1ad435486ab04d217ec0a4813d009e182c30881df038e33fc68b8d531aba444c0308091010e1b6c3e2871b03aa0cfc6a8832d22e209bc0f282231abe08743138d4f0a76356c176851b15d507560e386a9009e182c664862b1abe0ecc6ad41c783be1aa4027860f0ac217ec09e826901de01143558b0f038e343c69680610122075487591611afe0cb48d3816702da1bfa8b0c6a90c16183c330865b199218ac2c68db720be10346d741d5838e013c13481cd03aa35fc6648dbea1d7021c36f87b90e061aa435581a121ba458237fc2211ae1071e0ef86a9009e183c2b085fb027a03bc02286ab038e1bfc67d8091215a439c110801d02ce0f740d080651a15439e86b8d0102da0682856c6a9082e106c87346ff838e077c354804f0c1e158430585fb027a011403086ff1a9642b40d084170836461a856c093012a346c3158d2a9a971aa4355816702da468a37fc061038e2c3c0ef86a9009e183c2b0860b008a198432d86ab0122352c2c9858d06fa417c37f8167001605b4110911f082e13b404386dd0dc21f1c3d086ed0ee6041c6bec1550a151bfe30881a10352104420b86ff1b561f14315871b22e235ea6a5c09100c2071c58781df0d52013c30785610c1601146a58169034210448758cc90c5636e26a5c09100c2071c58781df0d52013c30586110bf604f413480451a9643ac6be8087065a42b413850eb8d52183c3558417083643ac19691a702ce05b4110911ea1d736042bb8d78838f2c3c0e681c703aa35f6077804f220a17ec09e85f70d52182c6be90eaa20b340c6648d10a1d7462c68d4d7d8d52013c305860f0bf604f41348d4b1b0215dc3138d79073635f26a5c6a90c16183c35a86610cb61aac664862b0b1a352c29d8db920be455428d8db11ae613b41768b0a961f077c354804f0c1e15842fd813d029209a4075804521aa34748a48d8f00c2024415281a1039a07546bb8cc91b210a9635484170836362482f8d8683bf1aa4027860b0bf604f40a4826901d603bc35a86ab03be096c127825521aa34746c78d671aee0874664915d0c5609d46c88135196a14ec6c581d50549077e354804f0c1617ec09e814904d203bc35a86ab19fe345c6a98d5d04ae09446a78d51043a33248ae91550c5609d46af8135195e34e429d8d5b03be0a9608b851b1001013e2fd8149009e0226044825d04be354a044cd6104b6364a027c5fb027a013c07b8d36809f02242fd814904d203bc354804f1aba363c68782a51ae20bb45878419083a32b68758dae961f0a946b8816d01de343c03080450d52021c36e87c70e1e084c2e687ef9b5e417c1ee8da5069a0e546ce42a581de343c03080450d521aac110801d02ce05c41ee8d491b5e071c20c81a10ac215a41c38da4809f02242fd813d02922c3c19f804f0fde0a946568d171aa635648828d50a23b0cb45ae4cada23a32b40e681c722c544760a4813d067e1aa4355816702d2452411091631a3235b4882c32d21fb13b45ae4cad883e011403080870dc21e843b986df0f721c0c0a4813d067e06840d38569053a441465690fd1a4a13b48cd51058ac2107c35486ab1b12361c6b384ed044200741c684790a1d32b687e832d195a466a87ec061083e2d748828cad89da35ea3f7c5fb029204f419f841f01de1aa43558cff1a0a33ec6818d01039a0cb411087ef02ce4412027c5fb029204f4587833f083e03bc031804f19fe341467d8d0302da07341969104961f107c04480ef0d522c3c3e48cff195a44d482f83dd1a1235561a683951a0d32b607780450d521aac110915d22aa00740b38ca519fa017c0e381a10ac215a41c38d08961f107c04485fb027a011435486ab00c2021c36f86e10f721e843818773009e0a945878d171a4a34648c184ed0442071c2878019221611e414e80dc961f107c044804500c2021c02782a50dc21e843b986db0f8a1b4c35486ab161e32b42768d6d043a45741119193197532b62fd813d0cc2196c287850b08f2145428d8cad1ad635bc1c5843b0c661622656c0ef0d6a457409a815511092c3e20f8089008a0184043804f054a1b843d087730dba1f1c3a285fb0292198432d86a10d560df42c88b0f18da354c6ac84ed06920f44589850f184a151c23dc2eb05d211fc23d87b0961f107c0228061010e1b7c3dc87030db61f1436986a90d5615a41558221043a45748aa8167044606a40e3919319590aae6b684ed18490a9635486ab077e0f7400e834d044235a41ca911e809f107c044804500c2021c37087a10e5a1b7c3dc87030db61f1436985fb027a0524330865b0d520a9482f83d907ba16441ef82ab069a108485b8b0f1aaa))) (q (q (ReplayFast.packedGroup 6 0x44b2053c0230d6a029c29d814b01c2008c35a80a70a76052c02790d101de435c3f183271af2011404386dd0f8e1c3c08181e50dc21e84396802708fe044c3f040a7809e434407790d70fc60c9c6bc8045010e1b743e3870f0206079437087a10e5a008c013847f0226029c0a587e101c334cc0708ce09a6704540728cc28fc303bc02790d121ae347c0728cab1a321f8468a4d1f99ce328c67187e1a156120e0b5919e88ff045c68c8d1502d608b410640a783ca1f8c6bc80ef009e434486b8045064e021c37087a10e5a008c081802702260c3c0a780a7022a045c23f86ab19ae336428d8b1688ff195c0548269052a031a175c6a907b201e465d84ed197d09a60208039072a32da053c04f21a21f8c18786a91a6e34646968395121a347c04ec34d07b9009e02790d1064e0c3c1be86b50cc2196c0b781eb037206dc2c3829d06260c9414085b70572052c06d853b09ce0e7c1cd8db4804703bc02790d121ae35e402287e3064e021c37087a10ee61b743e387450dda1a8435580230f9202746ba8c6f1ada0d242418d1904d2009c6838d7109da0f4458981070a1e172417582e9014e11fc3d84027809e43440898115199600e48ca8026813b1f8c01187c901de013c86890d71af2011419380870dba1f1c38782ed013a08341118d32813b02743f180230f920bb4077804f21a2435c6bc8045064e021c37087a10e5a0df40f281670fc20e8465647e1a1a20c9c330865b037206dc2c3829d0c661f841894d33813a1f8c01187c905da03bc02790d121ae35e40228327010e1b843d0872d06fa0794330865b074232b413e847b0c66161a656c1f301ee34ca23dc1bd04f60a741928312813b1f8c01187c905da03bc02790d121ae35e40228327010e1b743e387450e1e1bb409e8141013a42a46ce8cf51b8236bc1a380a30b9a041410883cd0226088c1ef806900fa32fa04ec141027a1f8c01187c905da03bc02790d121ae35e40228327010e1b743e386ed013a010401e90a9068733d466c8cbf0146046c082409d828204f43f180230f920bb4077804f21a2435c6bc8045064e021c36e87c70e1e02740b3821323020bb4854409d828204f43f180230f920bb485487e300461f2417680ef009e434486b8d79008a0c9c04386dd0f8e1bb41a1801f013a041408991950e8a1c3c6568daf197e0d2486743438fc6008c3e480ef009e434486b8d79008a0c9c04386dd0f8e1d1438786ed06fa198435486ab0cc6005c1a1835d08f60bb46c08cad21d6050488950eb85da1aa435590eb0296444e3f78daea1d70bb435486ab21d61fbc67850eb85da03bc02790d121ae011404386dd0f8e1d1438786ed01460414089919501ca32ac69290cf8b9a084403483cc9b030bb46c0813d2153198c282865b06fa12ac3558b13161213b42408cf08f93013c86880ef0f92344e89a8d129b030c3c6c08113232a42a408b890d1a6d42a665d8cc109da36562e683d09b030bb435a86ab020a002c106822310ba44e409a447b804603bc02790d121ae35e402287e3064e021c37087a10ee61a8435486ab1aea34046378d6d090634646838d7109da30a42878b130b9211ea683c04f21a243aa134c04f21a234640778d010d6a32c409a811704d233b62768884890704f40a08ce71ae21204276850e864f095c8bb4023809e434435483bf07b20fc485b83df0046009e1ca8d68804735e4077804f21a2435c0228257004e0e546838cb705da008c19390f5027a347a193c50506fa196c3558663095644446764027804e05042414027864e095c6bc80ef009e434486b80451b02052c6878d9d004e32fa6c0c2571af203bc02790d121ae01140728ced19463374013c02721e935e63f1841d083632b66e08141029634dc0728cf88fc70794354860b0c56013c1e183a1073636e2360c0eb19c10a963e691a083cb07941528d77027e05243f18d1a854b013c0f282a50d82360c1e1873b1b020e846bc42a5809e43440f28d6301de340c17686a90d560a946bc905f1af61cec6c187ef8b9a2c9a39dc6a92311003e12b82ed001a003c08583c904250a96077804f21a2435c0f28d6304ae011404386e10f421cb407781e51a06013c8688d6305da0a9439d8d1a8fc70394674473ba1a2358c12b82ed06560c52152c37d0cb61aac331813d028233a425591111afd0796077804f21a2435c02286b30d520a94307860b078615842c186110c7a10843f182510fde04f40a08cad010e1b7c3dc873b03ca0e846df8cf70e1a12046d8838106860f720f2c0ef009e434486b8251008a021c36e87c70dda34246d28d6b19de369c17680a303ca042c13684ed04520fd46d04cad8d6618f46568da51b4e105c6d0902b075a3652656c41b074236fa3f7c6a9054a013c1e1860f0b0603dc3f747e3854a013c354860f0b060f0c07b87e30fdf34cc1d08d208fc70a9402786a90c1e160c1e1813f1b220e846c342a581ee03bc02790d121ae01143548005038e0a943f7804f21a200140e380f701de1aac3f182ad195a33ec68c833f05da2bda156c419055932b6077804f21a2435c00281c7008a021c37087a10e5a04f43f78315195a339c1768cdc995b03bc02790d121ae00140e38045010e1b843d0872d0fde0a8418b47e381de013c86890d7008a34dc8af813d028233e46e090a9010e1b843d0872d0fc6) (ReplayFast.packedGroup 6 0x45c6c48ccf196a173401c83cf07be01e2193c6ab06330bb458943159a6e364c66d82ed0446042c005820c810b34646be8d70805f008c0f280ef009e434486b80450d5200bc09e813f02820204080802508fe0bb404386dd0dc21f1c3d086ed0e5a0384042905f01fe083c18a80a302090c5617686a1055a36bc63884eb20720c5418c85cb060e0a9a156c2ed0d521aac3f7420f99ea13b467840ff9b8213b407f4085a1a200941768cef05420c62017c023009e1aa4107814d0296040401781df20be1cec15680e501090ab667c841919e1077e0a5850e8203040412b82591b0e1cec6c94101a1a2359c6b5873b064d00be017820f0296053401180ef009e434486b80450d52021c36e87c70dda1c3c080905f0e7609a40ef81050016028c10990d919f1077e1078269029a141417681df1a3909a602790d11a0e3462080ccef1ad6361c0519152805f083c0a582690d8200bc042c2ad1a6d00be02790d100460f340f280ef21ae011408b802f082610641fa87e2805f045c042810102061aa435580ff19b6330420683c70782088c11e8dbb15f608446a6802f0e221b0e3dc86c2879b447c20c8d7484d3083c0a5814d009e4344360826906870c9c1a14269841e052c36081030226008c0f280ef009e434486b80450d52021c36e87c70dda1c3c3a282690906417c4868d370f9a349400785cd079a08441ef8069044601f4655490d8206044c0a581e501de013c86890d7022a045c0728cc3194621e468f44838226348408a811719aa32e443c90ab0906350a134c04f21a209a2107c20f121a45a467a490d841e1aa4276850f20be34943f1c0e519e1143e011850e8d83013c011873b0a1f4484690420f809e0794011847f21a2009407790d7008a1aa40a4808105da095c043820f0dba1f1c376870f01c20414005820d0426088c2878da51b82417c8be450f81de013c86890d7008a021c37187750f461b843d0872d0046079435584ed01fe0c54192827b04fe32b430886030b322c7223fc6a9078627846d2918d21d90f0e354860b0e7618ac6d284111b45083e089804f21a2008c01281490102095c17680ef21ae011435480870dba1b843e387a10e1e1cb4070820f1b4a3704696905f022a045c6d78cd9197e173485582230421083e040825705da1aa427680ff062a0cac690905f121903fe35490a681c3008c0f2804f0d52182c1e1873b0c56369c1d98da281031aa46c38d8f20be13b46c44025a23e13b46b8402381c2008c01286ab01022c4a050c0a319cd020610780238102008c3f1837d009e434432d86a90cc6054409f8141054a359c6c980ff19d612ac2408d890b9a13b45f94025804a02040118d790fc603bc02790d121ae0114107850f010e11fc1be865b0cc612ac0a780a12181143e04080ef009e434486b86dd0f8e1bb408380a301ee338223fc14d0687359c12c8d9285d7430412c8269961e3462107c023041e14140a681df0f99083e04086c101ca02043548cf509da33c486f83dc8103008c6bc87e301de013c86890d7008a03440a485fb1ace364c12c80870dba1f1c3a280ff0102362207fc0230d520f741ca834d1b09009601187e306fa03bc02790d121ae011432d86a90cc6040c07f802502a204f409f8141054a33ac2558d671b26120412c8bf30b9a083a050c25919ce35c42408bf8804b0094013c14901ee1b02012c113004635e43f181e501de013c86890d7008a359c6c98d1d04b2045408b8087199e32d436e887921561f1c69f82230d7e1c3c01240239af21f8c0f280ef009e434486b8045061e0c9c04386dd0dc21f1c3d086ed0e1e1dcc01180e1004e04f40a082eb04d20d0c0828cd700160284051820d1986088c23f89b319c608b46514343809e4344176912c85d71aac58982ed19ce35c4240850e84d3044c077804f21a2435c6bc80450fc60c9c04380e1004e050409e80230dc21e8439686dd0f8e1c3c37681e50206335c13482eb196e0d0c69982231a8134ce35a86b30d5201dc03e8017007a0f7420043438cc6196c1be84ab0d560d0c8888ca2996f434419381eb214a0a7418c42eb8cc6196c1be84ab0d56019c08d83432222330a134c04f01de434486b81e51af21f8c1938045010e0384013813d0282335c1ca80230dba1f1c387830f0d6a1acc354847f1a6609a41758d41044642ac65b809d080d3506077804f21a2435c106821102d635342e68d409a67013c0f287e3061e43440708027027a11fc01186b300ce0924699816104f609fc0f986349a670df40708027027a05041ca86630cb612ac011839f073636d46cd846b09c1335e331865b06fa12ac3558ce7222235c223fc65b03d60ae485240e18fc603bc35487c91aaa0f72013c0e1004e008c077804f21a2435c6bc80450fc60c9c04386e10f421cb436e87c70e1e1bb40f286b505da0e54082800b0146083411183a1073e0e6c6568db91b6a33cc6cd847b04fa052c2db853b014e028466b40a788d613a2013c0ef009e434486b8d79008a1f8c19380870dba1f1c38786ed0226029c013912508fe0bb41ca810b001602841068cd304461f8601e807688ff346408a8cca804f029c089802301de013c86890d71af201143f18327010e1b843d0872d0dba1f1c38786ed03ca03841768027021611fc0058269041a088c03b839b19790386011804f21a2)) (q (ReplayFast.packedGroup 6 0x6820eac00d055607546ab8c850ac6347c6af41d58556075468f910c85571aac5368abb0206212a0eac00d192231cc6408569022e212a080c65b0cc2164435486ab079e2b4468f81011aae353c6af82ed0b9a07520e6c65b0cc2164400686b50d5632746b08cf91b52347c1548dc50ace29b455d915f0206457409a884a8047196c18c82bd00de09a433085910d521aac0e6850b0556347c10e802304410c66037865b04d219842c8813d0296142c68f82b7067a2bec2768d5d053e3652037c65b04d219842c8806f1ab236cc81183190fdf0af46568cf0863336ac35a813d0296349429d8daf0a3630da037c2690112196c33085910fde0af403781410632019c8ae8aa915a20404156848282030aa408082ed19cd2b4635486ab196e0f3617683cc879f003464382ed079d2aa632d86610b221bfc03086ab1ac233e46dd8da91a6e457c15480a3013229b41bf90da8633196c33085910dfe438435a86b3080e04d418c8aa91ab632bc68b83e3022e21d2554c6b30d6a101c6c98cb915510c663558d6119f236ec660831905520f8c1768a6280df196c3f782bd04d219842c890e10d6a1acc35486ab039a0aac8ae821d0442101c6c1822302ce01bc1508ad08fdf09a404486ff21c2018432d813d02961fbc1559155056e0cf457d84ed1a9236dc696915d1b4e32fa155c2ab1ae10c660308dbb0632464469b8da787c6023c6cec02921e9366e00a805c9a83198432d8d409b271acc35a8407055233cc6518cef07c615a45d84ad1a2ba08245548cb909062b446ad4aa98d522aa455d4cb98ad2368c65c8ad187c62a6a554cad1078a2a4a037c06119f236ec18c91911b52028c0374023802a008c6a18d928047196c3308591004635846ab8d5d1abe13b42b18aba8047198c32d84ab1b2a2aec554910d004636a26cac4ed1b82443456a450b8cb619842c8800d190a327464890310a15364e8668afa80df0d2401483e3011e01bc00886c38d861b5a6c1c6b30d6a101c1078cf319460f8c5cf4d81a1e601ba441c00d19160df4354808100b200cc01890ef224a220a6bec1c100b135e614f8b069aab0c9c6a1c4ed041e0aa46ae4b0785423392080c6a90d560aa46778cf9198604021e7c00d0d521aac6428c7b079e32720e6c2ed0cb60af433184ab160e13b40e68dc09a8301640fe858899eb00945604cb78cc2196c6b58591196e2b52583c6ab14d22c1c06a829f19c9278632d82bd001a1aac6428c7b191640c44f047ef85da1aa435587ef19ea3702689cd13228d07362e681cc9a3f07f431985c09a0f42e465a4cf589da0c9a676c1d30132068266dcdab0132349266ccd8b0132347266bc00d1902026464a42ab8cc2196c6b58591196e0aaa02ec1fd00b931c6638825704aa354a638cc711acd31ae6c58d8707323642304cc6b0c11335620a873b1b0d330e6618cf8849b35ec6b185cd1b05071e12681c71ac5330e2e68ce6996f35d42b48d4e995b0aa456a4c7184b6353a637cd6d22aa35125f9cd5301de198432d86a90b22361c2b48c1e810b01140424b1f865a2ba2587ccc506762bee8cd8b5c93c30bb41548a6885d71acc35482ea921b0d246ca47e388421ad40a8851b0a7630523e4cd1d04ae346238ec51b18291b6638e80868d831aa48a245cb85522b02287c11719d9142e2b48c2489d71f1c3a244839a9e4574657447f996a45746b3447d9b1614a46c643f58d520f721e7c2a9079b173453743c18282346a18ccd7522ba3302134c6610cb61aa413442eb85d6182a18ac32d15e10bae30785790c7909a6305860f0c5216320f2c1e51b4235ac20680271b4507961be8415081e35b40138daa83bf094412d8d5083ab158c58f41cd9aba3704330865b0d521aac6d28591020315a458f40efa182364a070cdb30cc2196c355859120462c8a050c29f1ab102160e6827120ae42ca028ccbb048e013e11481d4805f1aac3548221003a0f72013c6610cb61aa4868860b0c1e189c2c6400d80a20032011cdc1090233e2007cd71196235bc27690b71ad9003602780ef0d52008c0068d0920be1cec3e4400d80460794077804f21a2435c022802f001a04f409f8141020211fc04386dd0dc21f1c3d086ed0e1e1d143b980850e76003c08380e10141003e354808520be077c013800f0146042c17686d91b11009e67c80271b25077e35086a918de359c88f8ce71ae235d4051810b18520c0423e408599de35ac6c3802781460bb4085400d805e008c077804f21a2435c02286a90d5600340a6814b0202009c04281df20be09a407086ed0f8e1b7418a808681c3041c08480a305da33aa042c027001a053401780230d521aac04280e105d6417c18ac319229d0bae6d48d210dfe104c08b83f481c30214013804f004600340a68101029600bc0f280ef21a2435c02286a9010e1b743e386ed0e1e1d1418a80e120be003c051810b05da45b2007cceb19e2003c6ca40e19b0e0bb4241408584d20032013c04f001a1cec0ef400d8046013c86880e1001a04040a482ea801b038402781e5004611fc01780ef21a2435c0228087004e1b843d087730dba1f1c3a2870f0dda435c35480850212041c00683c105da361c6c9905f1b2a36221e0c6e10f421dcc36e87c70e8a447c68c8d7107960f7c28585150a3610d46b740858d52044c0428315064e361c68e905f022a) (q (ReplayFast.packedGroup 6 0xc4361863d001e0732361c5b900b117ee1948a608b97026c20880868a1f003402b8c9280a335b46bd86b30d560142037c2ed0046077c03086b30d521aac123806f045202344b687df12ea13b41e38d5d010e05b4389450b8282120a0e4c00d0d5632040278c72801f0124011833f03be018435486ab079e003c1768483161e13b4696832d012e2bc41e380870dc21e8439681c8890700946bf400f80ce10840078b0e879f1ad435986ab048e04d41e782ed0906142c2768d2d009e32fa285c6ab15d225b419682291955120e3558d1b196635fc08b84ed10ad0f3e6b18cb11a3235c408b832d09da218a134c00d0d56321c6448c8120620bb458f41cd804a35720e4c29f233102060128d7080df32fc012c4ed161d008e00686a90d56008c6828c7d004a344c110801500ad009667f825b0092342c03282610d521aac360860f220a34342b0840d004a45548ae822119fa32940b381c90399009668586c11a1a1034354860f0ac209848828cff001a31f4012808f21723292012c25b0092074c8734023801a198432d86a90d56008c0128c8b00de02041348d66839b023c0d04081804a01bc0778d531b120034645802306fa198432d86a90b9a073415e8ceb010205043e683cf006201742c48d910aca44221e7c6b50d5232d409a811705462132152cd8b1b121ad435986a9196a101c09a83e3022e21c2040cceb0d5202041518abc839b03bc6a9800d19160df4330865b0d5204f40a58081110607f42c48d910aca307a037c025001a322c35486ab0c1601bc10e822104ea03fe00a805880df31c401286a90c1e15846648d910d82362c6a98d89001a322c683840d22920124030808f03a60682012c023001a198432d86a90d5600940378c931ab203fc15e8cf1055207346b682698442007415240ff80de1ad409e8cc51a4a03fc1768d6d22ba32ec09a81170142214207fc6ab014229c2037c0250112008c35a86610cb61aa4355806f057a03fc0a0826922aa45741108135003a0a94030800d0d52321463d8c9d1902320c63980490552106401481170116213487a83c5108d09a607f81410cb601bc15e8025079e42e413443198b9a459a134c65b057a1ad435486ab026a09a417683190b9a440419e8af086331aac6b08d37198233e415482ab822e20f2134cd4f1962339c68c82a9022e214207fc65b00de0af4012802306fa198435486ab01fe088400e8269054b366c2c4838684d300346428c7b2062172a07fc0ff05da355415240ff9a9e339c1548cf480df0094011837d0d521aac09e814b00de43c402b80150062088413482ed064e1aa435584ed01fe34b465f85cd022e2162152c6a90d5629bc53485cd01fd09a66588d190a1e35c2037c00d0d6a40c464c8c81064e321c8ae81350a1e31ca012c0230cb61aa43608cc90c1600946ac8db100de0af467882a903aa1aa43558d6d18de08740e4827511a1075615481cd8d560bb4538406f9b560e941d78d971b5a0d2c24b8384804b1aa43058cc90d821ad432d86b30d56073415e802522aa457410e840704ee09d457d8269028204d40378b070552338467b8ca319c6075408b81c906221ff2037cafb00de040c428426989da1aa4307856119921b040308d491b0632fc6a191611aba36dc6df81c9008e096c04786d8804b196c0e682bd0d52183c2b0860b0d8201840068c71004a0504080814f05da09a46728c851ab6345c02380a30062103404c80870dba1f1c3768105022634cc13a805884d3050414f816d00921aa430785610d821ad435986ab00de29bc53481af08020f1c383803d0eea1b8c043805719ad053e0a08061001a321c6b78d191a9e339c018840d013201241548d7d0db1040635a86b30d56101c09a814f05da01bc0ea82a91ab6345c0808cae83ab1aac6708cf30202328a0a7cd6f1a32353c6588ce707c6045c1548840804b196c0e682bd0d82008c1be800d029e00940ea8afb217240c20eac6a90c161b040ae82771a65009635a86b31b06101c01282ed054201ba012cd6f1a9e32c401283e305522a320e6c6a90c161b04355813d029607348aa915d043a088413a801500b201840068c8518e6326464a8c8119ae320c024825b082e0f8c6ce41cd82961b0409e802306fa01846388cc5039a09a46ae816d03a909a609e84ed067a2bea0eac049029604f4354860f0ac2332436091611a5a36dc6768dbe839b1ad429d8d6f1a32009438e8d708203045c1f1885481c31ad429d800d0d5640c464c8c951902146c585406f8d521aac5378a69078a298a011c06121c209a437f8089004636246a980ef1b0e45241a4856900de33ac05180e10b9a359c23f91551a7e00a400886bf0f8e1b7439c80870e1a022c15240e180de33ac32d82bd1aa609a40778d870ad219842c886a9221101be6a9826901de361c2b4865b0cc2164435a80d1027a17ec68e84ed17e617346b3847f22ba045c09a88808047196c13486610b22008c6ac8db320461fbc1348db32046196c33085910d6a04f40708c2505da040c6b6888f22ba04d2011c06f04d2022432d86610b221bfc87080610d6a1aa43558319057a008c0a081cd020208248aa915d043a088409a822302ce07541558d5719ca345c2418d390692028c08b802901160044361806a855700341548c7b19de33846718ca31a3e15a40458cf70392) (ReplayFast.packedGroup 6 0xa743618015036d042e0f890d10d6635bc0858d6b020a18d46cd81d58afa06e2085c1f121a20e3c153410583e20cf414040e1a1a2003464e82ad190d000e00786a90d821cec305862918d6003c354860b0c521cec36080031b5636841cc8db08007003c35480230c1618a439d86c10bee434486b80e103e20cf413d826d03aa000c08282e91a55041636081f121860a5a001c2ed04ae088c10980870dba1f1c376870f04224544005800302d6042c1e28d8105560414174cd210732462a155cd47047a32f20eac73b008e012c0a58cee820b0bb412b82130c22075404386db0dba1f143e387510dda1c3c10891510016042c08283c502ae4102136d0d104da35ba153d09f1ad10a5e04c808b1979084e20a840d1b45075612b81f1010e1b843d0872d23320a740e6c0ff036d03860068c95192202061cc8c9a8047003c86890d7001a1aa40118c8b1b12359c68e8d8f03e2105c276808101de0d0c2e687f11106361c48687450f8e1b74043808b218632d2040cd8f1a3a1b043f18d8a8047003c86886ab004634946b682ed067a0cac57b4023801e4344011833d010234b46b882ed0656084a040c4ed064e34641958b5c8047003c86890d70cae196c35586c100461cec04080e1039a07c419e827b0502088c3148699052e075404c8d191a5a0bb42768b1115d20b7c46942978d5634ac6db8d6f09da0bb41958ae883ab021c36e87c70e1e1bb40ea8dbf073236920eac4ed03aa09b66b583991ae5075617691510016042a0e6c2570f9235c46b784ed0fc5038620a83c281031ad429d86ab009635ac6d28da31a420bb428d87e48047003464382ed01c1003e0078cff00463414681865b06760752013c3c7223900962b090e6801f008c0078d89004a0504013800d1916195c32d8d8f09da0a9c15b833b09521af469f8295199e0a444ed82c713f5009e0a0800d191635dc6a986a90d56363c19d82ab039a359c01382210c1e15dc00a81710101073620b8d53001a322c030816d062a0ba40b681cb09da105c127804900c2195c32d86a9010e07340d0826d0dbe158411182290f72181c65a87030c4e26cc8598699052e0afc1648a3c862b354c0e5824f0092003464586a90c22181c2b081a105d3023468342ab8396363c127804900c2362c2e586df0f721c0c09e8ceb054645240d3423b806e015a012c00f1aa6008c6bb824f0092018468e8097047603bc8a780870db61f1438d80250666072c13886110c2e362c21d80f908f9009668e80611aee025c6a98049049e453c04386db0f8a1c6c077833f1b12003464586a91b1e13b415384a9004a34fc0b48333034209c42fc8b58854f03bc6bb86b30c6e364430a8c2a847735dc68e8d530666072c8a480970092469a0e6c0610d521aac20b84ed21622ba45ac8223041608746b34025801a322c0e081c300b200d469f400f801e050401240a18d521aac1768318804b008c32d81cd004a35ec15b80a104d100960e680230cb6120c0128d5d03ab0adc194829f150d073e0068c8720620c9a0e6c0230675013e2fc8c24801f008c19f800f1af6349419681d4801f008c19f800f0cb61aa435581cd02960af40e7821d0442053c11d804f1a2e346c67082a904d30ca4543404f8446196c15e8afb09de077c03086a10d56013c1968097226e0f1c13485c9055631b46728a87054e0ba457b42ab809242c40e18a870552338a134cd611a9a01240e190b0839f196c15e833f03be1aa4355824d039e345c68c8d3719c20aa41e641cf95f601841968097226e0f1c6618047010e1b843d0872d04d217340e78d4e84d335846ba82a92331093635486ab049a455c8b341cd8046073424142138d521aac5748af109da08362e68dc083ab003464986ab16ba2bdc08190f110dd014602880310a1d073e1548a86839b008c19f81cd2172003464090312239073619f86b5026a07340128d2c839b0cb40128101197d053e35986a90d56431c10e4101822e21ba037c00d0d521aac64e8c87190217341768314801f008c354800f0d5608840b8806f02ce00540ef865b027a183c15e8561009e015c0a0813d001a3214818911918f601248cd81a9055246aa037c0230d52003c355822102e2059c00a860f0c16013c03786c30103080402c406f801a321464091072232012419691a6809f005400680571911003e011865b001e35646b6804f027a0af40ea8cf0809f35b40b680491af6003464986a90c16183c19f8d25065a025c02891a7029e073c6d8400f8d52182c30780230cb6003c09e8141057a013c03790b913c101be0a0813d0ac2077c0068c871ac6353c6b88ce7029e012427682a91ae6466c8d581cf0359013e011808100de142a007c6a90c16183c011865b067e003c0a582bd009e040417690b9001a1aac6428c89190231ec19682a914c1053e01886c28203052c354860f0ac2182c0ef814f0c4e0732027c023067e196c354860f0c16003c0a582bd15f615840ef80610d6a1acc3558247026a040431381cd05da09a41068d17009e32ba106c04902da083486e81af039e0aa467b420d82da012438387030eea1ee43718711042608341e382292246021a134c65b057a1aac6a88d1b22d60aac65941cd83be358c6a78d1919ce35cc024832d012e0aa40e791a483931acc123800d190e0724644400f80460cfc3598269079e))))) (q (q (q (ReplayFast.packedGroup 6 0x416082814f03b20cb488190b083b332cc69e8d63045a00a46c041cf839e025c19690b1044642f406f9117044a332a0e7c0df199907260a18ce119d2338c04b832d2162088c11290bd19cd009e03281c101fa1c9c0a1800d1916322463d813b04a2011c19f91071902017419690bd0446009c85840ffa1a21aa402587eb19de1cec661405d828600346448c7b19020cb402e80df18ed01760068c8719121acc89e8c73048e08a44c84023800603f401180ff225e07c402e40ff8046000c0a180fd0cb60ae414c81b701fe017601190d1001a324c643805d0b9a3272070c20d1ae100b601680108047000c09d802281131aa435582208047000c0a1805101fa196c15e8299001a008c86a8c8b1b12354c68e8065039207040fb81fd1a7e36441518169039e082485e847f04ea022c070808901de453c2b281a0839f01946a98c711ace42cc2e6870701de1dd436086e31b1633642ff41c9801a0734645406f80de2bea011c0030286196c15e80230392015a0e6c055039300cc35a86ab2295059e1958a610416254a070c6a90c1101be1e2806f05422a6a040c035206901be6728ce106560a7c5394051808e0124672402381fa0a640a1800d190a324c6408c7b0092096c03282a9001e327420c85cd190e42f48aa915d0446320c639808b005236041e28ac0801f0194024800d0d521aac3608c9519ae103404386df0f721c0c00781af02ce05b41108c86801f1aa42b0860e80070034359800f21a2000c6828d0b18fa3404689873b1a1210540118d0300a201bc0f6833b19fa09141948225132101be6818d050cb60cec09e832919ba0ae415081b7118a05bc0eb8cfc80a3340c39d8d09009634148688d0104ae003463e90d719f6025c1968051038207b48a090b080a3341467d8d03065a0cfc0068c7d125a340c8688d010d6633f41228225113642740ec85791a21008e001800f21a2344c39d8d090d82014468683991a21000e00790d1001a195c32d86b30006008c6458d891ace01bc6bb808103ea07b434c833b1a7e091414a8225014213b40a08d8e8143250c4da82d513050206011800f0006196c09e82b9001a0734645406f801a079464540238006054400790d10cae196c359802301020bb405080e103ea07b434c833b048a0a540e4806f0782195c32d86990d560ca457a82db13d107263558d7b039e3512037c657052a0bb40e4806f0d5635240e7c329044a25920e4cd7f00df13b403740a181020bb40118003001e434432d86ab039e04f415c81c9049a084c050821119e1084e3558cf906520a8453041c98cb61aac15c8afb037a15e40a0820f039235ec108d16f0bf5072635584ed039235fc89588c2839f008c19d40e18006003c8688141039d020600790d10046358c0018329067635b487e81411ae1008e00780e1004602040f2c1f100b502060068c93055a3272011c00f21a2003464381f12186003c8688cb1001a321c6b686b50cae1acc0408d3b052a008c01990ef006e332c6b4840902360a441f2882a81c3003c00180e100b90726150820e81c307c432d8023002a06dc048c13d057102060f8892c80df1aac5748b1105aa27ba02ec73b001a32443608c9501020146354857922c9008e0f880588007003c86890d7001a1acc35480030046322c6c48d771ace014407785cd00ba01640198035006243bc1229103224a207202ec0ef21a2359c6bb800d19161acc35481f503da18dc6c88d3f048a185411289ca80a335dc68e8097001a322c86881c70d521cec66a8d8700960bac30586110c4e36441c98d85006e01640e081ed0121008e001833f001e43440068023192601446924023801e000c19f802300ba0384037410182de066a037c33f21a2071c86b86b31ac635d468c8419012e0cb4037803100b207040fa81ed0c6e35cc30a87ed012101be68c86b5026a0404658405d801e000c19f802321a2071c86b86a90e76017430586110c4e01bc070c2ed01c2015a082c097011632ca070c6b50d661aa43558033006243bc01b91250812215c42c83c510a901be6b18d1903ca35ac6b980970096021c36d87c50e3645c40e081d9125a34ea02ec00f00060baa011d0d1001a1aa43558c87191232040e482ed00de0cb439d8af115d20bac3058c91078a189c5718c9b07f20e4c6474003801e0034330865b0046000c02e8c8b03e2084402e8d89001e43446b3800301de17340068c8b03e2347486182a480bb000c011800f001a198432d805d192607c4108802300ba09b40068c93001e07c40018db321a235b41a190d70d6604146d58cdb0c6a104c04380e1042509b6023814b19e1084e0f886dd0dc21f1c3d0870f0e5a4544109917881c343446b6800d1926059c0b581b91a8a00d4361405d8006008c00786610cb603840f8805d04da0aac108c2a7020a18cc10842ab855a42ec69b426d83e2434468c808b218632c202ec00f0046000c07081f100ba0a9c0f8826d0c660412153c6b50d66016400b8031006e0e142048511086909b6330865b0423161c085c0ff0371017600790d121ae000c07083430d66042c17681050c6a0844136805d0afa0a5e00b838684db1aa435586ff010e012c3f385cd1b51084617681f10dba1b843e387a10e1e1cb4109827b044608448a8816702d606e436180350b9a3532109c2ed03e20c9413b919908f6) (ReplayFast.packedGroup 6 0x1524109472589f604e238ececf07ce3d5a018c03100f11c6e2f984088e3342440cc447b808211ea028c55100a11c5e27e90988e2713fc35d471186ae0d54333470f89f21002386c46d0d7504c609886ba8e1717ac15247078c5209f2381c6310d751bfe11f86ba8dfb13f435d46fba0ba033a37ac60d0c16152415246f38d820dda368c6d105dd1bb61a583848dd717a415246e389fa0a9a370c62d0d751b7e24883848dbb0d2c1b946db803a0dd236cd04903351b4e33886ba8d8f02e40c6801e88f711ac1bb419f803242440cf42f588f60bd2361c34b06ed1b061a8834f0ccd090612086ba8d7f11d418c46b180be36020d0c0490341021612780848d3b164c82c469b8a02419a34cc4ff20c91a5e0a190f08caf0ec482a45d38d46174a2e8c6a30ba1173e35185ce89e31a94278455b8cd6156a2aec66b0ab9069e02481a6820f0184083406b80be01aa1c0c04b070104260308108835701240d541af809206ba0d4c049035106b602481ac81af011c06b43cb80ca0f2a036c05f00d9194e21483e8852719bc14944598cda116222ec66d08b9116e336845a88af19b422b43d180ca0f42177c6a705dd13d635284f489e71a9427942f38d4e0bca178c6a705e1115633684548c13404443545ff860a40122afc66b0abd155e33585568ab319ac2ac45fb8f7e1ed22f3c7bf0f2117963df87628bc71efc3a045e18f7e1c2a2efc7bf0f0d172e3dc87248b931ee437e426f8f8a09ba287c7370e69142e39b872889df1cdc38c44838e6e1bd223fc7810efd11f63c0876e88f71e043b244778f021d7223ac7810e9d11ce3c0874288e31e04379446f8f5a1e7220ac7ad0f250fe63d6874c879f1eb43c443cd8fae1e5a1e4c7d70f1d0f1e398879487871cc43a943c18eea1e8a1a1c7a10ee500463e38010865b1f1c37d43278faa1ac218cc7d30d610c563e886b085eb1edc32940118d7e0042176c6a522650bae27f908285d31a1434d42ad8ce2410a155c6a90bc10a9e3398470854b1aa42f2429b8ce611da14cc67308e50a56339846e84db19cc23a42698d52178a126c6a90bcd084e35485de842319d414d420f8ce21a62106c6710d39079635582f4801f0efc007400d801a44520efc6830d2d07661a98384839f003464c41cd801a325a0e4c00d1929071e0068c9282cf0034648414f801a323a082c00d191103fe0068c8681df003464240e1801a320a06fc00d1901027e0068c7a811b003463b4089801a31ca043c00d18f901be0068c8a80bb003464d4059801a31a2028c54f003d013e2f586ba805b1eb438b4023853e008a013c03500ad00963ba872e8047096c024919921661c0c3dc872a801f000c0a28003027e1ad4007915d026a0174001806f0d561aa4191800f217a09dc3058089002a019409f8149029a45548ae82230046350486080250059008e006802318f5009600186ab00de0c8c00790bd01120054139814d001a0164818400f8d52003c614800f228e000c0a4814d061e083c27680e72341003e00186ab00de05340a48323027e0c3c354800f004a00c402780271a26182c13c8058809f000c09f806f0d56052400783230cc2196c354804f000604fc0a4800f21860092013c05100ca1aa41e384ed234235746b880e104aa05b43608cc90c1e36dc6df856119d90096001814900a2053409f82610d52009c67f8cfb1a1e34046898ca504aa42b4882860f0116074c01240278d6a000c09f813500de1aac0a4800f0646198432d86a9010e009c027c27903fa182c027402780de1ad4001813f026a021c3558149001e0c8c35480270b9a43043058277011a215c1058816811b1b148924027804e3462043c003029a052418786b50d660f1410784ed234235740708cbf05461b0408b84071081003e0068c7b190a0a8c007406fa262000a02ed1470d5230a481c86a902062242027c589218200b60278c2a804f353c65881170ffe074c0e28d73095234ea011c00d18fa32048188c8318e6028c0148117011601ac08386d30f8a1baa007c00d190a321c12a85cd001e3272001c027004635ec19d865b0006050c15c8cf122de09a46c44027800604ec032800301fa196c0a182b90532008c19d802700ba070401690d51a3a35dc023806f1aa643440f681c71ace34fc2e6822501de3354872406f866603f486a804700ca0a6435582a3049e29e453083c721ca088c10590bd1acd00b602e81c10006008c013806501fa196c0a182b905320cec3598afb078e0f1401690d103da071c122806f011a021c68a8d1906520a841128952810f011c0e380fd0cb6050c15c82990676041489e8086811b1aac68d8d630542059a043c0470542037a037c0650286338467481c9065a03fa016c00301fa196c0a182b90532008c19d8afb078e01740e0802700ca1aa435580511af2077c037802d010e023404f814f218a037a0a7c0e3198d037e3558097065a42c4530820b01be332a04fc0030d6a1acc89e823b0811023668d832b150d021e0a18ce119d2025c8bf405d8006008c01381cd0005009e32d814305720cec0068c8b191231ec01383290542017446290d103963212016c33f0286014432d82bd00ca070407e872703be2bec1e383c9078a07240a78d1b1a2e34541548d4b22161c1c3ba86e30d8e021c046918f013e00b20a7c1df02860144082913d039d)) (q (ReplayFast.packedGroup 6 0xdfc2b54d898d2619ec5194d8386d241ba6c0c3850b2135fe5bf82d518c935f641d830714111e1e35187869af7055c6884d7985fa0c2c42c479b8f3615626bbc5df06d21fba6bac30b060621ba6b9c7bb0d2535c62d28c929adf12dc5e04d6d84ee0cea6b5c2c5154135a635185450f0d359e33e89e693e30b244f3483593e20c0441a4cb78d462962363c1950d8d067e054819e907b094465b4049809220f2042c093010933de2108cf699f70c0484a4ce78742339a67cccf919f5325e3398c9699bb140466e4d638b2a1f1a6b0c6ab0222006c6afc6a907ba051400146598ae619622edc5db20e9357602183749ab716e41c34d59869a09b26abc163191d355605a8a689aa718840a8826106811eb635c87ac9aa316ec60f4d4f8b26083a6a6c3650aad06ee0b781ba8fcf1f9c1554d4b83d642920d3c169038a069a6a4c36b0fdd351e27b82a69a8b19fc33d8c5e9a8703d46ed4d418b4a16742d78c4499ef0e6c686469d99d21a7232bcce91d26195c74c4ce999ee33a269fc5b10b5e248a5d7cbe506d62eba69ec16904b6069a69dc81110320dac4094d3982e2066a69bc05312691ac604784130d6134ce2a6801e9a5b15dc1c34d2b82ea086a692c5eb0a9e0f4c10948339a4a20cc4048183103120ce0bf8181106534963fb8803030a1fe2690c16f037d196632e86590cc219940f9817782ee06e268fcdef01d63b6268ec4b50976346e2608bd49a33140409c4d17871e3a4268ac43f08a9344e3bc8526834305a40d04d11a112149a687c52f0d75004600891589a1b34341d383ad1fd534367e683b31fa5018e12e82551f310046031816d00211e0627f87809a1713a42738d0989fa110c1364d079c32387c1c78e1a9a0b0e3c7024ce78732339a681c75708b13406105900c99ff0e547984cfd873a0ea47374cfb99f63f3c1da8fd299f70eac1d68fee99f30e541d0839f1fbd33de1cf839b07423fd267ac25521ed33ce74283911cf106860e181a099e3003c0e34cef9d120f946ec4ced9eaa0e6c7ac4ceb9eca0e6c7b04ce999d20ec41d98fee99d33f9c1da8fea99cf0e4c7394ce58cca1974253458f8cea40a22c5c58f0cba162a671c4fd0f0133866708f4702363b32670c11f022a3b2266ec5f300ea102a66dccdb1bbe371c08b8ddc99b7336c6e5811b1c1d336e08f81151b9133660c2855e99af150c2ab4cd5887a1212667c39b1e553336342820e999703b46fb4cc981ce376a663cdf701c6377a373c0f701e603ac76a40d7835e1b9c06b4cc588d21aea661c687041d330633f82f5090932fe05a84ae997b07f402d41a1849e06820d4c16904ba06a265dc0cd018e32e627f8294996f0ca40f18270996b028c06b4cb3889232c61ad8666995f19d481d4cad85c22a0a2ecc5d919570d6c1eb4ca582be323a651c31508de173a64ecc9d016202d443b4c9d906602cc50f4c9b8d561aea64cc6790d25325e2218c958d1a199a649c369192315142ab4c8f89f614ea645c3650b52155a644c4c30b4a321e1b48792990b1934228855c99071ae4640c135026600e403d4c7d8aae0fa423a878a8d7f01a41f7c31507f20fba329c6bf0ca531ee2fc85470b9d31de07b80fb0a4d091e2f98075048d31ce2e0820e98e3177c3d44c6f8a0e2fca636c0b314d131ae0c0855e8f63150c33587b098d331a476283e11d8131a61f183e51e5d307e341820e97e7035478a80f71c112c7e3cb84ae961f136c3ca4b0b86d6155a583c47708a92bee1e2900895d314042034723879e1c8a568c4f709ae1e021e0c3c121f52aee2a2855895530f142784a79898e29b621f845694d310f425a845694c71414279456f8ade199a4f4c3150d9a186a3d5c7ab0629278618a83cf0aad276e23785d08da31a9c17f86d093970c54366861e921b16a446946cf8d9e115a3b1c7630f9d23ae3cb845491a719a434987bb11871e1436586470ab1220e0ba81b8910307ac080487182de07ac0dc486b807a01ea431c8fb06ca23aa368c20b0da1215e0bc866690ab199c0bc82f8909b1da43bc8520908f10641a48569070120f612d90e8847308e403d4817846e05c410c47ff80361f5c2fe80c88fe31fc472f81d11ef91fc60f181cb03c2390a397c4fb09ae110c39747ef8a8a15723f5c3e307c23ac23f3c24d0bd60f521e5c4ed07951f9601f80cc8fc738342e68e028fbf010c00f47d78a961f5634586668fa70cf409786ba8fa30c6c0f247cd860627ca3e4c9f3061225ea29ec5390a7a13e421b47c78a861562257c43d095e115a3e2c3c90f051efe27b86ba819f13dc14a40cb819e004c06547b98ed21de484347b78bd21aea3dac353070d1eb614a865f20fd1e6e2ef879a86f705f482e437186e2005c1bd47a384ce10ac3d0c5a50f3b0c5436686208f2f11dc18c47958d0a41fa3c9c7570f0a155c32684548f231a34255478f8d1a0ae23c4c2790c6d1e1e18a846f0ba51e0622182a68eff0f3438a47758cea1aea3b9c21505f11dbe0b1833c8ecb1de428f47638eb2115a3aec2790681120e24183268ea7064482e45d78bae1aea3a8c1590a4d1d3e060826c8e9b108429347458caa1aea3a1c4c10d251d0613b8340867f09dc19f46efa21e1bba39dc0c304211ce62e986930e6f1ef43cd473584e60cea398c5450ba51cbe06182a68e5b10fc27a472987b20f741a6903c8e4f) (ReplayFast.packedGroup 6 0x433288bcb3322d22daa802d0050f9d280e50184c706d2445c86651b58e7e0ef28d9c78b08e60ef23a8c4230ea146c633591a7860a45d26cbc181234d1cc61e2836b1a2a365c3ad80fd08de1cc417c51af967a0b7447d51ad887e130c870511f8882447a42bc6ab21fa0be400c8856a23f141c88f82eca3571d9c3c14857803a113442b51a98cd63b528d3c36b1a2a46966d8855ea34702bc2568456a2f7005400c917a819b04cc09a80390199468651989e7229a41ca8cfd16913e942b635190aca3371ebc28f5199861e08240f25195a23a40228c4c4772311272e133830513951d96133826511b513c63b284f0a32745fc53c5191966e0b7447b518f8892199a8c6c7592311462e07e9186a31345fc22b47ab84ce1eaa8c3d06b20b9460e5bf8305139d46065ae8305136d45fe0579090a2cf459c514517d8cda45d28b3c4c322cd45ee0669160a2f31dac3ac8d148f5f11fc3d7403d807a04da8bbc4410a0e41ca8bac42320e145ce09f8c82a2e308b41f647a587921e928b7c16f0b1945b65d1915f18292b5e1628ad6a2d702d453c5167887e459c1e28a58a2d310fc1e284c322cf0d8c211845507d20fe43ad5165887e13ca8b1cba11a3a304c80a8c38a2c301ec09b515f887e40528aec64511d544963519124a20f0c143e74a07a20e281c182894c97931a943518bc8a2b7134c5eb5159827a40ba68ecc13087e2f5268dcd1b0986134c68e8bc29a37346c26491589a37346c5de515989622ff28abc43b0815455633e867915a9454e0868f98a2a30bb428387649477151c2fc85d093c728bc51d8c6f13c5453e0619090a29b28fc2838a32a2972824182894e9f7f22c418288949ea70bdc7a7c13f0265147608790fc8a3326d417689aa8a2f145c7df851d1ea5145e28c85171e9d3d467a88fbd0a363f128a4c2c305ae23128a3c67d0cf629da8a2c2d305b60b0c54251418d4a1a8c613513f87ba1022886c303221944e68408767202944d689c9134a27b0b0c57051398d4a42043b387cf0bca141c804844105da0f1407e8f9920e62a6a89bcc090b26307a89ac6a521021d9c283900921160f140ac8b36a267141c3b29008a2630c0c1848990a0e31344838512f8886136414a512d870a1632895c14d05ed449e18781510669415618d87d10d1a4152892c6a518510ab62dd82aca2470614184904ca19b1a9486650658d164192890c31b0679447e3b585e520e544762f2876a989316bc2d48c48a16303f47cc4fe98cfa2b6a7ecc25321613a467ec8fe9072a3a4288cc2cf12bd445e1818309131544562f786d2a22717c464d51118d56325a886c309130922860c281831141193e390864f0525442e18489d4a21341540f2510786060c244c751058d16153433351038d12139a6dac2db1b6943d6332865f21e901ce27e8072a203251418289fc80e701cc1b7840aa1fb086c17c49f193e2282287bd01f0d2543d60da8590a1e70ebc1d4839d1f9943b639085df052643b42ae50f185862a625d8c679176143be34486669ab3005c6ac50ed86be02bc13650eb8cde2f7c85389a6a1cf19c435586870ccd40e681c8a28a1cb06144d250e186d2437e6498b07960e1e2a5fbc43f087a2fda86ec36911d543661b588eaa1af130c1b48454a1ab1aac81450cf85c22822866c43f11d5431e1b587929efb0c6c0d98f7ca18b0c240c28d779aee1f3a85dc2c512c5429e18490a6a1670c246b450ad860a0c626bfcd7f14b142a621883d8a14f061476a50998d0a199a84ac2c912fd42262408eba9ad31a8c6b4473184121cc27accf590f1522ae0c188aaa10f1f4418d868720a9420e2698bd0979f133c5e7507b863641d613c833aa0e3056468850678d160aea475c66d11d535563368d55063141963e8831b20a91dfe2a287ef0ab20d7c2c9840b0c6a18f403385f704c2173c3bf82349b5f36bc14946518526194483f820f095a164c22b8db10ab1355623b8d54a0b310c429d50578d0e408a806c68b2019415669582b6a0871f3c2ef90418b52324a81cc2c5154d40d62ef8d4f0ab140c601d807e9ad30dac33683190f9e35a423a85df07da08b46a44cb186b232c2811c5bd041d40466a78ed4a01b16dc10745c9861a253a0c3c5c9030d40162ef8d489f330c6c17b4f7d8d160ada7b2c0af1eb13d8639182929eb311dc22e4f5586b6154a3cbc79708b93d1e21e876287af0d4c1eb415782ae2f3a798c6a30d953cae0a281e49dab1a8c2a290fe99471a8c2a28ca287e313f41f88295088a0f72767c6830b213b362d9859f123d3b2634485909d8b19ec33e8ab49d830b3c4f34e5f859e2b5a6acc01f018e356270fc15510c9383e83886928e9f13f41b7874e9c1b10ac29347658ed21d92701c2fd15ed067600b819c9bef0b4c5c24dcb887a17ea6e4c2c3157d3706139824a9b7f112400f4dbb88ba11541488c849b730f343d24db78036005c0664db585c227fa6bcc2fd0616217241acd79106936ce1628abc9b6311dc3c5459b8b3632626d7c65108ad36b623f8526824b120c0924dab88ee116a6d4c5430b2a27826d3c42b1a2136963d3861a9b4712b48474da186d2157a6cec6830b0d366e16882bf11a11a76107869f0d0a1382225c44b0ccd195e34e86569b2f10fc396907b08a936561b487930f75364e02183769b2314943bbc7670eed363e2fc8be69b17))) (q (q (ReplayFast.packedGroup 6 0x194c3d047ad8a0244523d0c9b7061228fa329d091018602bc82e817d17f230a45e68a690eb60f3c55d85930d39143e52c8309139d13c652e830913a50cd64a78a530b2a17e41138db9239d098e892833504c613c42878b710ca62eac527866f22e9194e2878b710ca60bac4d84653a24a2e5c3298a370cde108c60b465385d645f45e3450fa38a2d5c2878305128e265c4e082eb22d22682287c9ff05d6445c59e44f1866a098c5b88c1d1756313460183c50a0e056442642638ca619ac892833509e2143c13187a111da0c541e787ad128629644e78c63057e2b6c1b2905719b216b44974943866a13c4287865304c619ac3d088ed224a0c541e787ad1286283c8b489a69287194c19a84f10a1e098c33587a111da449418a83cf0f5a283c4a191668f5b285c5da899b030a1fbc507836917211e8619a84f10a1e194c1318b7f141244c45078a03168d098e3d687a10cd6449447690810ece098c4e78afb1359098e3359125062a0f3c8408767064e13bc4c98a5918c6302c0c282ed057e03f456d905705f224bc10482630465264e1e290091466250e0c28b2e91db0c0c8a547a18f5a19ac89287a08ca7143c278866b066a449432988ed1326250c18191749327449419a84f10a1e194c4c988ec941f1a1433584ff09b244bc106835f16b1264e3359125234d23b65cc8993141e2e6c33590a7057e16b4546905711d9194e335865296b3164c8e64b2f86ca1fba329c9fb165e2d644c18309062a0f3c8dc450f89e20cd4892850f0ca635a43428e0d05d646c48124e0d9772408c8c8484d897621348044d698cd61e8433581591ad2141c25d908b0a420c143bc89cf0ed22bea6b4cc0b135a0f141828d69229e2f123d0cb951336141c3d047b9815e05f410846538a1e13c432947a383de083a3d0c3050f71194e61582dd1222415c1638ac08a1f0cd48a78e0c89e30cd489284f1204e1e8c287866b224a1e844cd89cf129e0f14898865306be0dac7f089a68f4319ac8928267060a3d4c3d08bb49ea719ac1828f530cd6449450b83c50ca635a41af8fe11451143e335901d1336273c4d6850f129d40763358267060a0c9c84084ef0ece45248a88a591816061417690b320394546335830521021d9c1e2900905a628ca8a4ca17172a061417685ff216703f4846c20905f11e8621487a08f4713c43d189b6a04f1eb43359125166e26445ae8b7f14120f14898865321660d7c5a38fe189fe44ba3d6c66b166e2d4c5ae8b7f1412143e22085072262409a278c66b066a143c27882eb0cd644947f087ad133640964e789cb134d3f863d689b689e30cd48928fe1204a266c4e784f1135940963089125060a462c8124fe197f226dc5cf830502b212ec2148d108a1f143c1758e0d966e2d745bf8b471397131c398450f966e2d4c5ae8b7f09e310a422083c50a0e12ec27843358d56140488a850f18a2143c19a846596e20b4c52743358a1e119489282eb16e20cd44d8cbdf189a19b44e290ad0f3711dc8c9433593622f1c18281590cda0cd2287c5010d564454232850f0cd6449461589d31706318c18290ad062a11dc1e7879b14ba06143f7835f225e0da45f7479b85d6464c5f742278a8a1874113822f0f36473a11ac3bf04ce0c14335832709de08d403385ff062a0f3c3f785cd06be46fc4e547a39fc228fa287c50f0cd6449470687a3129e44c48e347a38a1e19ac89283050f453ffe342867108862152706c4650a1e44947ff82eb134e322417589a7098e05643bc8e0c9fff19ac3d6c3050d960c9c39984ef1ffd1dc61698a3e866b1b2c193873309de0cd2287cb5d16fe264433584650a1e3d4c504450f85d62d1c84880af14f21d6c1e78d7088cb119407e86ab0a02445489287ad16e231444e28c03183a0c14176876d0ee211f4016850f063219bc7ff8a4e9eef0c247bb4fe18cd630a47a9c5a5214d1ee60ac84bb21151eb6232866b01fa44943dc8f530f5a44c41698fe08f7326b44db899109760bb428387b89ea719ac3558501222a3d4c7f09025862a1b2c840802d0e661d9c8128fff82b20cd6133833523323ffa812cc2b05da303a7ffc37b0bfd3f865ae8b531eef40941764f53860a2d745a98b83097610ac8a84cbb8cd647323d6ca33097619ac8a6914b211a2822232c46520d632ec343905d0f5932ee23285011ea60bdc338885701860c843d6cfff1fc1119628082f721fa1aac88a8465027e04d433880191ea6005483587ad20ba32ec1ff90d48f5b140417b90fd05f205e4355911508ca439c09f81350ce22154341827f00320374695801520d6144c34a86bb20ba08041ff80550f5a278e16991488f5b181c8a68a5913c63dda232c5011ea643f400e8019089a118423290fd003a140421d83dd0f5a10028e7c5450ba147161818309130d3ffe1698b709fc347144ff4f779fc23ddc2aa8ffe93c7278c2fc8a5290ab1aac42a90fca39b1a8c8258c90a3970b0c56551c986d234528e3c42b20e1305e60b86a320e1471616389dca3870da486651c186d23224029842b236946fe2108402a2cb0da48b24da5885616946448da4a23b0da42d2843f21bd276e18a854513b5121e88e848696af2d5c18289b0a37b0c240c29179a06a1f3a8b2d17922c946ee2cc87c6a3730d943f781851305467e21e90de9407280c8cf916912fa130c8dbc3690612) (ReplayFast.packedGroup 6 0x429c76049c195b60b1452c49bba176253a3cdc8c1058a2342093c9bb11da12ec8a98127059e2b6a093d153024e270482e817d15761e6c3c54127a2a619d426285a30b56270439889cb20ba41ac84881270eba0b3c56f49cb91ee13c449949c1859e2b024ddc8ed09762fac4dd8a2921d60b142cb8aa720ca2f9a4ddcbeb22a62a9c269867d0456168c2d58bef120241748359091024e1d72476c4bb0cd204ac89289a911da265c8218d7e93630b5451f48ed935223b489286690f9e1d64170919316b923b68c189a9230210fc262905d02fa16a447649a985c22d1a4cbd131229512ee0958c53025627544cb84bb025619ac8a08a5f218a319215fca5f170a0afc57044bb8cea265c09589a91872347482e817d20d603f425d8c3d09e22e848b191ab1a9112ee09584bb187126be2f7840a9353265c09589a8935b0dac7ac8d4893533194616843f0cea272c5dd84f10976319a4cfc4490fad265e0958bf0932b0c148e149438592257a476cabb115746243c547b986d61e843dc845c909b32243dd422b86f6194a113c66b044e1b2c8408ed50f4e0f3430e8225239d089e11387a70f0a1e6455d822b239d1dfe20083bf0efd17ee1618ab28a33450433585190a8a27347bb8c268a3317ec1848519109a25822fdc7cf063217ec23e82ed157d21362fd876a8f4319ac35190048ca71a4c80f8aba8ca31e143ab8abb0f72115a278c5ef21a90bae34082ea890f0b8453a42eb81aa0baa17ac18511550bae24384f2850b1154131cdb10fdd04ae1318c310256098c61d412b84c604ac14289bf0d0a1514351866b237a291a142c4f10256098c1758653050a26bc4ca8651133d0a16342866b050a41740be9010850b0bd4142465189961cc217ac30509960bd2278c12b04c61aac280911511da194484382e9135213c44a1884d0f42061434285450d4619ac8bc44f194862f4c18484f0928728d41618ab6909b213418487a18f422872328c8ed04c619444a282d31309194647682630d56140488a865116c60b4c521465191da04ac1318651021a3ffa328c6510d4619ac18a83cf128606146b88a1c89e3061427848ed8d56140488a812b04c60bac32988ed132d26a64d789bb0f42267a4cbc6ab0a02445461f837b128719ac2d28ed491db0a1447689af0f4226ea476c30516aa2d8c3d0c43f097513c633586a31aed12ee2d283690996437a095c5450d46098c25d908709e21e8425d82630ce2461c84880c30256049c64d83410bea18bc34f84ad182a2e8c3988bd68f43098c25d90870f421a8c2a284f0909b28d418489ae89e319ac60a89bf148e13c418487ce8f431aac280911504c64174848817d015e030c5ff8c3f17ae29a43ad83cf1576358c2c98c1f186d12ee13184bb0e59147600c851c8e5b2d9c1698a468ca3443488044f1958a2ffc4268a46897719ac13186510f4213fc25d84f1215a11f48c5872c8f43453c32882630f4213c64d7899509e2267a3d0c2630ca212ec33586ab215a11f4369872d01fa45cc17b472da2da2f5a25dc4bb167519468a782630ca226fa357c4e10419194613185010d5644545b3918701fa1404351866b215a11f461f905d02fa08d45eb872d182913c64d484b50e6112ee5a484b505eb2d543988b30850b267c1828b3a84c70bd413182850ca6421c52782c3159d0cd61618aa285eb449413182850ca60bd4843833509760b0c56d44bb85d2151433586850f9e1c8425d9035030a250a25dc545136e2f340c280b50ca10cd652c88ed147d0a1617a8263210e0a1419a9125180630745278acf0882141c33786cb0d5d0a16278866b05ea098c84386ab224a1e8427f89ad0f5a1b2c3e78761132e26c427f866b0a8a0a1425d9134932f30a42a28996935b449433586cb135a1d8461489b1981645dc56d49ad8a8a19ac36587cf0ec21de44cb82850882141c25d90730a3e10ac56f4285935a0a1455a4997936e2b04142c185050a40d432f90ec8f43449433590870f9e1d644d8866b0f9e1d642a287a122d6265a4d8cc0b197e2faa4cbcbc5154e213622085fb850a1a042fd47a197f22b045e682850d02372a278c66b05ea098c84384f1196e28cc51f84410d961d848d044f18cd60bd484880af018644944268bf9163e2f3217ac26305ea194c3d084f0932716b402991b318d5251e239878a8f43098c17a9087128e1e824a1c685041e0ba42c991ad134d1e86329850f0f4223b634282e9041e28a42c991ac8ca71a14338918720ba4244107812702560d0464d81f90c5e09f217ac2f5066a13c64e28309149d0cd61319087230e13c482e9091024e144c1a08081183a300c6378ace85eb098c8438653109a0cd417a46af8ec241ca278c14301ba006487e42f58a1e151447686af0d5a13c418489ad12c61104142868105ea41ca278ca33142e11041e2919523410cd6329884d0a1e194c426826311da1aac280911509e2421c19a8943128f0c241618962928728cc4f3844120e61d843c285a515750cd64a1828f129e08ac6a88334928722ac1848181118122ae455894e91db141c8a68309135921362898263210e19c48c3905d212203f40a1817d015e04ac061812719360d0404088ed109a17d4317869c91db302c6378ada909b1aac88a884d0a0e0bb43b58759095e2fcc553484d978a303c53c875b079e358c89b8aba8ca7)) (q (ReplayFast.packedGroup 6 0x37fa3c3c12702c64484093878709ba44f23bfc0a1059a08e43bf8787824e13ec28ec1630a391dfe09384dd14bd1286253814b09411cce2a28c8a8b5719f456f42cd8b560b3411c90ce8e630b6c4f845ab85b60b36166812702be049c27d851d8efe14e2287c4430d1a043442a44f389f61aea25dc32105ed098e086812709f61aac895815f04c50b3609380a109ba08e451a42c586960e22142c205004e080211cd14f014103362cc8c5a814302848a98239050a033425d84f306d2143c8664239814208e4142812702c6033433a91530eba13c416282cd059e257c54a88cd0b56365a166cabd059a243a162d153024e058c3ae8aa1059a23f211cc0a122a60a1406682390a3a0b1425d451d95ae2952162cfe90b4636543494239850a049c05080cd09f61aac33a87750bea3fa44768a03087e46343b58239015e115c23b87c30d26168c72f423982c613ec099813901fa298c11c428581420334142915320721cc456082c5147d11f621e8902850b4174086906a8143033405082e116fd028614280cd0a3a11f439980a1132e470a050c691014111f623e851d132a11f406682850a3a1ccc4d8447d819a147423e89830e6310fc1b485a921bd11f606682850a3a1ccc5ae873108fa0b6c4fa447d887e049c27d84310d46265c23e8a088e670b8433a84f116ba1cc459b451d968e0b8406644f39b6628e2142c0cd050a26a2249c9bb20b90a16170828517050bae2248cb306b90a165bf911d16b9098e09a823989f61aec1fe8c8e846b17e46c540cd846a03341758263050a2734613843f04724504598428584c6033411a82eb050a08e60868238850b450414287311332265459a448b8bea1aea142c66b138226d45ce87cf0f421d640c287b91479098e11a80cd05d6049c4d28be9171e2f2c1e2826308420d941f4874b0bbe0a143f74263971e2fa45e583c504c6058c6ab814b07b20dc41b28f5701ce3cb2131cbcb078a1514351866b168a0c141b283150f0e0f3c1fc91710fdd033611a82eb091603345f489cd184e46dc52b40cd89161ccc0938bf1019a10c4616843f06d22e5c13189d1030a296a066c12702c6147427d8d570a7e1414249814b019a13cc07e91651b9228f2279c7d10636272a245c7330cea13c42798be9139a309c630848b084216941b48d15139e4692245c48b184d13ce3998bf1024e19d4616843f09f61aac3ba816309160ff468c80af08ae1d6c1e7836906f61fba245c43f024e058c27d8d570a7e1414245849310aa03f4279473397e21ccc4e68b7d132a309a399cbf10e6617bc355858f185a281c8e1426384c63452399cbf10e6626d488e89d08e6745043998305165e30b2399cb5b223a2e02175cb0f024d08d611a82ea8473049c0b184fb21fa0be409a801504720d02175c10d024e13ec83590fd20ba45ea11ac12709f60bac11a81630e6610c429d877f821a44aa399cc6518222fc4633843d172d08d611a8c6488fb06142f7866b11d60c541af83cf0efd0a160be818520ba289a11ac6ab13aa30445f8843d046a17bc2c78a5f030a0da4142423593aa2e1418291410cd6049c27d8c6704ce30b485686cb08ee11f43998457015e288c07e84f5046a05f40c2821114bd0bae355812709f64454369851d1156215c8438b5901fa050c4e982ea939f10fc22a875b0d9a4334117c22f0c410bae5f589cf1816318c56d843f0d020da42d282eb01aa11543c985050eb61d846ab83cf09120fdc635837f1e6624bc2dd8c5893a7049c45584fb0d5644544e94b59824e058c27d91870199274e3528b59087e2e6c3418b9713a52d663388bef17221a0c5b148579156215c5f58b7f132a273a4e9cb5918b9215e355812709f6445445588571732274a5cdc3691a9e437a4e9cb83132a274a5ccd11d10ad2e5e1b485a521bd215e355812709f644545f786a510ae1a0c5c8c9a7044e2f9a42bc1270ce213ec42b80fd0d4a19ac4d38b47178a42b4220847d09ea08d40be818520ba28a2455c6ab024e13ec88a912517221a0c6148bcd11562fd4610843d16b122ae45589b6972319c45b1c10d10ad22ae113866b17f2309421e8d51122206042d390a7157622ac51f44f389e61dac3ac91c896b30da42cc90de96ab0f3c6b14b3197d22df45d9830521b12cbe21f90dc94470bdc8938132844f16542fc8226825713fc15341279446454c093812b059e2b3a511c12b024e0b845b8412b824e04ac62944bb9ad6288a093c4bb024e04ac6204b1f8d4644e257dc6890cce29a62a58d3289770b6c25d4a43a20a007a25dc12714d2290c25d812709922f5a521ca43024e29a68a78a469487290c35284bb024e19ac5eb8a47137e10fc8c687cf060a2d9c8a982cf1589290e0938c148977049c09584bb148928de0218375146300740cd44bba29e12ea507c2cf12ad049e5078a3122a6049a28cc2e31181049e09389e7059e1462518c519024e433a507c2db0a33049c0958519146e415457085fb8586297a28cca0f0256049c51b85191f3203f4352866b1822297c7bb89d48a3328dc507812b024e290c07e8a3101fa17ec22085189463279488f8a3094870c7417b4a378256049c51acdf714bd283e0958c2c824f453c0934a03859e2af24e5cd2b057927065ad8305136926ee0c68195003d23b61678aa0824f12ec476812722a6270433489bb0b52) (q (ReplayFast.packedGroup 6 0x244a6edc6330b8d35860b18538999308543e84c758a862782617cbdd098630ba5e7c4c9179d301e43d80b510712aa605a8a5093bb085410b819a926f13f46cd493184c234ca389c6730e25243e335904a84670bfc11947938f2635ca387ce2f073e3dc236dc0150db51be64e6801e846b167411a46f793122dcc1058aee80970114023804b1c011b5635c813489d72b5c1a6800287a3410426490f6873b2b4427b84d700820a521a4c441155109be2a4890e84af13fc136417588621c3a0adc6050e4d051e60384b517c9046e32f82b6822b088c1738218821306cc10041078b7a1a7a072c66d0d950346068811b022a3b2a068cec7023e3d12052ceb31dc6045c76f40a3814627740bf895a8147060c0c0893680bf017c49185a51261017e2d885ad189d000611d800108d6017c045c0e701ee03e4703406b8ce61efa02fc151000213dc235853f00be13dc235853f0ce6358202fd02b0292000a000c0f101ee13dc11d8151000214ec0a58ddb0476034466440018476000407e8ddc80032b44376823b000203dc6f44001864a022c0a3851504763b4c0ad86f90daa13ac865805f061e03dc0008529029605d2000cc751be240ac20d8deb069213b41e881070212000405286d100d5017e192808b028e145411d8ed302b61be486582570146017c2948175073e039476c41759bde03a46ed40a384de028c083902b02ea14a437b8def073a37ca37bc39f07423c02137cddb07423b6a12bc14704763b4c0338bcb0296017c815888502eb05d41d08df109da37aa0bacf0309da3bea02fc1470a2a08ec02f80f71be1017e02583250116056c37b805f083609bc07b8de704a2096c12f82571bca37846fa8de302ea07cc2bc81b89da705447698149067935867a98340810f35840434f538d760fdc7a841479ea6051c1fb86b309ee054433983411ea31c0c21b414789ee08ec08b81511ea211ac29c8673028e021c35d4f5382a213dc29f846b1ea308ec08f81171bb90bc614482f09bbb03dc66481431bb93cbe0788cc89da73b4c0728ddc999305443738cc89d8317b44c145178a2e3d4272fc175036d0e361a9838c9cb706640808e0d807e42426ffcdff16ce05544374dff82b2054c445451f883e104c28f4df7a17207fa6e5c5f10489372605480dc9b73141c2904d038ec20d7c681458d8a960e0c2c64db38b46368e33588d30c86190487f4239897a08e23ebc6750fad366e3548d978bd61b4a6c5c75d027e41d26bfc1b3056916262a485889afb0c7c19c4d77a0160802699c545079e11bc69985589aeb010c59749db8cd6276a38fc6a702aa0c0468843c387861c7a0bcc21d043205e41094d718eae1cfa37ec5ef0df935ae14382fd05e135a61ca8fda9abf0cdc1024d49816e11726a2c6a721251b3e36786929a67473c0be82090489347e2f882770c6d34761ec85ef21521ca25adcd751af9136e34284da921f17a45ad47ff80ea243a202c01d0ffd100e20286b90805346614f8d3c907b094487d86c91079211e2b4884721c606b2667c66b0d95230e33588c2997f02cc3b14cb7808241b406444db89b608323a1c67b0e8531be1708a8098b70c0436546f1887e02cc22b86f119f5309e266908294c733e473a8a631d31308606c8ce4982f03641c384a697eb036415d4bf39ff63fb41d08e9693e3058c3ae42bf857e45144f84bd7827e000a5e9c65d05712f2e0b18724978f1a2c2c64a5784f2295a3f2c139026a02ac3f24aa195422e125e2c4950e212f0e00f810f05ed2f06346918e915735144554ba185c62e6e16788c49733281c09c4233841608ca5a8c10516a202225c8c6ab09e52d8e35386a3164d2c4e35286a716252d6e30282aa88971a242254b59828e44aa5a8d0bd120e08a407f4b3982e2087a4f2c2cb05ae2792598cd1f01e6038c7034ae9826a04e457480ab028a01040018b2f869a007a28cc2db0a312bde17f82fd129d2ba600e8d5e95af0fd40014abd8576052415b4a35946a2752550cb2b06222b82542ce5b1f3a0e547cf4a6387263a0252bc4350c79295617f830515ed17461e685d09473234446a831111d128d6632820b1655288e10c82a4940f02e400f4a038932123c33349d39c16120474249cf8846149a28ecba3078a3052287c50f0a392736346844a939713fc2fe801f01760a9a4e0c9ab0992456a4d8c07515d10b564d882d5146926c65c282db14110b5616a90ce93572fc42618c4093534554349499d884a40024cac2d31181239e47382c705ba233a473ca850596239a47ec2e1150d1e4606d87908fe323f40f1c7f103ce078c0e98e34930713ec369495f815a199a487c5010e3523f64608d9b11d121562118854915719e4604485586c6130c7eb451d91562d12287c4cd10a9098e0508263024e13ec256851c84c7028426a88fd0ce6098c28780a104c6243c25f8c10921f368c05048fd814223f426689a891fb028447e8262920713342608bc48f73132c3dc48fd895a423c3c3868d064244223c3c4cb0f0d23b63949046919b2fb425a8c0c915712d45a8426384c6135405044bd899212f44ce4855897a2ce2131c855057e19c41314857899612fc5e248558cea098a3dcc4bf17811e1e25f8bc2859b41a40f24239934a12d44d540a1824e0b340b19121014208e43bfc2db1d81028616680a10f0e1dfa3d0cf2f199e) (ReplayFast.packedGroup 6 0x6ae32f82b88343380c1d38e8083131a1c89d417183e60cea092cca7195204920b6c5f10be610da045c08b199505a627382a6822b09cc1a040e98b52157a06bc305199d02660628210812f007c2fe836d04ad02562f585f3024d020e2f989b0810317e42a385d080cb2cc407680fb1a850186315827e808f417c201403582de042a012c5770b7d008619b827a8017177411040098afe16143334007800e3aec0a58ea10016371c0048ea5008e3acc07480571d72005c36f40078016371c0108eb70102011c75980351d52104401380571d4e005c01b83871d6215841d2800703420092003c0211d6e02040238eb3006a3aa4032806101063ad47518353028605147508eaf035a001a040c095013205b2024c171046e086a023c1c3004300d475480491d7a074c01080471d5a012475e800b1b8e00d475480811d4e34640b48eaf02923a841518097035500860058dc700123a940108342812f035c04b4021806a3aa40a48eaf04b6050c751800b1b8e011c75680811d4e05a438291850e020cb40248ebd00123a9411d8057053e0cac0118de9002a00841898eab022a062204bc5610ace0e1c7594047806a002c6e38049004e011c13082008093002c6e380091d4a00d47548ca1193e06bc756824f012e01220d7c1fd0c6609f40d3c43b203210da024c00b1b8e12a475380091d4a00d475480e71d4205240a1814b034e3abc7518ebb22360184024841b035e3aca0d3c0351d520524757829f034d06be20f84171d7e3ad41a98d2c835318ac21d403583523a94004813d006906a6023815101ee371c0fa81f101ce3af47568ea10666025c0a4814302963abc19c8ea31d7601840d48eb70822146c30c883d0fda1fa429d86b90c7906a602380f71b8e039c75081f11d5a07d475e823b00ae005c0d48ebf0c2a127412f8eb28353011c07b8dc703ea08ec75880f91d72039c75081a903ba3aca0d4c583092e0e2a0b6cea50012371a023c05b0016371a01ac1af1d4100963018ebc801703dc752813d0839002611d8eb1001209447594009827a3a8402d8009027e3abc0f88ead0542011a004c0091d7a3aa402d81c1006a06a475c823b04d63acc0128057004e3aac00b80211d4e37a40b68387070a158424b8cf51d421c041968189044a3ab4151800a84d708ec7588251801207761c98ebc8353002475e823b07523ac201ac23b00123af4758803507523ae201acebf006a3ac40048ebd1d52159402d81c1004e3a9c6f481a9074a1c2475b83c70a6a16d421a86911a1500d675880091d7a18443098eb707523ae429a843a801300d4759813f00123aba01ac0351d5207d41c0801700a9035e00b8056806b016c09f8eaf03fa3ab414f813d008e3a82004c0351d52002402d400b801604fc757400b83ba3acc00580d683bb32f42868ebc81af32f475e80811d4e077406b805b0dd207c485a8d3d1d51011e02381af81d6371a023c057002e06bc3958046835f1b9406b81ad88f20e1206bccb51d46039c09d8ea4808f09441948316804b04fc757813d04b604ec7508ea30552011c37480250d9242d40d38ea702e2020475681cb065206b4189856105ce183410c8611044609aa023ccb5001711e402b8017070900262548ea7038234643829051053e04ec09e85750e7a3a8a003c0470552001c87490db2236002c0d74007800e002406b473d996a3a821c0c57d070d0d0e0738ea082171b043ef4035806a3afc2bc81f5021500d665e8ead006a015a0e1c3431d6d00d611d8eb10aea00d475381c31d5207d402d41c383860e042b4873d216a06a2301ccbd1d5915d609e8ea102824222286c23b09390d0e1a1839b1b8d12761c98eb0883b03ac7504343871e08ec758425f9d7e0e141c38479093a125c2b08ebb1d72107c0a48eaf04be180c3cf83430a1a145421d843503be338c4e043818ad20d1420e83808adf15d42b74c838bde320a701ce031cea0e6c7eb4e03871e0e547474cdfa0ba424463fc03f01911f3663f82fb0f9931fe7018a0893eb27d416d82d3166927d64fa82e1142931e663c8c7f01d6337a63cc0f701ce31e26f1c5f104ea378a76fcb7916460c4456a4b1d959e2dc41888b1c9db7125424686669db326444b1831112f5388676c81bc9997332c71080eb1e25332e07d8cca9db334841034ed381b61a342524ecb9d96204c05a88089d9702c4059893e9d8f14042004e3381ee03ac78647eb8fd63bba1f2ce331df20f9475b4e3387ce0f8475a4baf975e3112717c34d06ed35ee1838d7a8b1318142c44e299e560be26fdc533086937d605a80b310751afe1b286be900320040ac81550ff9200646e81531001331e5538b0506222d1a584cb09156a0c445a946e78dce3cbc6634df387360e3c73c4df1874a3f9a6f7c44321dd10a62148526896710f425984569bd710fc05984568907120c67d4ca38cd6328a6e8c5f320511746119820b0ba21c52686c593074234326e6c68704193386687863c8463159c74340a599c20292114c231045237341128dd0845308a41168e2a9bd33a9c2aa8eb08fc71f8c6fd4dcf9c66173472242319b9e38a41188e469bcf43dc6484de58b520f426f1c1910489220e4418659055537862c881d90425344e6448d129bbb068c0ff4a41836616fa4dcd01f1ac525162c885c2914322e45208181128905fe45089b902fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa616e82d311791f7e218863c8f970b845b447c385fa1b2a37ec6730df91a062418680868716741a1401189fe00423dbc3991be51ece3398dee8dcb13dc372432d89f20cb23cfc6a90239080634482008f2f43245a841758bde05d23c9c6a91d811e1e13b8dca8b1b1a242c6477d8d2222aa0adc5e902b50e76221839c8ef7361c00186a920bd1dde2f48a228edb1a0c6c0476b84ba211a113c6a3044d0bd614582f4833f004c0cf47678cea32523afc4d50f0d1d2e2d48ecc873f00fc84241a18342380c1cf8397072239ca0d0c1a10e960eac1d18e7e8e973f341d88e6e834306847e74749818202ec534473d86d613143c9472b8cd21f3c84985df0c86322a391c7850cd2322c32386ca8e3b251c80347098be21c4a340c709024d06962d6868106fe150c0d2856c8e1317cc86a470588461bba380c6790b2e424a377cd4d06ca46ca374c66d0ec51b9626e82a68dbf17446c146d7829a1dba364c4fb20f119563368cbe8c5702cc367462589f635820c3c1870dad180e2f98c9a8bcf0c1c3e7449d893a033a2f2c3711de1178e3af84888bbb19ac2cc8543209635322e8cdb10aad16d6341907e8b070c343e7457589f24162292c5430b3215aa0d0c1a11fcd147621b85368a37156439182928a1b317c63385f918c91426306821289eb134426584bf177912a627e8294893b456429c4293850e0bf41494189863606247cc417782ee0aea178c1030602054c1888cfb0dde0bc2242c4dd0d3d120e2f590d488f31a9c14487b288eb0144375432b86563862237c36906ca2e3222fc6250d75109e05880b510c1107625b85070f95106e20d880f05f6203220dc30505fe214a20bc30d060225e2208c66d0f2d0f8e73983e31ce10fb66348f2c87970f2c1f688f087f31c441c24019802a006406443ed86c6218a1f5c0bf017229a21f4c0410de50f2e1b4886286cf16ec661436187ba100a1a4c41707950bb609a803902650b7e3e786470aad09660568dbe823b17b436941198fae290a069c3010905019e01c8078802313f408c811d0022019c06983c5185a13645fc40d389fa046400880670822119c27b84ad01a63104211825905be0f646fd8fd506ca314a16fc3d9188205547b184330eba34dc02d8e1c84b331040aa912502ca2e146bd83d91a45034e27e81190022019c208912508d213dc25684d917fe0554211909101a628ca090d091058628ca033cbbb09b22e52008c119082211a427e84f7095a11e42898011173e2eec5d184410a0e05540338a9b20e617943bd8db880cf2e8c0aa9091142e02c47738dfb1dfa0b5c21588f720ae2ee2008c11d08f21044892845f08d213f427b86b5095a19cc03384e7002230540aa8423212228fc069c66f06163442008c479078a110409085070a1230dc2a3837f0cfe004427a80fd02062c5c0698ac501aa12243b08799211a174a069c6871f32439c6ff816519563d743888388802319fc1bf85470fea1fcc3b5876d0bc617942f3846f091208d42e785d301a6035461f8259158a415c48e80530b420ee41dd856d06c20d9c2138010824311041a4876b0ed217943bc8485186e108c0aa852480cf0474208846709fa13dc23c84ad09ce048428e8c3106ca0b7c1f483ed084210940338069187e26fc2db825102ca0f646ff871c85bf1514341874b0bbe353c6a64121884605540908c1d0a8a0d946a8891100a616b41de89470aad04861e285071b22402208ec1190822119c27e84f7095a30ec5da8c2918ca13642898c0b0846055428384410a4a1de43bd87690bca0bb483980fd02062b6c5938f99189a05941b28f5a8233104489284fd09ee046461d8bb5185219a40aa811d0ef21e143b482cf15b6048460582df18b62c9a16fd1110a82322c6264121859e2b6c17682e101fa040c5bf8f99164d047625689ce8233046427e811d08d20b6c090411d878a11a408e41198232104208ec2db212228fa08cc11909fa11a45d585a9023a0c2c090d091142d04763348ed502fa0b6c1088a1682334494234811d0846046420d8c1c823b13dc35c811d0842109461f8c310a8a16a41b28d4d0f061e2c1e684750b9e0fb42fb80690c7226fc13a8277123a0b7c5b3411d89ee04741f483651861047633483f9062a0c2c8488a46823319a489284fd09ee1ae425684231af604642c985af0b6616a45b88c5114ae249208cc66902320fac08e86450d26424c3e181211b59047608e8d11022e2c7a08ec121023a149c3bb9014823319a43a5874907f21ef43b3877d062a1a4c29381190c8a4052208c89109fa21d427b888b084622141e284ad083a1044449441d89fa21d427b888b084622141e2888d083716a41b2854518f9104626c913310fd0fee33a8ad70ccd0f1e215842517450e062ce85a5123d0d0e2cc85a112410ce66a080cd0b52167c62140cd9a820334627432d8caa196c81d40cd9a820332074c0e90b5243da194c01d04310c5e262909286270fec37042e78be2320a154c0190026066a14fc5ed042a0922135c4fd2229097e2f7901684b71aa43db42518be209dc31e424f9c1a4172112c6450c821d8a100c54b0706161a0fec5f3049507c682e909106760adc01f888083bb006c00b80c6838702cc05a883081c7038c76b80f31c09038e07180eb1bd906be2838c0e835b06b478a80eb1c4506b607b80e71c11) (ReplayFast.packedGroup 6 0x298417f89529d570c1c1828822859b4174166814520d50b36166905c9cff417463fd091055231fa737d16f202524e61868301127137a63518ada9aef378c0c882751aed2ab633d867d1559214e56881dd10a534362f98716995b0b3c656498d931a37a2017cc071bc600bc001449d8a221272677c67319dd339e6868ce71cde0e9473f4c03983a141c6014b9b85c22e6a576cdd72121261e4c38b6b04162bb24c6c98d0b523aaa752c30d130d3a860ae875c95e705843ae498d9b163a924bbc98d05f60c144bb498d931a0bfc57948378196001a40fc81f1d420c3441b4eb38c921152758c30d060e226a757c31d05993ab61868309104d25c617d830512e13aae13482cf1d530b8453e4ea785922dc2752c2e3059e09a42d488ca9d47257c064403b807600fc09c4ea185160c2440f4e9d84e643e2631c6a318c514e619e814d0a71220622184d71101382618f8e08982f1a3460b4d6d8e8204fc6b64e85a0ee257a40cc305060e20625dfc4cd09822efa691c6ab1a4538ae4c382ff15d92bbe4c482ff15dd389666f89cda0ee2732091c30d0245380e6d8855c9b970b8c6e5441b8836380c180830d12c92c6600e801703350b660a182b484d30b642d48268915f0b6c529459f8d4e2c62134c59f188d05e60bc82688b6722bc18482fd11310b666f98de90d1616cc18f8e1905b2387682e8e5b056d386618f8d6c9c1b07241d2814e9c13057419e433f863e058419f48af915e0bfc44a42d98b520b62702c6730bfa1f5216cc92505b2293a4b7c30512dd101600b8404857b0c8415e814305ed375e0628dd69c070c1c20d45b39be60b842d94dfb8d7214bc31a487f940e4242429c39d10a516ce2d9887e90a70dd44294df58cca126c5e34df3836637c63458abc9bd316a46f44def863644ec7cc4ded99be006406c8ab29bd316bc6284dd7817a007a32ac43d0ca9372e17088de9b8f1a8c6264b198d462c626dfc1b1031a080a6dcd09120ba06340ca87530cea1aac12c8db915f60fac2a480bd1b0d36e612c90ee9b5b26ec6c8c44915f5361e82e819520d642446bdc0ab019135ce2fe8cbe8c5713343154d7193620a9a6b5c6050f111f7e2f787de893b110c27b84d7093915d627d81630ede1d040a681450aea32026b4c0750a0204d236bc5ef0b1d189636b8624995f13e46574d6188d24242092c0690249326e33589e08e131c2464d4d4f808617f264dc67309fe326a677c44315f50f9e1368211088e11140cb818f003d0f8e1f680eb07c30f8c67783e107ce375a6a6ce9901d63d0a6a1c0570405290652082069a6b051409f8d35194a0ff436a4d41828a3d3a69fc1f90c711b3e8bf86ce8c07180c24182629a7b13848474d378cea096a28dc1850a3534d621b8ca48b47168c1b58d2f0c86191458385569a5f431c6b94d2d815e0842693c30f1ad5348e33a825e9a33133432a4cfb8a02366a67bd08f23464242124c5f300ea0922498c6cd126218721bdc37b235133d60c8827304221af41034ce5825e0d02667c0510ccd1ebe29387af201d332e09d8138998317bc81e4cbf86da12a2503c0bf140d0f8e1f18dd28a8f0e547c142358a8e08d265ace0b01ee3c5a655c0eb01ce3892654c6410c921b3a653c5eb194313e43ba4c9f89d2068223cc43d08f1326e12d8126992b17bc3ba4c8b872a3d7a641c12f0e811b7e1b485430dbd31f60618256972b030c5ca4c698d4a1f3a0fec07503f9316e3368f46989303ac79b4c3b839638aa60ac5b50b81303e0738e18980f17c43ba4bff8a863d642ad4bf989ce022a5e0c5f90c35252e2a185950aad00f6020803c903f207c185894a977b0bfc1808820977318341554929925216842d68c449253248c2cc89288f6f1edc7498d691fd52e962868fca97473de40e88e5084a3164c128805e8f6f33dc3db8e84972b13fc14d45cf8bf2173c30d48a19f963eec2e68f948d8f006c30cd0910d8e41720bfc17f1141184e30986191f492e262d28b2896d3312462585a518c12d468a68a46883f0c7c19e405f80be16a469f85b312411066209841f08323fc2598c3931be12c7e7ef8fef071e3fd20f6c1ed12592c5e1508ae095671a342538ce50cc61be23ebc66b0cda2f7237ccbc10df1103e78f8f270b9a3c921acc3590fad0fb663483ed1d860f9c79c440d881e104c2068fe48a6f14fc0a08536852729141498b1494871a9c59549d393a63a7251dc1910421288e5c483691749203e407885c8b9f0f842e747378b361cdc51d480d85fa203250ec2f513df23040c08183129d273e15781be937f26fc25a84cd156526fe54e84c11549258616d894e8c2b3fdc30a8fa0929b2584161894c84f7052409e833d04f526c6222844713761cea4bcc36b1eb22c2a3f0c01b07e9101e20387e108010ede258906f1ae20eda48fc5990a863532478c4b70882141c66048bd82aa131c37848ab89a2132c50e488d8d4a1a9c4f7472b8b521caa445c42b1af522062888ed290fb37d443e80b1145121fe2d488de90c70e1c672419380861b0a0c5c18b0326007a407c80f10dd211e0a0884690a7110c0674847888640bc067483d980e02cc0588a26901f0c4442840e581ca1de433683630846130c2088527023e0fba3fac7f51e9618547b347f58c32184c7a647f39a5e34d43098d268fdb30f42638bec8fd31fa447282d71409)) (q (ReplayFast.packedGroup 6 0xb3c0fe812712a21cc415e86a305c229fc3808a7c83fb19141678731057a26340c8827503fa26a43dd875722aa08440578aa714da2adc55c873d15191cce53d8a7514fa1cf45394645931a0b3c39882bd0c8a0d7c75491551bcd18e65f0891f1715121e74280c8882b10ac5e042c985f60c144b340fd92fa0bfc571406783220844355898d0f761e14648835f0c8a09d42f8824b0dfa019a017c02f059e31ba017c869131a1cc407e88670d261f0420a87bb0f0a1ef4164802f0d4619a431c8169090e4104883895a8c73219c42e8de5090d05a60c885f104ea05a2189c5f1153e1ccc6998a890bee0c4c31c42c9859221a68a3898d0d261eec3c2898d0e6203f41678a7f20ba05f43e38a7c90c319d42794645936231f2017c731059e21843228867131a1a4c3e084150f761e1434886691362030c12b835f1bd22b6c6488a7d10ba00bc4ad83050d9505a6122824b201637da017c4ff1362030c017816890c31914433898d0d261eec33482cf10c20b8454084b31e6121863a9873090bf01346ee402f8ce613dc8898323005d21765658ac7159208d455545ab8b56054c70f8b5e8e131aac38446038a02180a3a5c74b1251202e13b880a90b30bfc756481d8d52329a40ac43119811f5e35a8ae88c7f19a43eb42df8cd60b7a069c6a701a51076352841c844b18fc11241198cea0462408c6a313b5202e0fc8e5a8ed307cc4414147977e051a11ac67f046919161e887308b5721940ac888687a313546f986450ea61da42d5898d101620441e882cf12b60bfc5354811941e0bfc1678a649017446417f82cf14dd1da68a787688f03010437d47698c8a16ac3a9876906020c344bd476990ba0bfc41146539b924242328c651061a0bfc42c465192ea0c0440e4645857a1d4c5e443d187a2191487042bd89aa0af225ec0c30f010af615e87530b56263425e81270456453c32944bd8ea603f42d5841b097a194215ec4d50ea603f42d5898d057a106c115872f0ca71b3c82e817d12e22aec329878b0c8a4622367c6cf12fe0bfc57246cf860a0bec4b442bd8ea603f433a86ab097a0af482e819520d6043c6d6462b93420c1459e44bd8d5623f482e42bd8b561d4c43480fd0d5618ac4c6905d02fa206432986450cfa438424340fd8b5626343a980fd083608ac6f982bd229e12f2328c80b059e12ce41f830d12a512be5308301107d11e65b08b41095e2d3a15ec97114ce1a4c3dd89510836194c2a2817d0e7612cc23c82ff15ca0af457344798cd242544c0847912c912ce20d8a670ca605f439d86930f76254418282fb212a25ac15ec43d0ca108ae115898b05fe2bc2115c30505f625d207ec4d50b560af43a9898d01fa12cc11582630ed2451c59e8b4b087a1b3a3b4c305213512ce8a7822b8ea616ac4c6886910320af44059147045503f62d582bd0ea6263442f88110142205443091470d261eec3ab876916662cf425980af042241ac07e915f16ad21863a985ab057a217c40883050142426a40acb6b0b560c144a148118b560af44c688691032204440a91471a5e25fc1868860902b0c1418388151a76467c40942bd8d1606cc15e485fa29e1d4c2d58811103216ac3a98869131a217c8a38ea586ca379a42fc5ab0ea6202e18283070592202a408c81110be0c344be4811860a0c1c408486f9d5621bc186899090d33a944c5830d10d13a9618283071039299e33d867d228e0bec5334b8786d20d9454480d5170d39ae7da8e6b072a3eba715c2210491318e1ec800295f7182c2c84af98c1608022d5c7531be616aa223c447088a26ec10845ab8b56362c75b49bf86d20d9457c462b8cea110c568839d017a2bea2d5cdf30c5616ac631898d137d35c605e8cee8c5737cc3154b0b8c163b2247ec68b03660aec33a80d9133e26ea315c62b1616135447e8bc99d5e417247ec8fd1792263476286930f761e1482e817d15763a9a585cec5131a2d8c4dfc4d5212518ae3158b0b1b7226fa5e4c2c916fd26fe5b1898d09aa26fa585c68909ae110c56880bd09420e0c24949bfa126191433e8fe9154e4384567462b9ae21a444e0898d0c56049c5b189be8c57263458586410c921a8c5e4862b112135c626a8d710d561ece3d9854d8a9615345764d71931a19a45b190930cfa29c4562842b0e3e453c4284d19818635c2585d0930c8a19f45538d1910a126fe84986450cfa38aa420c50f059226fa3b1c6690f9e177c36587bb0d26190c322867d1d4a121c585876301662102752c67d0c8a2a7c68c88489c574174848817d015e36cc3748a9e9a03111c44dc445092518567df83090606226a309c6130c2912f634884bd060a143a582c12712ed12ce5a584b31679269e5f58b05168e34044d34d9f828a04d26a3c03b127308f403d482781ba37242238d46901324e440482ff104d2bbe0aa8526955b367c102497395de0c1417d897292e325c4715498995fe2a7c5ec89a11a022cf2433c6791559165e16782691d52165c433481990323a94432486784d20b3c1708a7e8fef3ac43fe83050fed206e4c4881b060a219a4c4c307061a262244ac89506160c243fb48958ff20c3444a4ebd84f234861038d2104092bde0a6833c95d70bfc57547c995ee1f2275dc27b067a3ae60a684aa9d6f0b3c47e4eb5829a0524251463b8c76352c2c549519d6a0c1417d89509d6b) (ReplayFast.packedGroup 6 0x38fc7c3839b1f15004e0098027068d19165f483631765151e29a82e4865b32ac65a404b8a8e012a0c9c64517d5004e82e81930322064c6c380130f722d8c3288beb11221954605419380261ee40c9832d0d3e2da4590432d8b8e064c60a869e8327417473f819709ca138433a8193041e307c32d832d21220dc4064801b15e21ac61c482e48327065c27286950b821ac485288f306ee064c1a88afa91e742442708ba30a6a14c427280130d2a170435890a5032e23b433a80c90036182c3b683dd0cc232bc12088f29747139434a85c10d6242940cb88ed068221e411f86e709ca23b400984e10192006c33a860b0eda0f743308caf1a1e23ce54a82cb07c623ca54ac3e315291ac647683f9057215e415786b0946328c41bb4b6b88160f62009c013169f009c82e4b4d9ed6039c7a14b4b8716298a5a0c34b0cad2c9e00d80170191079e74c8fdf074e10ec7fa401383ce004c348875f09ca2634590c8ed1a99079e00986910b7e0f442e340138026079c59082110df613943af8017008200cc57f4b21804e004c476875f09ca079c032803f0192006c1bb8aff870a298a398c60b0b15079e0f3905c86e710ec39841e783ce004c0fc819503de07ec2df837302c20fe432984e508760194064801b06ee1cc61c281a087f31a2c18f82b686e713946be86530115079e00985c6805715ec1fc40138cea004c4c2802b183e1a7c107865b20ba424401f869d0192006c1c48af10e620dcc17241d383ce074a578cd0f0a6a0d0411f873283a729bc0e9852c83cf079c0e88ba31f1e17347c44aeb83c2076c0e88f6c959309f455cc535068100ae015905c8097012c71e402b95921a0c83f84e100562aaa3dbce9501d63cfa358c6750ae60014848895f19bd00ae56480130c161a0c83f84e100560cf429886b10eea08fc13e46b18d06198400188ed03b20ae46a58ece805709f419b802b046f0524373402b846e065c11f82230d060abc19b88790cea0324476801b06ee00ac0ec857119e2257a015c68320fe138433a8ecf0cc2343c65083db00562a341e58e32855f0cdc33a90a50ae60abc8488cdf12be018e06f80e7013d012e71b838f1c7100ae02587b7157214b453f83e1071e00ac03186b11d0d2b9e73085cd1c8d2b2600985c0951b07442a3c547074e0e6c7c045478a8e3e123dbcdd31bb20e3c6ea47479c9e3a6c2e68e8a8b970e2c0d0452d9b9e38ea1a4c1bf04090d1e10880330df5004e6a88675151a004c661869f041e33d430386530cb6361c82e9091032a009c59c80c900360ddc1c482e50a6a343c2fa83f3068e03dc0758e33075a3c5a1a3ca6f15720e4c57342e599ce1eda009c3251aa2070414587531b0e004c847905d0ca607e40ca81ef03f62ce43038341212204ec064838b00360ddc0d0852d086e0f741ef82e501f60d160758cff1e6d0b9655c83450e8e172c17283471c0e0e44700434781da0a8c71f4345868e0e441a28e131d160d2474b43479cfa3a0c708834706911f8e3f180e70546385255cce491cf61734738401395721af455c86951aa22b24009801709252ba60758acb0f412b9e73e8e870b9a392a572cc0f0f412b8e0b0833c95970e9c1ca8f3495931d4c33a807701921bec056907703f2199c563c79706752ae65468211156f07e4555c16106812a7e1bb801b19bd2a3e020804304212a3634e8a8192fa417253fce951d1217347264a7b8b3a16946234a6f9d1a39442e68e9e94d733e46794909897e2422376c6ed0cad299e332865f1cdd29962fa8077080529860e4814f071e059a507cc6713b716946294099804e026402b49c788d642424d8c4d1097e2ff24d0c433131713f468084a9054e0db405e8492930b1b1449682108c2f10cc0d046138c263ff47d186171fe926062e0897d83f225ee869833a92eb352c82e41af835e30fa4b7c13f0e6525ae212842b151d25a659089c68ddf1094377496787921d524b2caff041626824adc3691eb2324a4a8cc4102aa224a4a1c20b134924c62118bb6835f06bc6154929a3361882476d05d212200fc81f48998afe0aea443c887098612c45fd48879ade2f42441c369234a360a23dc04108f621a600d80c890cf1d4c2e3485d8d0e1e0618f81f08e7b1e0410847378cda0c541e783690aae1934475471f88561c7a1dbc425076d1cce13e83408e631704107832d1cfd19164488b270de230a22e7c5950b37150c4bc43b786c60dfc1db417587ba05d2262c4f9086214da25cc43111d912ce53487d4895f19e433d8b4c862f089484943138cf612e484942df8f761ef43c282de84eb1b3c262827505f625ba13acaeb130900be26a82e1059e00bc17188c484970e0c124c4e9094107f617d83051131020e66e8b2f0105019e18581830ff900be1678c6f059e019c01786a30e620af40fe4067859e019c39882bd131a0b8453e8a7f1506151433c859b0bf2379c3dd87c112621e6436685f30b9e29ca0fec2e114fa12cc3808a7e80cf0b3c017873105c217c40c8827504960af433a86a3131a29fc53e867919321eec3e090930f0a12bc6bb80670d56324c189402f859e00bc39881fd05c21cbc53a82bd14fe19e46f28a7c83fb1cc415e86a3059e263432281fd024e25441708a7b14ea29fc33c831683fb07f432282cf0e620af44c6819105c22a0c53f86790e6e1ccc104824883fb))) (q (q (ReplayFast.packedGroup 6 0xfe42e1838905ca01e65378ab880030034009826b07e2010c4e384f70dda06344c58aed00f217d41a687750112000c0008797066e037a376c9c709ee19d451b9037090a017c02e877507ee1bb238cc1b307f10fc6009826b001a42443588719019e340406784450cbe199483f84f70cc61dd439888c7214a44b41c486532122031402f8d39130217d41f887330c0e050467c88f30f71231e2e3898b0be91cc6067865f2122031455e816f0bf91c66006826b002613dc84880c509ba1c644638731067201744c287748e63004c4d8826b09ee424406288c70e3200344ee82050e6207645328cf10ee927760f58aaa9363231c009871904d613dc84884dd001a1ac44c041d383a60b2c54a498180be01743ba85f51212100a463c013118e194c38c826b09ba14d44c089a186720cb24c0c341001a09f432983d1141e0cb2463c719002609ac848800d0d62231c27b82e503b2100c2fa87751c1a0172463c26b0a6a107a38cc01304d6137455b85c68d6321e48a1426b84d6417232cc3e3118d159e1f18a9888c7341c57280e706e73414700426b86e6362c1b9801304d6139c0ea81cd0dfa003451b846304d6139c0ea800d0ac72c6457f446386e6004c13584e703aa073437e800d1632357413585c3001a004c1b984e703aa073437e8435212203140cd897b0cea18bc3ba8463209215ec0d0426b86e641f413585bd20ae3af2135c37320fa0034009856320fe196c58c826b21220e240628375086a06822b1c373001a004c2b1820f0cb609ac848846b163210d483e86b084630cb42b382308ac70dcc83e800d16320e241b9800d0ac6004c3b586950cea298432c904908c21c6232cc19b018a42422b1c63312f50dce00983730ac626040ea89b113420ce42df86591d320b1467449b18ac626041b985c510ce0b142e2843b0cad26062b1837313021a7a2b1c373001a004c33a84e70ac606540c6897b03f2083c32f865b0cba424457684690d7617d4235870d130b2424532470d87160fcc1ae45638026003421d83730b821dac84880c5033600743584373802626141b9818d1342158c3868b4115d91c3600989850b6a07541b989a10ac606340f783f915da0d2c1a68d010ca607040e686750ade0d1c2898481890227740758f3a8ac7004c00689850b6a07541b989a10e1a06340e6867513620814680854d15da158c542c00906b926c601581a08e1b06340e685b50cea07ac0fc821b07f2194c4c58d4d0bea42443868b690cea1cc40ec89d30e8e0eb41d94373930a16d40ea800d06e6010c2da805f0b8e04041fc86531a990dce4c2800d00264244062819b003a0dca4c2c00d09ce35444c2896f92de0cea0e5c04b03962a3472b8a85071e39524c2c00d09ce354413e476b88d61c62006d05d1ada004c3b5800d0ea619d42e084850e9601743df823f12f524260ec82e490e31354484476b801a063c00987531ada17043b581d915da0d3443380110be62f823b5c76b12f5219e34f86588023139c85180108ed7004c3a9800d0b82063c11f887119e2004434f8659058a1dac21986568ed70db4576465983aa2d2a008c4e71ac21b4a006c013002207640068d6d032e063c576801b069a17f406784dd0ea6219c02f805d02324294398400d8022004c0c78aed069a25ec13b88790019158e25483d8801b424411f854d03b21d4c33a860b0ac610cc00690370b0e162c3458d4a801b0efc27384690da600340a7838f0391158e27e915683cf0db46eb401192f6004c3a9867504ee08fc0088c1f00be01743df81e7212208fc33a870c83cf307c273805f03ce075626a89b0836f13f4204401184ee004c3a985c70d0641fc4e3801304ee08fc3a985c70d0641fc0c781d5036e33c400886d283ab1a0c83f909107f2118432c81d506ba375a009d05d004e004a240ce811c0e3a6c74b8e8b09020a8c3b54013802625ea2a3c5ed1b81004e82e8013130a07e40ca827911da151c0b084e50876195c1c2801b019201922a3cbc1002726140fc81950026354434f869d103a42441b880c900360e242a38bc8846308c471c85631c89159e19680f701d63c3c2b38f06979326140fc820f212206540648013067a09e4139818d1aa2197400d831d043218343f34b2f86e22cbc38541a9886606a469249dd873631224c2c98513b921568018bb717da215461e49dda0ba2f248318af113b92f264ee874118fd277682e8bc90026424401f80c90156277417c49d393a60e2a5f0c43305c92f4673b8d171d052f265e48bd10ebe139402f8b20855701441554bd180261a7c1078c1f0cba424401f8bd109c20324298879f05512f461a08733102e17b45dc4bc99792418c00988170b8e170434188ed20fe0cdc27086950a620ae43cf8d4b0e0e17042a48ecf03b209325e4c5c70cea40dc47680130e661a543548675032e17042a48ea30dcd2f062728bbe87673f7c7eb83b31ce92efe476808a974738c47ba839b1ee50106020837695f736042e14aaf86e20682009c01320c62aba009c01304f22bc613b8e7e955f004c3ae87411cfd29be21886311a1e0f6467849d383b20e142c08cf10e2115962c5819b003a0e12118c565046123ce5378e0b13a60a8c55747b99c86390471c8e451bf214b42b18c048ca300fc36c425584aa097472941e183c2072c0e88e5c83c338fc0f08f7a868f) (ReplayFast.packedGroup 6 0x19600080650c4a424406184f5017e423c329905d0b6a1a7c01d85c1038207bc0fc8341067604bc08c8d9b0c0e10ec1c5814d034238bc1a3411980ca00ec2da80010c4a0a9c21985ca80cb0004032914f0c4a07540e683c300860ecc01d837700360d3c1f0811906720f9e74c80f71a9a04f47b543e187860194000914f0c4a0754329804306ee0d2c1d9803b1a9a144c5f98a0f0b5e06ba1e1c065151e000439d83b30ebe07341e183770696195c1fb858e8787019400082a784d60dc436d80c30e76353c15343b38076171c00080650c4a07541d985bf0e32194c547898b0d8618641a7834d20ba07bc0e081cd0cea15bc289902907ee0d1e240834687670004032803b04d6171c68c837082f708740bd43739d3203dc7b54065800218940008b950ebe019412a803b0875019600083730076171c2df87190ca610ec0d081d908060194096808a86e7000401d8373086e1b221b9c001172a1d7c01d843304aa00ec54085c684ab0ecc12a83a5074e3a6212ace8f075a3fd201dc03b000209541b98a8f20fa453c270837106ee43e43b787ad003a0d34678831f037d0dce4e384e484ab00ec000825520fe196c3d682b1a122030c1b8425580760004158837301861cec12a82a686e700ec3af8371039a3252158c03b000209ae27f850106e100ee158867504d6096c000803b20fa453c270816313e243e43b7831f037a29bc0a6853a8077000427284e701861cec12b816317960f9c331803b0dfa01ea158d05d00020ac434f914f0ebe35b47508562856309ac000914f0c4a13d40e687750c5e0a960ae834084e31b840d0426b800213fc27d84e1000213ec28086b904d6295c1358d6d20ba000427f84fb09ea158a135c00104d61d74097909084d7424482e800109fe1ad433a80b9017e04bc1a087410c662c640cd844d209206842bd838884ab198c222804300971bf41ba40139e7a0e9c79940119cca0e3c733400180260264009867500020044025825b0eba09e434c404b80964172071c34d15d9012e00880130096038c0c68aed06960db421b909108d6195a071d05d009600440008013032a063407182550692081484880bd0d5219d468080510cce0ac419d42558022012c0718205031a00040098d0115da09ac0ec825484d7152435486751509038e008818d0096000400980e303b22bb412ac3d3086e0b92071c01103d621e40c680e30002004c12a8d0115da153c1ae838b0a9e0d7421b826b0d720a54273816115ee14ea135c67513a61c9a12ac5eb036d038e02580110002004c82e8485041e307c49b80e3031a10cc32f865d15da24240f3c38b06b9012e82e897d0023417400080130cea004412d804b08da4242025c0110026000435485e900d619d412d804b023a0dcc848860504de031468f8d38823b358434f404b8022004c000811d2122031402585c31a7209ba025c6750096096a08ec6750026000435480110dfa17a4035843504b641f40258b190712068433a8d6104b5012e13b86990e8100460008013009600440f380e300861dac51b805f05522c6469c881d0bd60144152838503aa40ac08e41e78026012c00880e3008600040f39090823b33a474c40e3938e1a7a008c04b00260954329800101c6017c0088b19023a42941c2826b07862d2c438827d03c509ae27b8a6707860a5208ecb1909ce075474c838519f1004635486750bda1efc00881d51a99038e02580010026121434f893708664244234879f163209c2025c25500021aa4009804b0b8e17042da80e308ce0472025c5c704aa012c00085c101c742942a48b190eda1ccc09f87070675012e00982550ca6000435486750bda1efc2e385c1126e1b4c2a486830b6a42942348de10aee10cc289829d00962ba41518bd1035e25ac07142558002004c848824f04aa171c135846b03ce093c72d8a37033634e41fc85eb0aa20b14152902b0cad079e009846b0d5219d42f6818f0f7e017c0f381d508660dd474c834b19d109ae009800104aa171c1358b191cb60fe41c483730e620f0e56482e486e7139c433426b849e000435480130cea17b40c787bf0022219c2a48e0484ab424484784690f3e2172000c00120b9072e31189448137100c2b3400d8fc603ac07b8f111e12173478c400180020034579826a810b03ac03cc3ed10e62bf44cc8b9d0416040c782400d801a00041358079008628dc03b809a80f309ac04290a50002004c27b867500f2033c32f86630cca111483f806b039644b41c48b4b05ca21c438181e28397188c57d4079800209ac00680132122031404286530cea429403c846109ba1ac412a833b0f2e194458c82710b8615ec02581cb11a20a8c14ec7a115960dca138c38505c9095658c881507b6429403c84f719e201ac22f862f05ca15941c44085800209ac00690910d62021404d8af3146d026e2f784b8810b09ac0068013010a033c32f8780810b000413583f10eba1c6429a808507160b92042c26b002600041f89075001a424435882790f2e01ac3ae852b027a14d40c6821b0e32070414e83250c4607bc40a86110a2a34740428419071610343db4085810a0f8c5da4085810a29fc1f0852d04aa103c04d8271078610ba207cae71cb10216075840f0f720e9c78d80851e411ee678e80851e451bb61f18bb287e3004c13584dd0002003433a8e5b1632)) (q (ReplayFast.packedGroup 6 0xebc2a583dd049205041a041a79202235448e8911117a201a0bbcd5104fa25ba01dc1a71ada00ec82e81a7031e1d4c000868d049e424433a826f04b20a5c4768176852f1a3425282a084df00ec82e81a70ea60034000868d212219d422184fd017a10ec1ad41a7800200ec127909120ba003433a826f034e1bf4274903f02dd069e0d3803b000219d414b8e25000219d4127905d031a0e7e37c83478a9e199402884e9182d0a5e0d3803b20ba0634000824f2122003427e8c97017a01447aa855306da0fe20d3c03b00021a3400681a70dfa39fc0ddc75d0b7206cc23a41a78076093c82e80010cea0d1c080819b0b8e419c6fa9104808f2ef420b885a807725ec023827904ee00ec73f4047834e00ec023839f087642440dd85c5052e00fc361842e837706ec82e439fa12200040d380470076417401f86c308760e7c0e9c67503a600fc0c683ed0ae215fc10241d3840e15f40ff4047a122003401d81a70876011c3da829710f200fc3618402808f069c01d800d000219d4344843b03a6417443c803f1cfe063c1f086f3008d0e7e2e3842e83a70004344803b0cea41741f481f9085d069e01d8001034e074c1a0401384ee004a0d3c03b034e2bc4000875d03a705040e940e9a2aa03a2124c8790876100a0d3c03b034e0ce42df84e913822c820d3c0010076424482e803f00321a2412c82488077003401d839f20ba424400087b30f6a13f464a8675018a0e1c27e836d1632069c1d543f988760eae20085f30bd629921cfc03b001a000422186751316271c24a8d0b017a4174388839e8077003427e8c950076103c2e2843b0cae271c172435ba09219440858667073e17cc1ad84008077003427e8c950076262c4e385bf08760b9201dc00d1316271c1d58d0a801b000433a803b20ba4244127868d001a0ba46618ea311da0aec0f7857321410036000803b0d1a19d40068711070e000401d905d2122093c00683f90d1a129633a8ea311da22621fcc68d0cea1c4422180bd073d00362529091001a10cc2e383f8894b00ec00683470b7e003421984aa88eb357c15b4347a0ba23f4000403b8076417423a897b00020ba4252823f068d129600082e91cfd11d682e803b00021a144be820e868f140c369403b801a10cc01d8347094a11d214bc2970df5129601d8347094a000482e818d15da0d5c1a5800d03f210cc33a8edb04a91296252800d086616fc255d09107f30b941fc8656894b0d1c01d800d086600043d9847587860dc4217446d86e20b921e1c1f920b90d1e1a39091001a103c2e28433000219d482e83c3070e1c441a5849504a90f0e006840f007619d41e1847508da1bfa207d091075700041a4c0c51ae100ee006803b069210cc1b885bf085d0d261a4803b001a4244000867520ba00fc0c6825909d227041d580d0869300ec1a3c00d04a313a44e0840e8077424401d800d017a0314000905d19de06ee0c685bf069100ee84880bd018a003421980010cea41742528251031e171c6778dd70376078c1a3803b1fea11ac5e283c2894b417405e80c500020034677847516320e1a23aca370785003600680010d0a408c1748af112f5117e13b838700250036000897b04f209dc006905d212209be1378e7e854319d42748dec84df1a3433a84430ca1074e09e84e9094504663448a690b2100364bd800d086a140c3ba83710c5e10ba006c00d212101961eb826f0f69004e13d8ebb028212aa006c97b04f209dc13d89750002110c21a807d0cea031405e800d067a04ec0a082f70972019423a821d094a0fe4234877508be18bc08c81d30e961964497801305422282252c443094a417458c905280cb128c1fc846900ca0b9225cc3d920c2096c23484a2801b02f4062897b04f209dc13d8975000210d403e8675066e0c7425c84bd08ea087404583f908d21dd422f862f03a61964006892e88eb056c23a8329070d12f619b827904ee00042218ebb1d6a1a241fc85c305c912e61ec906104b611a475a416f8d1a0aec0b78ab304b21c44004838689031aa482f86b50cb6198c29490b70956050c09a446780be0172226c4bd13820732206c40d085f13a412a442589f61c0c2888d5688333d4429f440f8b8e0342206c44318f9053e0b38a61029e0e4c6ed805c87f7417c25043f988d632da1dacfbd074e3eb21d7c6890192096475180a90ae212aa1d5c68920b612820c9c74703250ea632b86dd04ab0eac12a83b507520ebc739439594c633e467e8a6a80230fe40088395074e3eca1fccfab1cc60e6c7d340138026382a1f0c6a90a920fb2068c43307f102960528cdb072a034400383e1022e3b721fcc37104a90fc62f4863c87db112c6c8801e87cb0f943f58eec87c33b841ca8ee28787170c5f043ab84aa0f0c1d583a31d250f0e73c83b11fb50d1e1a38423085623d21a3c919084a23ba08cc6890b1a29a41fd40658b86171c677825b18c500ee26a84d112350006000803b004e0842000c03b000202fc02b403b800200ec0328119229e138482e876f21f20d1c11e827d03f2083c32d89830767053469a4347800201941a3914f09c214041d9876e868f00041a383c321f213ec0b182111a8e2f2a1e1c001017e0d1c3b790f909f6058c82e89391b3d0ece0b18d9e868f00040328133a29e138208cc0650002139c0b184fb0ede139406181450265) (q (ReplayFast.packedGroup 6 0xf843338685067216fc04c8b4f0659026624c849f0876026432b42a18716011a138cabb1ac6315a137cbf70dd109861ec835c84a31a943538b0c849f31848d48c4e809301240d7424b84322ee2124c3e315fa21cc5c786f1173901e603c83e301aa2e4a11fc3d30e1508f62a7824c846f19ac3368bda841717e462341f187c22be20e8cbe5098e30d20e5cbdb14da30620ddc89312a22eec186812483370dac5f6416f984629b45f24049809204bc2ca8c02825f30942838c08809330dc2ca8c30802731046168507182100065a78000801b1c442534001801a004c000803b863e1dba000c00100261a34006914f049e424482e804900461e54661812f03f200ec13b880b0c6628c415d849714c100ee009905d000200348a780490046330c848812f049e07e435a85c102de063c11e803b173204fc56b403b870600ec3eb834d17ad05be3548b1902020f74678412f958e04b41a04049801a4244024812f1906301a097c04900264244000868d049e417433a812f0f2a408c0808651091e0aea097c01300021a3402481f1049e00348a786750de6424482e89c109d2066c0b781010ca20aec6fa874b06e63e3474c8fdf025e074464a83ca82df004c000868d049e424482e86750eba06ec0c68475139e05ba0cdc00100261a34024800d2122093c82e86750416066c08086510b8605cc15d849b039643d43ba862919c9082e0068013229e13a412780010d1a19d43798049212218643ae8711025e09c2024c013049e0004346800d229e19d410586f30ea6424405c8233133e1c442e08cc30091082e00980010d1a1e02024c4e901a20e52009c00d0002004c0b1862521f2012482e85111a96355c2408cf08093003400080130ede43e433a84f3084a0eca009c001001a004c84880c30046333482e80490ea608cc852820b0b8209dc3a0812d158d082e3308383232e3b22024c001001a004c84880c3004602fc82e86b50cb61acc35486630092408c5188b19041604b4007913f07b1082e83e90230002117c1a040498002003400990910186008c666905d02ba0d040fc8732804713a42264013801a008c009815d0e81004e00680010092008c66682330ea611242e0838302ba1a14009404984160122119d05d031e21fa105c0230ea6003433a8dd104a21cec11f8712838f10ac54b41a98d12092a0bbd091024e04bc69b414f889232cc33384030a9e17d2068c6750b8e16fc04acd910c31008e0118049854a0032011c00d000241740a7802304f2424405f8a310092333433a840d086a14043814049a0ba008c13c8b19001a42445038173029e02fc51880010cea18cc31787d3066e052404586751db6011a011d05d029e352c00680010cea424405c80bf0046066c518843b02e601243ca8ccd1db6170438381188093171c2064023801a424405f80b900020c9433a81c10c3207e46c88ccd1a96270427480d10046205c024809507a606a4763902d0cad008e19c8f8d1a9a3e6c0a181491e92008c7e3414fa29e0032042cbd906c62e9a009c33d02923ae2006c001001a2c3c00980850ea6053a042c08500264174848800d00022c3c15086b1158e09240e3408580264174000800d161e02140c8814f9ada071a042c00d0026417484886b1158e0004007849d00261aa482f905d212200fc000800d161e02140bb8a31029d0216354905f0cc2196c0e381f90c1601742c3833880bf0c7c19d4013801a058420f800d155600340b08012808f2ba42314013802609dc0068279010a0002009c00d155600040068b0f20ba004c0c8805f0b8e065c6578675047e1efc023843708da0ea424b832c808f1dd433a90330a620ea2009c00d1556004c0068ae3066e08da009c00d0002004c0238337010b39fc26b84f70a71011e009800d00020cf409e8e7f09ae211a009d05d007e0034009833704de011c4348376808f003482e8013066e09bc0fc8001161e23b40238db91341011e006800120ba004c19b826f007e0324055801b11da0c3c0fc818d10f2352c130817d161e19d440b808509f220741b085390a52182c1518edb070e15041e8804718ca0cb4157835b035a08cc1058715221e0f3417782f30ba60a242768abe8547162c4d04085961e19d421b825508da1244830853b0d720e1c37a83e107a2026c3768079010a0a8c296435b938616944e842af97122c6a137c0010cea135c4c584d709ee1062009cae3001b0004006865b21224174009826f05d2083c00c88ed0f1e0aec0f781b90af20abc002426f802600341378e19054305dc18f865b1c3909be006826f038d0a5e35a86b30d52000c2758b6a84df004c006909120ba00fc3a98077158e092633086a903d633c40fc905f00ba2f1c19c4177a122417401f819100ee09e43cb907480270034848905d007e00044bd8d4b19e2004c17487e10191004e006905d12f621e400081771b16196c3548663001e417c0098ac682ef003482e81770322071e2e3846682ef0034848905d0cb61aa433180010d62003c1fd905f09d211ac01dc43b14c1003e00181c70f2e352c007400d807600340bb8c95049209dc34d87408493000434282e9204639fa0bbc00100761a1410781770b820004342820f049204fc1e1833a84931a1410783c3068105de000803b0d0a083c174800d0cea05dc848905d07d200640cb83ed07c2) (ReplayFast.packedGroup 6 0x3ea043c675010d029e7dc8f930b9a3f22043d0450946124c225838680f30124593803304aa068403f813d1ab601e203fc03300922efa03cc001064626cc14b86750b7e09fc2b8857b010e065475140338ea64244019804900f211ec00c8001001e35440df8535064626cc14b85310cea01fc12f804f080609fc7aa81ff1a42065434a8ea280ff00040078d51161e0e2c29a813d08360c8c008829d163a3b7c0888b8701d60224646890e80f3003c0198049136614c429a8001064619d403c804f005e2a8423d840320be004203cc00f0066012433a85310a6a00044d9813d02a212b41b8807904b600bc1ec824880f30dc400084e5064626cc14b841b095a19d413f807f0022123424a81d30e22413c6904033a12219d40078079014e13e40278d51161e3724024800106460bcc5b18001083612b458e81110065013e354804e814f01e40078d51161e3724000841b00920c8c1798b1d1dbe04440448b13121d02262a18557123e0da44df8a8906222cb203cc04908f600040248323011223b403c800f09f219d435485eb1a1e42ac2054089809223b4256800108360c8c179807f96262c7455085a90ec501263a9804880f300bc03f4049a122012400784f700020c8c33a80bd018a226c14a807906ea0d340448003027a050405381170da6041c2fa4117805e0c8c550809f813e03ee79480eb1cd1029e12d851c813f03b407d8dfc8113003c0248089104e022a04dc4370a7d022624e800e80f30db42494049a122003c26e84d7095a13dc0008323017a0314230846b1b92012429a813b13660224017821d154200bc00881d90136100c03c86ec811319d44d9800106460a5c6e4841b00a2096c13f808702fa26ec33386770d1e00240088b1d121a2a82043c323040e07fc2df90210afa004476c8ae90451012600784dd09ae13dc02480010cea096c01783231b9201fe55082f280cb0e2c1304049801e135c6e484dd0002106c82e817d009200bc1918c6518ce276c17991a91639012605e905d137605f4000800f09ba135c6e4846b08c2031405784ad0cea1aa402886670cee1a3c004804706ba10841e98b1308360c8c179880f1db22c74335890d0d7e0a82004c6a90cce0d4c2c080090056093440b8204801f1d4c00740338e6e331a007c049001e361c0078033169e00040b28bbe8067424400784e900ca00cc03f86fa80cb003c0248065032a01dc33a800109d20324270868502ca021c7518d5120ed0196000835b09d223b40b2873d0df600e4195835b09d212b420d81650866011c1eb8b6306460bcc1f18b1d1db201942c985bb0e6e3b7c5c682271715003e02482cd212242ac06280bd013e003c000816501121af404380a7031a26ec2fe8cbf0869029e35e8675014e13f421a4089818a02f40578001001e0124017816520ba06344dd85fd197e02245a7808a81130c8c0b280dd02960ba40dd8517162a304c5618b6505e22222007d09120ba065403b846920ba06340ca8aed013e00040b28675001e1af404386e10e06022408b84e720461a0c690411780360c8c6c883728113006c06e8d911a41021e191806f010e037c0448117101d003e82e818d032a2bb42fe8001013e01240178b4f08d6006c000832302ca19d4152804706a60d5c00786671db6053c27385bd06e70bcc088832c854b11ac23489af015e0c8c06e849705d206ec00842a195fa2a645ce82f11669029e3708703040d027e02482cd169e41740c68aed013e42440c681950bfa000419181650116006c000867501ba10ec13f90ab052e364469085bf0d0a1c4419b409fa0ba06340008165014e1b9c000905d031a06540538aed0bfa01240b2867508d611a404f865b0cba053c15284d90d7617d438682a0829f1a0c881409fa0ba00040c68195014e17f4024817d08362d8c191802f02ca027c1798b1d1dbe04442a180a4813f000419186750a9a199c037809f1aa22c5a053caed00360c8c33a80dd09b2424424c843b2156029c2348297029e1aea0ddc16503763b62024c75300910d861da8e688657354421d84030f6a011a032c323065a0194179c2f301ee039c6fe42f39e1603ac70b4065963a16942378e3306562e0a024c04905e64244476800100ca0d6e27084e90d0a408a179d05d032a424402488ed031a2a7c000867505e6000403243378d0a1282179c0c90036059427083e1070e10ec013804685df16f434e42af969e068208ec5a50b322b4c1638b7482233b7c2cc8b1c814b19ac87f407f83f61a72032c1650d7a022a024cb4f0d5201242f480a520ba06540c68aed0132153c2fe867500ca199c03f868f0b72056c302835301c710d431d40658d5201242f480a520ba0634576801b0002059403282ae814b1b4c2de811c81331aa438b407fa122000433a82a302ca0262032c04920ba06340ca8aed0a9e006c0008165022201943bb80e307a60d4c03f82ef086a0292177c18d032a17f433a80998a9e1aa40458edb08d60d7402383d3086901962a786a90cea086411f86eb00ca10d40718a030341012682e818d032a2bb42fe809900910abe06e8bf8809300045a7801b01ba153c35481650cea199c5fc86830a2606b404580490d2a0cb204cc00120ba06340ca8098854b16fc19c816506590a8e0a1814905ed029619180a5101e004204ccaed0a9e17f435481650cea))))) (q (q (q (ReplayFast.packedGroup 6 0xa9419382890a1630c44c484c306c10a9617582a48657003c005801901d2453c13580010b7e0c8c00186750d2a1c42175c977045617e44b9421d96c63b6452a821c854f0d5c019426b86ae0d2c0008323070616ec2198d1b09be00cc017815b954221547de4033803a08f2012ccc7161212d41754019801e00cc00083230732000c00c867504d500660ad83990066002c0078001229e42440578025054e0064106865f0cba0d7200cc433064612b400c8111011100962a5832b00490a9e000802f0a1a2a8400e83230ea6087c51a8f9682b700041918399000600cc007867502b609ae1358371018628ec245415b886641740ad81fb0341056e007800b02b612b48a784330b26000419182f122fe02220adc5bb0a96056c1b882a703de1cea101c191169e080a1ccc03307b10bc65a7801080670074005854f006608f6109823d0bda0862153c0170036056c08c84e7054d00ce21982f1069a2d3c1724019806600647d383a51f650bc61a682f10c2e07ec82e4337866e13d2044cb1d198e3b7c1b48f5901110bc633a82f10d2a0e62195c5bb1b390bc61a6800b001e0cac17842fb97020bec59440fd9626165c8aa89a921261eec4b886cf218e03f21c8c54f003a092a178d14f086616fc27482f086570d342a7815ba29e056c012c0250b0d056e219914f004a16440fa8c9e804b1a2482e84df0755002e0008323001e002c0748003004a18641a5914f079a1b5c000802f0646181c1c18d5115420a72012c00f0c32003c00580e9003a0d5c8a7802502b60cac81186830c1d0cae000802f15420c8c14e83830c1d056e0ad81690eed00961c88025001e453c00b84e9169e0caa012c025001503a61a9861880170004191800f001603a400186d707850f4618a841111d60f3c64242c996c61b3c193850b05910f363ff83cb8c32153c11fc329047d0f0e007800b0a0219d4027860a81d3002c00780e907861eb432d90228787003c000800b0c320f4c017914f154203a42f7832309d227046c6858e81d3003c30c83d30c15002e00780e900160ebe083909101860d6a175cb1d198e3b7c584843d0a86380c22c400b81d2003c005914f0d39002e3a9800f00162a3c1b8826b10d6030c6659160801703a42dd8b4f08660004191800b0006003c0d08675229e138482e9091032a02e41d782eb0c310ebe0288606875710cc15383a8855f413462940e9801e03a41d582af075d0ed62a78776875f453c1b88b4f07290abe8a78627055d0eae00780e9229e10cc157cb4f155d03a6007914f09d1018658e8aa1198e0da4074400b80c2003c30c801d0016378c3068d5100c2003c30c801d0016378c1a6914f09d22d3c30b4061801e18641a6914f00c2138415743a38d9e08ac4d680fc8593269c55342298cd608a207ec2c901f9018633a85d9001e18641cc909120ba0d348a783a30d1213a430683a90c4e000403086bd1a410ea60d081fb05e10e661cc8cb087470d3417583998d520f62157c435055d0e466a8860c80673f040198fb4870b2f3c617437797de363c5f5412f825e30da1bacbef1b662f7a1b9c58b00c208121a2c6a517990cae21b83a8809301248494311860e2082178c31121e60bc47ed83971fa50c5e3528ac086232c7c5988fd707323f3a178c3a307223faa175c68505d50a967368fb1074e3f0a150c5bf06722e9214ec4df1a36144c0098fc48377067c0dd8bdc832700bc5508192851319ac3e791a9209a177c1b4863884932a842648cc6845319b46b2896517b1087658e8edf0cd6412c0444203837e080a0c9cb1b159a312c144819283a73eb40e98f92840f067c0ecd1bb0fde315a0e9c645033e25940ddc36306d22ea20cfc36506d22e3a0c9cb1b0da2270a0a0cd3f0c6901264698048822f30445f88655112503ee0cf80dc81d71fd407540e79ed2039c7a040eb9a620292055c30d060a21b2043c15502a62d9203fc27f1a4101266548bde808f32a418b400f969e003a019c38f1f5d00661cc83931f55003e007801920ba42440c681950066011c0838049019202ac17b8b59027e14f2024d07f0cbe424427b8dd7197e10dc29b4047801e00cc6a88b0f00324244151905d032a1d4c33a84dd01922c9c02080ab071241ac17b813f00fe0064000909120ba0654007803309ba032405582f7027e1d4c17c906b1aa22c3c593838900820a8c355867504fe348434a895f0baa343c023403380324244151905d032a00cc02480c901560bdc03cc13f0115012600c8753001e19d427b807920ba06540c685fd006642446eb8cbf001e10dc27b85368067006484882a320ba06540c68753001e000433a804901922c9c02084e5015641ac17b83e1027e0e1c019807f84b614bc023403384fe00ca024c019001e13dc3a98675009201e612d82cc809301e409f804880f3006417b813b0093006400782a3212211ac26b84f70ea601240238675086e013c1664049a12241740c68dd70ea61aac00086750e221a3c2c2857b04fe081200cc75300324242019c5bf1a4100660248b27003200cc0078675008201e458782ad020e23b483f83890cb6197403f808b02a214cc0a090330432183428e87e707e6215c1a2819280ff2c9c1c48041034101e60008049164e00cc191800f0cea01e403f8533027a050456b86bb010e1d7c1c283950c5a10dc027802f1542) (ReplayFast.packedGroup 6 0x1e2014c10d05ed00260078619000235440078009005e2a8482e87532122030c00c80fb0051021617f830515e900ae17d8bed18b63032014c32309ca1af404f40098a96006482e867500520d545a780088053424435e854b0052003c84880c3017241740ca818d0ea60004015808520422cbc1ca4085840a0dcc40b8b2f075100ae00790910186354400c84e48053003c00580190ea6417407d81fb1aa2424406184e502be022a00cc00f0cea0064355905d212218640ca80b91b210066007867520ba06340ca801903e2186200cc00f212202e482e8195031a002c587800103f60c8c33a83e101a200bc550806e8017003c33a800b0d56417430c8753031a049c151854f0032349401485e904260d4c6588b59005606fc042868f0b7a18dc0bb81f7046204bc0d640858016003c8a7861905461d4c093854f003200a42f4821316b20d4c1ad84a280570d4c2dc80e280531d4c82e818d000200a40158085001e002c8a78089055a346c0148753024e186400c8d25000209fc21c8613195a319a044c0850266003a042c0290032003c82e818d0ea618640008201005706fc13f82848053002c0078753024e186400c8d250a9e41740ca818d229e1aac33a81fb005600a41b88433010a13842e5408588924262015c00b20ba07ec0078753024e186400c8d250a9e06540c6914f0d5600ac2df40338c5629b45ab402b8cea0fb401583710866327a00cc00f001618643a981270a9e41740ca818d229e1aac33a801905de1834014c2ad07da138200cc00b001e19d4340800f229e13a400c8371169e10d412a4019801e002c8a784e905461d4c82e86190cea07ec00c81770115006635585bf0aee15bc340834f0c2d002e00786190ea600040078019075e002c0148033005e2a845b18323010a0d7c1a583510112453c31f8c5318be150c2cc80a713c1022600d82010b16161c82e814f03da037404f4085803a087c000802f0646453c1778aa118a602141008bf106d2317c2cc8fae810b346c26f8fad01d23e4a019c75300d900a600c800b0002003c2c985bd0b7200cc036802f16c600a41af914f0c7e314c62f8cd7014e412a014c019011217bc0078501003a00cc000800b00da087c01780290b7a16e42c983230cea453c629811117e20da46c286e11d8e0d4c7d38011010a15a40fa8f7e82233ec47cb80e986d2082a044c01d001e00640198001001601b410f80290b7a0ac404440a794aa2752044c02f0646453c629819f146a3e42042c9731976315a036c017003600742f48219055500ce2dc8168805300042de85b90b262a8476f8b1d229e09246638d95212d006600e800b00020c8c00780191a4a00bc01980a7065200a4042835f229e0d2c1a78089054203a408e806d0b4a166462e40e986463f2c7cb81110479022676f8b1d0b320222042c00b0032003c0148033010a03a208ec1a918a103a60008323003a3494053914f065208a45b180e912e231446188bdf0d9610ac26187a71a2206a47cb861f0666261a074d14f003a3494053832900020c8c074837706d23ebc7c881118b3216944b48c5481d30004191811d1f950216007914f00160064692801d014e00a401980010109023e2a1856b0f8a1562042cb1d0cd6331c76f8b6306d204447f18cd705d6412a014c019001e00740058d25014e0ca40198b6300020c8c2c9815b229e08a4101800b00323494007801d014e03a401985bf069e0d2c8a7815b0b260004014806d96c60bac1bb8737095a0cda014c35f0b26349400e80a700020c8c1948f97005205f42af87850f4e0f3c0fd8e6d06963edc114839b0c360212014c34d00060f7c089828b03823dbc0b5858f07fe0fdc7688fc3011e00a4036822d030d082e5f48943160503a6007914f02b6164c00c801d00163494053832900662d8c0008323045203a4101c97118a230c418a86cd0856186c0d4c20b189903a60d4800f01d2002c00c8d25003a029c01985bf229e056c2c9832916c6000419182031f623e447d482eb06ee173410e88870e6d08761be877b0cea1a143884203801e002c00c8d25229e056c00e80a7065200041b4832304520b220d4c15b00020c8c21d82f082b70004007800b0032349458e8593003a029c019914f198e0da404440a7832238aa044cb1d0cd63b7c5b18ed919ae0f3c042866b062a089c115408596c62c1418a4033801600cc1008019001e0004692802f06463544550914f1a36137c6338c530b4a3f1a019c019001e00040058d25005e0c8c2dd8aa1006603a41a583830ffe453c68d84df0652314c0538fad06d22fa2019c001001e002c00c8d25005e16ec55083230cea00cc8a7834d069e000c2c78dd107ee0ca463380851a36137c0538fbd085630e2042c5bb035100ce8a785bb002e006c21d829d002207d408c4019806600641a5826b001e453c00080e9003a002c0ad808904060c8c10f8085043a08f653d8c50843b10cc2d28599175a11bc61984231f5502167d78fcb114202141b4837681130004088821d147602bc044415b80320d5c00780e9003a002c11e403380320d5c1a5800f229e03a4005800106460e0c2198033005e354468d84df02b509ae3a9826a8113331c265808884d7003c005801901d20d2c8a7826b054e007410f832b00020c8c007800b229e164c10e822916c610cc82e817d03f6)) (q (ReplayFast.packedGroup 6 0x640018001212202bc82e817d04d21df434987bb011625c407e408b8efa1a4c3dd87570f0a2aec1708478809318cc0ff402b80ee00aa012c01900060004012914f0836012444084d516c609a40008669212619e45d88b7922ea30da024c4d50032000c012914f16c6000420d8269009100960008003003241740be9091015e13545b18269004a0e8c4b84025a126190c33c80a50f95006601280990066009400c8d2320ba06540c686a900061a4433a839f0d2200cc01280191a464174001826909c6346c04583e703da0252045c1ef01290066012905d00661aa4001869100321bf4035c06d03de07ac1e58195031a42440ad80c88033009482e8195031a006408e80bd21210066012905d0066000c13486910002139426283cb02ca23b400c816503f6022a012c00300d6009404ac32100cb0b6417b4025804a000c8a782690002106c84880af09aa045a012c06500064174035806d004a06540a740658d22000c82e806b00da1d7c0129091015e1df40be80330bd209a433480010cea2e4434987bb0f7a1e143ab8065012a15643e3809a829f4244099cd7b097501b60ca818d0d5219d434686f90576153c06c89ba804b4174035800304d21a440a782850d2200cc001905d031a0654099909109ca1d7c012877d000207ec0a980b9137601b431381a082a709a40a9414f83f207dc0a7415388362c4c849406ba0ba06540c680330bd21aa40018269000219d40f781ed02a6453c2fe806b15da05942a7866705660cb20a9c67520ba065400186a9031a054c37c81ef03d600cc348805102b7424433a86a90df2153c2f4809d19c20d1a0a9d05d03da07bc00182690d22053e3af84e507cd04ce83683791aea0ed2097c1eb03de18da08bcb13022d0476028823f003d04460f6832c80671354019409d815a305a019c0031be6000c019914f04d2000408e86ab20ba42440be818d032a02f40618051192e1df434987bb0f0a044434987bd0cd2234c04e41178cd2424c33c888f164630945bc815301a5028610880c5047e375c0d885bf1a85012609790928067000c6f98003022e41740c6817d212202fc05780b9000219d408e82690092028409987bb0eae00ca024c6ab04d2014437c877d0d261eec3ab814f006700cc024414f8f0a15643e38647013719343ab8457013504ce64c8c46823b000c82e817d04d2000408e897104a2424c33c87ca823b047432186410cf225cc052411d8d26234c3dd8785023904be17084ae823b25dc4b88d6312e5045e0018117036623b483341178002000c134905d212205f405781170c8219e440d86690f9e424c3ac8679184a2f9c6f5888e809301241128374822f1a4c3dd87850092044640c86091ac6206a07ec2690cd21e1436586470d4e1a8c2cf8559160205f46968ca881f711ac0f340998bd60262076c15902a62222074cbab18621d445b840e38d4a30b204ac0950f9d03762218cbf1bae338a055c0ab131e02ac1884087810e21b206bcd0719da0e9c64540d187a2433460d40c3843638a204fcb7d044e263a04ecb71183a27141828c688137268c06b8b3e812b2f3c019408996ee2cd41b58da8810b0c143d5407f98222fc425a807991262e14183811680df099c46640658c92115c1a2406188d6003a020c09d080d00be42a81bb1fad00ae218903d1c5e101a008c0111cd500963da8387003a0ed2008c0111cc60e847d34011875a0e4c732400f964e0102005c44704d900263da838706ae1422001c675001e002c27d800904b6000c88982cc8007003c00586750012000c008825f0cb6408c84880c309ca1312008c0010016003c27d86750012096c82e819102fa2ce400180fb00ca00bc2de848520464244057802506e2197432f810706462d3c0158387002100be191802f00c1019682e81910016003c004800309f619d412d8b3900020c8c0178d5100c32a848a7806080070004007800b09f619d4004825b005e2c3c550832300ca17bc12f8431000601bc85c872880cb00040058b0f20ba003c27d86750012096c0178aa10e5e064459c819502fa0c8c1b881bb1f22082c84880af017201940dd863f0326081c3c5847709961172032cd850cea0252030c37109ca1d7c0e94019969a03b407c8f168013006400782a30016057c355806500c200244c18b4f07660bca032c00f00320c3c01440098032003c151800b02be453c00485bf067213943af8b4c80c30064007909100120a8c005815f161e16fc19c86bd0659006600786192122003c005801900020c8c5878b4f001202bc061905d02fa009400d80dd02be0bca015c37100c9006600480190c0e0004017832315420a8200cc00f0c320004191800f2122030c005801920ba1aa44c18b0f00121d4c1c5817d015e00945a786750172037403f854f0bd60dc40fd802b06ba197c83f801185e614d4008402b8bd61aa427d8cb10d2a057c04d4025998e2c741b480248033003c84880090032186434780c320ba18fc00080af02fa1d4c35486750d8232c41e68b1300f227540428319062a11dc1e78c530056051c6b188cc805700ac6b1816e8033003c30c800f20ba065484880b90d520004061817d0ea60c8c00480d1067200640308d2506e23ebc0dd84d501f90186124806080f3210407e40198c1a0026004905d001e42448a78d51003237242728029004e) (q (ReplayFast.packedGroup 6 0x346c000800b11da059427185130026039a006c009212202bc3a9800f0016000433a800d229e120c8a0826316de270c6008bdd060a12d462d400d801241740c6875301860024005875320ba06540be9091001e000404c863f015602bc6bd82f90412038c4ea806d203601bc28740098cea002401280230006424482e868d017e0634015802d10fe09642748057089a036c006402d801e17bc82e88610862022a015c00100160094016905d02fa1d4c31f80a71486012419c87cf049e177c138802a805b00243a983cb001d008e012800f0012002c00080030ea6424482e80af017e02e40be818d023a00b404a85ef20ba2184011865b157900b66338b85005628d462f8d630f1a13bc2ff89d480572c6c62289c31896099c0404025a29e00260048025005600b482e800321220654346800f0bde000433a848711da05043c79129025d00b6001802b004a00243a9800f00d64172015c025001200043a9800b001e41740ca802b1a3600b2015c5ef09f200aa016ca4300f100960048025212200b4001905d018a00cc0f5818d0d1a003c2f787530cea03746eb89c700ee06dc06d860f196642bc3c7403380061a3406d82ba805b424406280bd004a000c346867501c9009682e8195004a1d4c004800f09fa17bc016843100ee0104205402d801600040b281d509ce015c28980131ed203dc74b40258ea6003c84880bd018a047400e8492804707ac0f787de801341740be800b0012143430380010ea6106c19c85bf1b86290c3e785df18a60ce4138824e8013000c3a9800f0bd6008c3469091004a050404f866520ba065434685eb019202a415c814d00121e42012c6a90249008e000800b2122008c521807e8047003c0018753017a0314028811d031a028200cc4d10e3d003e82e800f005a000a007c019004a41740ca818d0ea6186435586750006008c37c854f001d008e012875320ba06340618019004a453c82e800b0ea64244057817d0d56000401185e910c2138c68d8513002606ec1b88fdc8047038c31f8023006608e44668147060a0c541e78d6318a500ce036830500662742036c63f04de0c545f28bdd16aa2fb2012c00320ba00b40128753003241740be914f001600040dd80a70111009600c86750d520094001909120ba02fc05c818d00a21be2017c37108662704274802e804b002c000802500da000c3a9909120ba02bc0439057012b290c0538d1b04de2fc2043c371086613841c583a880db009400c800b000219d427d825b00061d4c848905d015e05f401680a716260272016c687041e07bc55e4025a29e006607e9091015e1d4c82e8195031a05f435580010cea38a40618019000601b437c868d03d607bc2a085db0a9e2bb40128b0f20463734256802d0d4a0d145cf8c1d184a173c615402d90de0594219802d046e02543f9402d90de10cc3658319062a1de423b83cf005a072c237855c805b05946ff80eb01d1009607e8003003241740c687532122030c0ca86750d561be402880d90a9e2bb471485db00da07bc10480af02fa002c00080e3068e153c43180251bf6096a00cc0fd20ba0064848818d032a1d4c061802d01da000a016c0bd0bfa01448738002803341743a99091015e05f4005800101a2021c005875320ba000484880af206213dc234816503aa144c0098018804b18fc0dd80ab004a026c18a8c67138600b42ff40d181c618fc0dd80ab0ebe034404d8bdc810f002c07e905d01f61d4c0c680c30cea096c04340fb801619d407e905d032a06342fe87532122030c05e805115da38a40be800104b60ce4355814f06be0a542eb80fa829f038c05582ae811f0dfc0474141800623b415d40e580a20392092cc97017a031402840fd800603f408bc687157a1e8c82e40fd8002002c3a9841b18a62c4c5dd85dd18bd02265898c530cd6022204ec63f062a0f3c629809b175e358c04e40ed8d0e23b43d182ba803300640768f6881cb1aa455e8667036217f204fc1b104950256335866d012a055c43b409d83362eda04dc319062a11dc1e7855d0c9a150c22d8be4812b219459e8b5f01ca2cca043c5bf010d009631f80251701022682581d8810f139419c83710ebe06ec7ef402380462e0200cc1650156006202ec6a70d462c92024cb8116de027c5bb40198032263a019c999139226942e789c2804b2dbc0448b4480472dbc2878b77166a173c5a2401990da2cd4043812480171d4c0008033001616e415e80030d1606cc2c4400b8032002c007d05d031a030a005c00304d200cc012800b001e453c27e868d0bde19d484880c5017a008c35e807700920db4204905d1966017431981ef0f2e0ada024c01f137606c40248dbe8047424405e80c509fa453c249836d00ee26ba007c0010066000c1348019004a002c007802304ea1a441c2837b184d003e2f78431001e4174430808ba13a0502007c4f90bde003c8488061164e05d2011c003001600cc01285ef04d21a44045905d06b6163c01181fb1b79022e0058033004a17bc00c800306b6003c33a86b51c49003e8488b27001e027489f80390191002e01980250116453c27e8095086214dc00580c500c201dc40a400b89fa453c01984310bde0064020800a812b0094001808b00321a442739091012a06c455e865d031a05ea04ac0c51ae6375a045c9030066009434884e5098a) (ReplayFast.packedGroup 6 0x20633583150f9e0f3c3ac808712960202043ca5b1b762fb2040cbe51b76294203fc0c906ca06144cd407386ca288a037c60708660ce42df850d1ff2019680189311879011e14380dc807719ac8268c7505222942018c66b062a0f3c3e380fd14a100564088c64801f01bc000803102b60054007806f095a1894044866b05b603e407a84cd127e0d144168a1b0632034c23889eb2162048a018c01502b609a401d82db006100ee037803b001d00560078047002a220416d8080802b003c0378047095a18940ad866b013a005416d80f901ea13044178a2b01a627b2023c51905b6003c037815b04d219ac023809d002a027c519814113e5011e13481630c4a448426b8d8916261eec3e486ca802b13dc339831b0152019419d804f03d60052007c06f00021354007403190fa28a40438046801f0b6c523800f05b601bc0ad82690a3228a40ab86a500623df483d809b109a2972018c26902b61f240c9400f89aa003c0ad826905c601cc44a803080e709a40ad800f00de0b6c335883b147e021c3528da30d961c040be877914a604240618a5c801f1354037815b04d2003c8a980a10061003e0ad896100fe01bc0ad826901d628fc352800f1efa1c2418d81270136294c52e80730f821c0408e84210d9a08ba007c26901d628fc52386a500fe01bc0ad866b0f9206440078da321261c0418a84430e7e1e9c0be864314a60f3c3a78557036604241af8a5d04ae369c21580bb01ee0eec30d837d0bee046203fc15b12c201bc13480eb00fe3df404d816f0f7501fe0ad87c900fd06560d9906680ff09a4075807e83231f2416d8190828319ec6a240fd8cd60502018c03101f9064e39b8a288323291c51989f30d4e0c4a0abc9b701d628fa037c06f02ad0276346839d15a2031c06c82bb03660272075c30901d50636643897e82171aa4085418784e60d0409f8734815b0da447f40058d1619d466f88ed015a419c15c85790ae6199c140800482f71a340bbd05d11da428415d415b82b60004037815a810702e4041415b82b614620bac6750d1623b466f9067015a15cc0f681cd0ccd05be3c280c882d731dc1de4169827a35fa0adc0fb02b5057609e834082b7000c0abc69105a9054e8d48a58829f06c455e4147a24a3324589411796b23292039c5eb00e6045c2f5836d07a63b1a03ac0750bd63704280815d0fc905063e7864f014904ce32d8744825f00740ce41258d4e1f0a08bc117178504764dc8c9881bb150c06e4117842e0792061ca47018601de2158aee801f19ac36588c3111a061400740338d4a244200ad05d002a36d482e801516b6417400a869113ea00cc26a826900ed042e2a487d48067005401980150d22000c15f40fd93de368a00ac01520ba1462045c1850d4e029200ac0150006022a043c08706160c2441140878b9220ea00ac015010e000c26982db148d030e2678a46810f263416d80c3010e000c00a8a5d148e285c41d8301061a27cc4a7827306760d0418d81511ace383c21440c3810e03f418583091af221d441180c320f61e1c4488851041222142a2867d078a1ce207ec0870006285c41d8301061a27cc4a780c320f629646b38ea481db094c85f40878b52021a074c5e901d1021e16d808681d706146d140e98b7235aa043c00300ff285c03bc72b0c821a4c39187ba80630bd46d14015a0ba146401880eb0d22005416d807701d609a482e8669010e03b43a187bd00fd021e075905d00ee09a45278a17146603a43a14077a0ba022c82e80fd0062042c40f80870112168c03b410b81d6417407e826905b6135443e8047145100c682e80310a31020617184c1116901de16d8080806303ac134905d04f20424018807701170b6c527407785b613543be8a1714660324529836506fe1e0c3c58543079211cc2b6885f077100c6075826920ba03ec084907b01fa042c01882db143e01dc508403184d22c4c16d803110fa28a450b859b14a500c604584cd0bba282a00ac2730e6a0c6c00a8a4103fd0056139803100ae151c12180150441042e83d809e821309e42dc810881fb135c42940fb863e1cd2076c941061a20ba03fc07f107503ae000877e81d30d9416f401b80363562016c02d0efd039e171879a81cb111465f40dd8d4a23c2068c5a50dbd032650b891f14a503166488cd718b1030e10a8f2b0ee501de26483630cd201dc3dd86930c82457203bc75700ed02f622e8d15038502ae0b184fb190102a618d87d11a560192053c13d0569028617185b2813f202442c830b10190276568839d0886135c0ee8c17018d026e64c88ae812b05746be408b899a2882044c4cd010f021c18583091025021e49f830d10590206415830d061624f203fc6ad0b060c2c4a740799a2a352445b40779d661b2a037c00305c20b8c474402d800200b2036c6a9199d01ae05c8675031e281c08583590ffd012600186750db10106473803385c22e82016c2e300062e6a015c43f08f9009622087b0804741740c78aec801f1a94353896c8013169439b4003801237cc001400d89ba423a004c003022e0022005c4f9009d0026007800b0cea002435580030ea641740c68195001a1be401186c700a2098c6294023801241740c6875301860024001905d032a4244007809902650036004800f0cea003427880090ea641740c680c3001a003c0048d230132)))) (q (q (ReplayFast.packedGroup 6 0x860008020805f29640c288a68043382402890870026330c2c9809f00be32f4010802f0062069c03780648063330c317908f197a004c0cc86710062038402e8cc50dcd0176009827a80630ba4661863320fa423c65e805d0dce11a40ee90ab00c226bc1ed803080bb05fc419815502960e2c02e8ceb1c4501be065817f106606040ed81551d96377a032c2d702a5008634380210121017617a8b5080a300bc83e85e919860144314876902ad01461a0831f0d0e024201dc03b15d630ec713403b83ae07140ed8e3480630f8c47b8181030624f2017c05f002609f2012ccc30b82004e007800300260094017905701b900be82b800320f6297c17e8b2a804b003c0018025005e0374009402f804a000c343802f161e030a017c0250006049c0098025005e00c401d8367000629645ad80f9141216542fc832f0c3a1e9c3c28799018a31ec1af83bf0ffe285c1e2811c8077004c1b3803a807b16944ad403b86062d9c181828f00062dfc07c85a5082a31c43e34031805e009400980030bda00c43b9821506ce2ee45ad854f021e01440c58071053d00c60018013004a1f32017c0250026000c4cb402581f6004c0128003001e297c007910a804b004c00181890f91004e07a801302c2107a005c6710015004e07a8e09002500561b4845c802703d401e8e19007a03d413c801302ba0652009c0150006003c01e9057107a03d40658013004a17bc83d9057000600bc2c9860f0f1100be41e805d005d004e00a80f5001e004c7048030804b27042748024806335b482b8003107a415c4e0907b148603a413c80030cd61f3c39080c1005e164c1f884211a2205446be402f8062025c043401381ea00f400a800f00ca00bc07a803d002a004c032800f000602540378bf1007602d4075403b9552150c071803b08a6114404d8a5e80df03d400a803d00ca003c001807501c6454c045809700de03ac33587cf0e420c6423b80810aaa36ba032c6a90ce23544661908f031233ec2c98b1300ca17b408a81310a8e05f482680a50a8601ca032cb13095a164c001866b00ca1f3c2ef807f00e61f1c14880c880ff19ac8268c7505221cdc5104065962619ac3e785df00ca326c03f80a480cb19342a186e9144201cc044403d802a004c07a800f00ca00f2037c7ed0b2a074201ec0e3000620f4065806f138213a4772803d06d2104204bc66b0f9e1c84060831908ee29e40b7406f80de0c7c0b4406f800620f43468def01f60ce4071866b063211dc0b7808b135629b2032c0f51986004c18f833b01b607cc15a403d97aa055443d402583761792009c0151a7a138c68d800f0a26004c0128f6901c62fc4078826e804b054469e8d1b0026038c335811a80373d846b1401581ea0c7c00a80f519860cf409e8096802b03d4007801b004a1f447be907b0412143400a402581ea009418f9074807332c41ed4025803603d4007803d1be600940018df300de13f42df83390ce614343038dc5139a319465d8ca306be0efc68480c700721c6c03240258006003c02e866b0f9e177c012406f821201ba04ac31f01b635fa01ec00f0036017407a80030cd61f3c2ef803d012a0094221874f0b7e015c0328273155a091a012cc6514be30446168c5f06722aec1468024812b025434584ff029e139c072403d8036003c01e806e80cb27546328c67044e317a01ec00f0216019421981b30d160aec22186730286036401e84b30d2e072200dc0990035046e8458c40818329144de81850525006e06080f5001e006c7cc813b2241006e18f907502120c7c39a860d063e000c08d86b9067a04f40d582b517a606c481087e70036093208dc60d02f20e441ea4109863e35fc06d810a818303d4007831f021100f627f80c1007a095a085c513002610cc03281d509ce3fca084c10901b61e3a084c67309fe096c08481b30236042a04bc1710569025604a81b308861d3c02b80970cc233c482f8b0a812f110c3399105012e1d243ea409788861d3c3468bf5012d05be51e8c23162226d42a1851a821316fc19c84e703aa144c0098ffa811f0614047400980120da405040c3a0fe0d9c25684dd024e03e4061810882d7324c3e2823482af1a1c55e414186fe19fc2a18cd70f061e2c1e484730a4a15b4800825d0826180421683c081eb03d482b8141161e000c0ab82e90212049c1b485a501f2252c3c5847308fe1cb40adc4cb085605aa0abc36701e9050607a868720ae000c0a0907f06ce12b407c81270187030c0688a3281870b4c05a8b5306d210f4061894a828303d43438003028241fc26e8108828303d4001872d0006415c335811d0d4a049c215841d20e22d4a093ca5d05a62e0a091c2d316cd04763b88b5c821328a41698b4681f3294c1698b78811f166404740f786ca1c7448f40e581ca272c1b780c1053503d600182d4804b19fc01240eb94b6165452840c381861e2a022c3690089022e5f28bed144e269458185430b2a022a044c43306e2268c5f180892245037652f83031709034e0c280a48127024c20a40c388ee116205dc3d10c8e1924583855c8153150c335855718ea1e2c3248daa8143191c32490d70b4a174204ec66b08220a441e8409b814a0a4437440938f4a08d2022c5a5085632246d284c30e7e1de43d3851f077a149c310804501260cc47ec4089878e3662043d0e5144d) (ReplayFast.packedGroup 6 0x1a1c83f820f0b26137425681891626027c39b807185ae28a2011c0190d0e41fc10780130b261374587802320ba05f4033802b19ee01b63ad83cf1b41019e009890080671a1c83f800109ba0014107402580a639fa011c0190d0e41fc26e84ad002600cc01287931c121fa40188023087e2e5c52c82d311c5009600c868720fe083c009859309ba12b4587866b00da009401880230d4a0da403c875b0eb20f3c2f3855f116223640338d5480db0064343907f09ba12b400981891202244440388c111aa37ac37881030eaa05448878d27067900ce343820f0b2641fc26e84ad002600cc7048031004618540364033802600ca036c6a50e6d00ce343907f041e164c26e84ad112a00cc39b8900806300c416b82dd13f500c646d82d3116d009603787f905a61ff2011c023116500861b485d0803b41740b288ed02220aea00cc031201a00c4338801d004241740c7819701120f848488019000201c40128687041e01b405780130b2640dc25682dd12b62d82044c02500e2007482e800102fa006434384e1041a164c16e80888063004c00e802120ba063c018406d85ba2cea012c0710026008400c801d212241740c78001032e05f405786870ce234f412c8025198616dc83f859302f612b405c806d010e0b744ad836917fe2dca012c021003a00640388d3d0d0e0094107867120ba063c0cb83e12122004c00080af0b2640dc2568087012a256c16e8b7a812b164c8e0408785ba2d1a039c68718e501c6009802100320074038905d031e065c0be9091015e1a1c33888f906d2132c22e875b079e1fbc48b807304b20f8403680b902f501ce34384e100a2077c043407180260074010909120ba063c0cb80af00321a1c3388073012a09640388cc320fe164c2db84ad02f602e4036890112b624ba038c021003a004c00c8070812b41740c7868709c201440ef893280e7004c0108019003a1844038c001012a01c4343820f212241740cb818f04b22d3c2e0800507d61d9c0ac80df087604b409f829680e32d3c82e818f21221a1c33884e109a2014410681cd02ea01ac1f4823308661c440d0401d803a01d2011c2d311ad00760108e19003200841118013003a01c43f480230b5a01cc16b88aa80e70b5c8e0804585ba27da011c7e900e2025403982d311661f641b4804501421694011401d8032004c84784ad0312007404b80131986164c84784ad0312007416b8a2923822972011c8eb0c9a326a00ec8c1120223541b486a705fa027200cc019229e00040b28021169e19c40119091003a004c01884051bfe037a018c68700a1006601080310031029616e89f88063004c0488687041e16dc2c982e9002637bc02d8031012e144c16b8a5314662d4407b81cf1a1a285a018c0311239006601080130032024603f899511d1006634380131986423c2c984ad1bde024400c809b85ae297200cc0131986164c84784ad0d0e37bc0488019012f0b5c523401985d219ac04b82d713e610ac00c883b09fe1e7c52c8abb0f161e1423f87a71aa6149a04bc18303ae10ac5a88928812324cc33580911182247446a842b0d4e0bf468880f101f9024619282230cd6230448e87dd0fb62354215828f0d4e04944f4879d1a221de428f80ec81132cec4418b48810f23e448289190b4a220a032c05302ed01768508abc80a7417484880bf02022af2010c05d0042021c032805301220222029c02100ba021c03280890026014c16e868720fe138466185b71cfe1a1c338905d21222c6449680bf140e34e40808173056e0aec24b8a030d561aa484e80ff01de059c86085690ded014e010805d010e019404482dd00ca0ba4043914f00420174044868720fe330c2db85930026014c5bc84ad012e0d941af87c70f1611fc59b8dff02ca12b43a685ef09fa26bc20090c3071a035a04bc55f0f1611cc1dc8b5306fe2de2044c68720fe12b466185b70b26004c04b89150a861f1c3c1878b079211dc04488f906d245fc22e4089998616dc48a85930d0e0ba4482867f06fe02242b640978d0e41fc2568cc30b6e164c00980970136029466185b70b2619c43fb81fd060a4244278889f114a02bc2cd889c814b19ac05280bb120102961b489008137235c4708369014a1f1a04bc013229e05943fb880105d21a1c83f84ad198616dc2c986110026025c1b2835f118623dc3bc85ef09fa149c210838f074e26bc20090c3071a386a04bd1a90fb61f74485814112550196043805d0042019404b809105ba026c5a185ad09a20da42af80a58f163d94848409b8b4e134421580530136264c1b48b46813725fc0c683692369025e032805d0042004c48e80950cd6134404b88a9015a23fc18280ba812f13440ac85a508561ebc2158d13113d025646b88e506d232242d2808b8e7e1de40ad40658026008402e808700ca022c048c2dd16cd022e009806505ba1a1c0298991170616b421582650c421ea42f081e90113068c55e4065923a453c17480650b4a24ca032c7f709a22004461877900ca148421581ae810f008403ac07f00e9020616e82d7127501fe16e82d7141101d600988e900262652039c2d3115501c603882dd05ae27f2038c8b905a62372037c2dd05ae20a2032cdff0a4d01760be905d00b901861b480a880bb004c50e405183722af2023c7ad06e100c633588d51256244448580471181)) (q (ReplayFast.packedGroup 6 0x14016401380260b0c16782cb1072000c4024013800a213c16d82e3104a000c3fd4007801a003c0028485183e00040658013000e212c4228843104a0dfc05a838b1dee166442440078026001455a8005183e004c56a8005001a307c000800f090a032c0098035007e001c1bf838b1dee167456f403f800a12140068001002600d460f800f019600fc4ef89d9115a16841bf838b1ded00fe00282d711a1001e6b6800f0002032c00282791d7a1f7c85c838b000e25544ac895712ba0d8c1bf823b1dd500d605980b113ad001e13c87df000e01a45458a9306fe3bdc2cc8a9080270b0c0068001146612140068001058628a4161800d0002307c009837f14a5004e21e80d5001e121400680010d3e12b41078677058612243b0875718da20c45368d83193900360078005002a1a7c242820f0d0612b433b8013000600d416382cb0ffa236447088d7001a31b41bf843d0bc500d60098003000a234416e8a868027004c002803305a6279a019c005150d004e16182c7105227dc4fc8a01087a31b406a837f0bc50046008800513ce0b1c5044011800a0b0c1698a86801f001427d8035002a004c34f8535041e04cc020814309b6121432d803f0d060e2c0b6810d006604e435e801104fe34840074011802a001431880471a4238840f18a39002100ce85c812907fa424421b86310065010609a82ed008100fe29a867109f60c8c08686bb007e0eca01ac76f006a05346ab4035806a1dbc0b185750e6605146b48436806b1dbc0b184fb1d3a05246a0814d028a355c09a80ab0d7a0ff40318c790d75003e007832c806700147108d210fe100a656682c31499005600a82d48027083c32d8671000a004c08b83230aea0ecc2794013805200cc09e80128067136c242869f095a083c01a838b0092057c3b78005191e1b9c1798505015e2c2476f8cc7087a00cc68182e480931af485c84fb0e4a04ec09b40458096364a020c3fd02da01ea01fc2e70da500d6341868909c900ce2588cd48063001446082c311a100be38280f312f100ae513800505862a9200ac0030029008e2d2859d1491007e5d1870f07620e5c716401d919e0b0c45f4015800a0102009c14b191d003e00785b1068616b4621400f86860e04493400d918a035446c40058026005482e800d0d1a424401f80310006003c02a802f008a2c3c80682e9041e001400e818f04660e0c00f843b0105007e1b8843314c10076006868d002a003c0098003005e011483f84ad05d246bc018900d20ba424401f805500b202bc35086ab12e204041418319056e1ba40828477087e241c3b281ca802b003400986750062267c3468003001e00bc0228b0f201a016c0288349007e00540c78233003e0f841f684a5004630842b984ad1b8e00ac16e801d0b622db200ac00f0026000c0178031001a01441a491af0cda016c01f8045201a1a3433a82a9050601240808a6920ce280c6fa849b0b26046400a86c50bee00cc26581e08067237c4518085124100360098031001a40340178003001e0112015c8df1226200c47d89210cda222a006c031002600348488df120ba1a2c0018053031e00fc11983eb229e003c01780450066330c3c9857d006a198c015805d06e2098202ec00301064674123403580621a2c0078013000600bc0228033001a014c27d905d0cea260c120803507660ae201ac143027a1b52019c013001a417401890911be207b405c868b0006014c8a7800f005e011433a84f509c208340e6857d006a01ac2708616801b003c0098003005e0114018868b00a2003401980050d5d003601880131be206d40078003005e011433a8dd7001a10142d58165169e037a018c013005e00c202dd05d0025014684880128063000c0078031008b372c49182dd16dd00c6001868700ba4172017c001002500ae8688abc804b3a445e8839b074e3f42011c68d17e900662ce80928027003c5278013001e0b6c62940158d4a3072009c00f08ca003c0098d51124a003c00a40138026415c0078925002b0b5c527401380e6330c02f81f3063e029c19e400f80320054009800f126a0b745c240198002006400a800f05ae297a00cc0150026003c49a40158d0e0064107907f09ba2c3c3388013002a16dc0128023005600bc0228593095a438403f85f104ee1d0487c805b0a621aec12d80cb05820232017cb0f00261a1c83f84dd041e16dc0128593095a01141b484550eb60f3c6358a1d0ab6150c16b89488057004c343801920fe137410780150b6e00940388022804b0194028818f20b9008e00c8013002a008c0488687041e41fc19f8b0f005616dc2c984ad0ce20664870802509f643e465e862f04b61b4c01780e0804b0da405e875b079e335c45d8cd91149008e343907f09ba019a00ac6870032083c2c9907f09ba12b40118025212202bc82e817d006201b400a40318002021a012c023013601d400c8b0f004600c40228e090049011621f843d05ae28aa012c025028e1a1c107859320fe12b439b81890d0e41fc2568b97106a1e7c298841e80630064343907f09ba01c2012c68720fe004c26e80250d0e083c2c9907f09ba12b4587801300de382404080310302011421f888306d202945838cd8808b0b5c022406f80260664343907f09ba032c03c80810fd20a0c037818104ca3ba404480b300890226168842680f3) (q (ReplayFast.packedGroup 6 0x8a002c009058600ec460800700120b0c1678015148e2c3c16380050b7a16ec009800b140a27fc4fc84bf06fe035400780d113ed003e26e882707163cda005c01d001e002416182cf002a002c523400f80120b0c1678015148e003c26e8007002616f42c98b0f0042292c5168a1f076e2842010c00905860b3c00a8a4709ba12b400980070b7a2c3c2a18021004a2864506802d0b9d00960688035141500865128a2f0056284a00ec00905860b3c00a8a47001e137400380130b7a164c5878a59149e007c519816b1451004e003800905860b3c00a85bb14a5002601d80310026009c2dd8009000a2b5200dcc8906d2022a004c029007a009c0048033007600c4169801b161e004c00285bd159e02c40098593000a150c00e8ab115460084636401d8616001400e806115390076002804a8037001426e800f150d0026355803d00660c2c0588113004e0b4c33780130b2600140048037024605942de8155150629f4268842b004a006c3bc8d11030a3224694895314ea34342194009807a009c01d800900620ba400980050b7a00bc04c8adf156a2b1400c8ada8013009c009803d003a12b4019830b000a00fc2de8acf15be2b140048aa6806700f40138029008219c40028033005e1a04428402f803a12b4002802f05d22b3c0028ac5000a2a6c0028039156900be0028acf0a86004c2c98005158a2a9c0178a9a80670b4c01940418052009c338803d05a6004c0028b0f008216f4021883f150629f453b8603097e29cc01ac365123e251c01a404380520014428831d0edd010601380290d5619c42b080130076001404887fb09e643e431785c0805300fc01e82d3000a2a1c0098593030e00145678a7112c61a9c014403f807600c200dc0fd0c96006a01ec00513cd00ee165800505ae279a014c309007900962688076801f000400e908f13ce007401f800f0b6a1e548478a3301aa0dfc25f838b1e6e372477a401f8002297200ec01f003a0124145907f0cbe16d43ca8029019e0a642548cb9008e10cc0d7851303ba0e2401240298092007c3ca908f00760b0c014403b8092007c00e828b001e423c01d8625019601048e5403b8092007c00785b50f2a423c01d40419de20da419a403b851606bc2898eff1b6e0b0c1c480411fd900a655884b51545007e16b869f211e0b0c00f401d8092423c1618adf05860a2c83f865b0d3e423c2de909f003a09dc2f88029003e00ec021812f0089007e2de88d0803b16d434f908f0b7a427c161828b033206f400e803b11a1007684787950d3e0b0c2de909f0b6a0b141458199003a18cc00f4049858600fc8478acf0a8601241af869f0b26155c3c183c920fe19dc3ca8ab506fe15b40d186110ce240dc3c58473009a013c21084bf2001013601f8795211e2ad41bf869f0b26013425f83b8809f423c567804f02fa06140ff827312c5013e3ca85b5058a1a7c4be801e809300fc83f865f0f2a423c1618ab5159e012456280cf00970344553404980722a6c06884a9154d011e35e8298807f00fc2da908f05862b5201fc0010b6a294a007c5b5015e4244007804714a5003e3ca803f001e02bc090403f807e02bc023907f2122197c2da879506fe28a43728299148e144c5a882c5096e3fb2023c2c3001d00fe05a800f015e42443ca8a33008e291c01f88c1087a293c0d2896721ad00fe3ca803f1465011e0579091089e189443e403f820e29740688a4e801f41fc05790910cb6197c2da869f0f2a423c55a8ad513ce003c2de8acf007e2a9c05b802b10a21eb454d403f8dca1b8c01f80391535003e83f80af2122423c4f3866f0f2a2ad432f804910a202dc1858aa70dca1b8c14c8ac51536003c18b835f008e0fbc08f8522809341fc0579091211e279c32f812b016a2a9a023c50715810106569837f156100fe16b88c8805b03cc016403d8a86034a01cc59901ed00de00289e2806b16744ce402d8b4a1bba015cd831b62247a014ce5f214a091200ec0a3115a225c0c288ca802b00540148001003900a60018a5e800f004c1618007148e000c0098007058e0b2c00088dc8027001c0028ac5002e004c013c0050efe2b82009c005159e307c56a80170026279c0138adf0b2a083c3428ab50cb6001c34e80f700322a6c56d84fd1b2d009e002800d041e1a1455a8677183e2b546b689630b3203dc0478a9b0bee17bc3c4401780020032009c00513ce0b5c018400f8846071a006c005150e0b4c16e89e700062342003c00709b60034016800f000a00d485c86bd00ae2b4400b8037107a00ac00984f9004e10241fa803d19a20da401440278d661adc01e4013800e136c006802d002a007435e8ad10056132c00790b9007e20f402b8037004e004c002804706c601a46698cd11de23bcc4a681151ada151c29a80cd07ca1a2401c4035800e136c006802d002a007400780350092010201ac00709b600340168015006a0072024c161022900d601a84db000a012c1618add00922b32025c03509b6293452d80498b4a058419e8149065900f627c8005009e097c26580490586296452d803d1499012656c8add007a2b32020c005129a004c03e804700d20102023c00521e22852020c49d007f20f441b401d800a039c4f2800501ce0072006c00709b6000400a4007801a0004003802d0bf60014016800715c100d613c87de805b) (ReplayFast.packedGroup 2 0x28001000e000c47482c70019001e1658017000b001401f8d8b0021001600482c3058e282400482c3003e00241618a4f000e001400482c3059e005401f8d51003628a41748a531466002c01c8a59126e285a005ca53003228ca003c00905860b3c00a803f1aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34374 : (runProg 6 (evenMask 217) (s34374,get4 s34374 0) p34374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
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
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34374 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4914,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1018 u92 92),Z5347,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1971,(R Z5805 u114 114),Z1971,Z1971⟩,⟨(R Z2849 u63 63),Z6757,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5031 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1233 u72 72) u87 87),Z5439,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2207,Z5972,Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z6865,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,(R (R Z5156 u63 63) u127 127),Z606,Z606⟩,⟨(R u62 Z1510 62),Z5547,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6248,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z7168,Z3500,Z3500⟩⟩,⟨⟨Z877,Z5238,Z877,Z877⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨Z2656,Z6528,Z2656,Z2656⟩,⟨Z3763,Z7605,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4935,Z35,Z35⟩,⟨(R (R Z1075 u69 69) u87 87),Z5377,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2030,(R Z5829 u109 109),Z2030,Z2030⟩,⟨(R (R Z2904 u54 54) u64 64),Z6789,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z5066,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1347 28),Z5469,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨Z3124,Z6884,Z3124,Z3124⟩⟩,⟨⟨Z666,(R Z5180 u114 114),Z666,Z666⟩,⟨(R u79 Z1591 79),Z5578,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6324,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z7230,Z3566,Z3566⟩⟩,⟨⟨(R Z916 u114 114),(R Z5271 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1828 36),Z5736,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2676 36),Z6632,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3823,Z7723,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R Z5397 u114 114),Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2938 57),Z6815,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z484,(R (R Z5087 u63 63) u127 127),Z484,Z484⟩,⟨(R u28 Z1396 28),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u12 Z2252 12),Z6100,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3320,Z6909,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5199,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5613,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2507,Z6372,Z2507,Z2507⟩,⟨Z3654,Z7287,Z3654,Z3654⟩⟩,⟨⟨Z970,(R Z5299 u114 114),Z970,Z970⟩,⟨Z1873,Z5757,Z1873,Z1873⟩,⟨(R (R Z2715 u100 100) u114 114),Z6708,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3862,Z7789,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4981,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5418,Z1182,Z1182⟩,⟨Z2166,Z5869,Z2166,Z2166⟩,⟨(R u121 Z2958 121),Z6838,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z548 12),Z5122,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R Z5508 u63 63) u127 127),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6176,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3386,Z7074,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z794 79),Z5220,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1713 36),Z5634,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,⟨Z3718,Z7471,Z3718,Z3718⟩⟩,⟨⟨(R u28 Z987 28),Z5323,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,Z5779,Z1925,Z1925⟩,⟨Z2767,Z6735,Z2767,Z2767⟩,⟨Z4319,Z7816,Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4921,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5351 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1975,(R (R Z5810 u63 63) u127 127),Z1975,Z1975⟩,⟨(R (R Z2873 u87 87) u127 127),Z6761,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z5040,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5454,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z5988,Z2213,Z2213⟩,⟨(R u121 Z3058 121),Z6869,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z623 u15 15),Z5163,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u62 Z1518 62),(R (R Z5558 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2412,Z6268,Z2412,Z2412⟩,⟨Z3506,Z7190,Z3506,Z3506⟩⟩,⟨⟨Z887,Z5242,Z887,Z887⟩,⟨(R (R Z1815 u67 67) u100 100),Z5712,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2661,Z6580,Z2661,Z2661⟩,⟨Z3780,Z7621,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4939,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R Z5381 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2044,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2044,Z2044⟩,⟨Z2911,Z6794,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z415 65),Z5070,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5473 u109 109),Z1358,Z1358⟩,⟨Z2240,Z6043,Z2240,Z2240⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6888,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z683,Z5185,Z683,Z683⟩,⟨(R u28 Z1611 28),Z5584,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2485,Z6331,Z2485,Z2485⟩,⟨Z3596,Z7261,Z3596,Z3596⟩⟩,⟨⟨Z940,Z5278,Z940,Z940⟩,⟨(R u36 Z1832 36),(R Z5741 u114 114),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2680 36),Z6652,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3828,Z7770,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4960 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5403 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5857 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2943 57),Z6821,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u76 76),Z5095,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1401 28),(R Z5495 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2256 36),Z6116,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5203,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1672 1),Z5618,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6392,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3671,Z7393,Z3671,Z3671⟩⟩,⟨⟨Z974,Z5305,Z974,Z974⟩,⟨Z1888,(R Z5764 u109 109),Z1888,Z1888⟩,⟨Z2731,Z6715,Z2731,Z2731⟩,⟨Z3873,Z7793,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z267,Z4987,Z267,Z267⟩,⟨Z1203,(R Z5423 u109 109),Z1203,Z1203⟩,⟨Z2175,Z5874,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6852,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5126 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1450,(R Z5513 u109 109),Z1450,Z1450⟩,⟨(R (R Z2294 u76 76) u100 100),Z6192,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3428,Z7084,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z5225,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1726 36),(R Z5638 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,Z6464,Z2632,Z2632⟩,⟨Z3735,Z7483,Z3735,Z3735⟩⟩,⟨⟨Z993,Z5327,Z993,Z993⟩,⟨(R (R Z1945 u46 46) u54 54),Z5784,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6741,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4441,Z7824,Z4441,Z4441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4926,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1047,(R Z5367 u114 114),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z6772,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5053 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1302 28),(R Z5458 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z6004,Z2220,Z2220⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5171 u63 63) u109 109) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1554,(R Z5564 u109 109),Z1554,Z1554⟩,⟨(R u79 Z2434 79),Z6288,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3521,Z7196,Z3521,Z3521⟩⟩,⟨⟨Z901,(R (R Z5246 u63 63) u127 127),Z901,Z901⟩,⟨(R u36 Z1820 36),(R (R Z5716 u63 63) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2665,Z6596,Z2665,Z2665⟩,⟨Z3787,Z7652,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4944 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5388,Z1088,Z1088⟩,⟨Z2070,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2070,Z2070⟩,⟨Z2920,Z6802,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z452 12),Z5075,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1385,Z5478,Z1385,Z1385⟩,⟨(R u36 Z2244 36),Z6056,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6893,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z693,Z5190,Z693,Z693⟩,⟨(R u28 Z1618 28),Z5601,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2493,Z6343,Z2493,Z2493⟩,⟨Z3613,Z7268,Z3613,Z3613⟩⟩,⟨⟨Z945,(R (R Z5286 u109 109) u114 114),Z945,Z945⟩,⟨(R u36 Z1836 36),(R (R Z5746 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2685 36),Z6668,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3833,Z7775,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4965 u63 63) u127 127),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u7 Z1137 7),Z5410,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R (R (R Z5861 u63 63) u114 114) u127 127),Z2145,Z2145⟩,⟨(R u57 Z2947 57),Z6827,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R (R Z5101 u63 63) u127 127),Z493,Z493⟩,⟨(R u28 Z1405 28),Z5499,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z6138,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3341,Z7008,Z3341,Z3341⟩⟩,⟨⟨Z758,Z5208,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5623,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6408,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,Z7457,Z3689,Z3689⟩⟩,⟨⟨(R u28 Z978 28),Z5310,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1897,Z5770,Z1897,Z1897⟩,⟨(R Z2741 u54 54),Z6720,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3877,Z7800,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z290,Z5008,Z290,Z290⟩,⟨Z1207,(R (R Z5430 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2185,Z5930,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6857,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5142 u114 114),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1470,Z5517,Z1470,Z1470⟩,⟨(R Z2316 u46 46),Z6212,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3454,Z7148,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),(R Z5229 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R (R Z5642 u63 63) u114 114) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2642,Z6484,Z2642,Z2642⟩,⟨Z3741,Z7547,Z3741,Z3741⟩⟩,⟨⟨Z1002,Z5336,Z1002,Z1002⟩,⟨Z1951,(R (R Z5788 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u126 Z2813 126),Z6745,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4633 u109 109),Z7834,(R Z4633 u109 109),(R Z4633 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4931 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5373,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),(R (R Z5825 u109 109) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2897,Z6785,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z343 7),Z5059,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1339 u89 89) u94 94),Z5462,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨Z2225,Z6020,Z2225,Z2225⟩,⟨(R (R Z3119 u92 92) u128 128),Z6879,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z655,Z5175,Z655,Z655⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z5573 u114 114),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2461,Z6304,Z2461,Z2461⟩,⟨Z3534,Z7201,Z3534,Z3534⟩⟩,⟨⟨(R Z912 u114 114),Z5266,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1824 36),(R Z5728 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2669 36),Z6611,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3803,Z7672,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4950,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5393 u109 109),Z1105,Z1105⟩,⟨(R (R Z2080 u72 72) u103 103),Z5848,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2928 u128 128),Z6811,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z472,Z5081,Z472,Z472⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5482 u109 109) u114 114),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2248,Z6076,Z2248,Z2248⟩,⟨(R u126 Z3207 126),Z6897,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z704 u94 94),Z5194,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5608,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2503 u128 128),Z6352,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,Z7278,Z3644,Z3644⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5292 u114 114),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u36 Z1842 36),(R (R Z5751 u63 63) u127 127),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2699,Z6684,Z2699,Z2699⟩,⟨Z3854,Z7783,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4975,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5414 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,(R (R Z5865 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u121 Z2951 121),Z6833,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,Z5118,Z535,Z535⟩,⟨(R u28 Z1409 28),Z5504,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2271,Z6160,Z2271,Z2271⟩,⟨Z3378,Z7049,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z777 12),Z5213,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1703 65),(R Z5628 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u54 54),Z6428,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3710,Z7463,Z3710,Z3710⟩⟩,⟨⟨Z983,Z5318,Z983,Z983⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5775 u114 114),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨Z2757,Z6726,Z2757,Z2757⟩,⟨Z4127,Z7809,Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5017,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1226,(R Z5435 u109 109),Z1226,Z1226⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6861,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5150,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5532,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u126 Z2388 126),Z6232,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7158,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u114 114),(R (R Z5646 u63 63) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,Z6508,Z2646,Z2646⟩,⟨Z3759,Z7576,Z3759,Z3759⟩⟩,⟨⟨Z1009,Z5343,Z1009,Z1009⟩,⟨Z1963,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1963,Z1963⟩,⟨Z2826,Z6751,Z2826,Z2826⟩,⟨Z4905,Z7848,Z4905,Z4905⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4915 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1020 u92 92),Z5348,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1972,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1972,Z1972⟩,⟨(R Z2850 u63 63),Z6758,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5032 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1234 u72 72),Z5440,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2208,Z5976,Z2208,Z2208⟩,⟨(R u121 Z3046 121),Z6866,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,(R Z5157 u109 109),Z609,Z609⟩,⟨(R u62 Z1513 62),Z5549,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2396 u109 109),Z6252,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3501,Z7170,Z3501,Z3501⟩⟩,⟨⟨Z879,(R Z5239 u109 109),Z879,Z879⟩,⟨Z1805,(R (R Z5651 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2658,Z6532,Z2658,Z2658⟩,⟨Z3775,Z7607,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4936 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z5378,Z1076,Z1076⟩,⟨(R u36 Z2041 36),(R Z5830 u109 109),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2905,Z6790,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z398 1),(R Z5067 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1349 28),Z5470,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2237,Z6036,Z2237,Z2237⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6885,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z675 u46 46),(R Z5181 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5580 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6325,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,Z7233,Z3568,Z3568⟩⟩,⟨⟨Z917,Z5272,Z917,Z917⟩,⟨(R u36 Z1829 36),(R (R Z5737 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2677,Z6636,Z2677,Z2677⟩,⟨Z3824,Z7728,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4956,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),Z5400,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5854 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),Z6816,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,Z5088,Z485,Z485⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5492,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u36 Z2253 36),Z6104,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3321,Z6911,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5200 u109 109),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1659,Z5614,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6376,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,Z7288,Z3658,Z3658⟩⟩,⟨⟨Z971,(R Z5301 u114 114),Z971,Z971⟩,⟨Z1877,Z5759,Z1877,Z1877⟩,⟨(R (R Z2716 u100 100) u114 114),Z6709,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3863,Z7790,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨Z2169,(R (R Z5870 u63 63) u127 127),Z2169,Z2169⟩,⟨(R u121 Z2959 121),Z6848,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5123,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5510,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2291 u76 76),Z6180,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3388,Z7075,Z3388,Z3388⟩⟩,⟨⟨Z800,(R (R Z5221 u63 63) u127 127),Z800,Z800⟩,⟨(R u36 Z1723 36),Z5635,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2619,Z6452,Z2619,Z2619⟩,⟨Z3719,Z7474,Z3719,Z3719⟩⟩,⟨⟨(R u28 Z988 28),Z5324,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1928,Z5780,Z1928,Z1928⟩,⟨Z2769,Z6736,Z2769,Z2769⟩,⟨(R (R Z4367 u63 63) u127 127),Z7817,(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4922,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,Z5363,Z1032,Z1032⟩,⟨Z1976,(R (R Z5813 u63 63) u127 127),Z1976,Z1976⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6762,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5041 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z5455,Z1288,Z1288⟩,⟨Z2216,Z5996,Z2216,Z2216⟩,⟨(R u121 Z3059 121),Z6870,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5164 u63 63) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u62 Z1519 62),(R Z5559 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6272,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3510,Z7193,Z3510,Z3510⟩⟩,⟨⟨Z891,Z5243,Z891,Z891⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5713,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2662,Z6584,Z2662,Z2662⟩,⟨Z3782,Z7623,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4941,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1081,(R Z5382 u109 109),Z1081,Z1081⟩,⟨(R u36 Z2047 36),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2914,Z6795,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5072 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1359,(R Z5475 u114 114),Z1359,Z1359⟩,⟨Z2241,Z6044,Z2241,Z2241⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6889,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z685,(R (R Z5186 u63 63) u127 127),Z685,Z685⟩,⟨(R u28 Z1612 28),(R (R Z5586 u63 63) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2487,Z6332,Z2487,Z2487⟩,⟨Z3609,Z7265,Z3609,Z3609⟩⟩,⟨⟨Z941,Z5283,Z941,Z941⟩,⟨(R u36 Z1833 36),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2681,Z6656,Z2681,Z2681⟩,⟨Z3829,Z7771,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5405 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5858 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2944 57),Z6822,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5096 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5496 u114 114),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z6124,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3331,Z6938,Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5205,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5619 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6396,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3674,Z7439,Z3674,Z3674⟩⟩,⟨⟨(R u28 Z975 28),Z5307,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1893,(R Z5766 u109 109),Z1893,Z1893⟩,⟨Z2732,Z6716,Z2732,Z2732⟩,⟨Z3874,Z7796,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z268,Z4988,Z268,Z268⟩,⟨Z1204,(R Z5425 u114 114),Z1204,Z1204⟩,⟨Z2177,Z5890,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6854,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5138,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1459,Z5514,Z1459,Z1459⟩,⟨Z2308,Z6200,Z2308,Z2308⟩,⟨Z3441,Z7145,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),Z5226,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5639 u114 114),Z1729,Z1729⟩,⟨Z2634,Z6468,Z2634,Z2634⟩,⟨Z3737,Z7484,Z3737,Z3737⟩⟩,⟨⟨Z997,Z5330,Z997,Z997⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5785 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6742,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4453,Z7825,Z4453,Z4453⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4927,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,Z5370,Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z5821 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z6775,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5056 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1313,Z5459,Z1313,Z1313⟩,⟨Z2221,Z6008,Z2221,Z2221⟩,⟨(R Z3092 u64 64),Z6876,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z652,(R Z5172 u114 114),Z652,Z652⟩,⟨(R Z1574 u15 15),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6292,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩,⟨⟨Z902,(R Z5260 u109 109),Z902,Z902⟩,⟨(R u36 Z1821 36),Z5723,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2666,Z6600,Z2666,Z2666⟩,⟨Z3789,Z7656,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4946 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u54 54),(R (R Z5389 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5844,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2923,Z6806,Z2923,Z2923⟩⟩,⟨⟨(R u12 Z453 12),Z5078,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1387,Z5479,Z1387,Z1387⟩,⟨Z2245,Z6060,Z2245,Z2245⟩,⟨(R u126 Z3197 126),Z6894,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5191 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1623 28),(R Z5602 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2495,Z6344,Z2495,Z2495⟩,⟨Z3615,Z7270,Z3615,Z3615⟩⟩,⟨⟨Z952,(R Z5288 u109 109),Z952,Z952⟩,⟨(R u36 Z1837 36),Z5748,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2686 36),Z6672,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3835,Z7777,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4966,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u7 Z1139 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6828,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z5107 u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5500,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2261 12),Z6140,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3372,Z7037,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z770 12),Z5209,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1698 65),(R (R Z5624 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u114 114),Z6416,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3696,Z7458,Z3696,Z3696⟩⟩,⟨⟨(R u28 Z979 28),(R (R Z5311 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1903,Z5771,Z1903,Z1903⟩,⟨(R Z2744 u54 54),Z6723,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3878,Z7801,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z291,Z5010,Z291,Z291⟩,⟨Z1219,Z5432,Z1219,Z1219⟩,⟨Z2186,Z5956,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6858,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5144,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1471,Z5518,Z1471,Z1471⟩,⟨(R Z2318 u46 46),Z6216,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3456,Z7150,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),Z5230,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u100 100),Z5643,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,Z6488,Z2643,Z2643⟩,⟨Z3754,Z7548,Z3754,Z3754⟩⟩,⟨⟨Z1003,(R (R Z5339 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1953,(R Z5792 u109 109),Z1953,Z1953⟩,⟨(R u126 Z2818 126),Z6746,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4669 u63 63) u127 127),Z7843,(R (R Z4669 u63 63) u127 127),(R (R Z4669 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4932,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5374 u109 109),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),(R (R Z5826 u109 109) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6786,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z5060,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5463 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨(R (R Z3120 u92 92) u128 128),Z6880,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z657,Z5176,Z657,Z657⟩,⟨Z1580,(R Z5575 u114 114),Z1580,Z1580⟩,⟨Z2463,Z6308,Z2463,Z2463⟩,⟨Z3545,Z7219,Z3545,Z3545⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5267 u63 63) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1825 36),(R Z5729 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2671,Z6612,Z2671,Z2671⟩,⟨Z3805,Z7683,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4951 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5394 u109 109),Z1108,Z1108⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5849 u63 63) u127 127),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R Z2929 u128 128),Z6812,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z473,Z5083,Z473,Z473⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z5483 u109 109),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u12 Z2249 12),Z6080,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6898,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5195,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5610,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2504 u128 128),Z6356,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3645,Z7283,Z3645,Z3645⟩⟩,⟨⟨(R Z967 u67 67),Z5295,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u36 Z1843 36),(R (R Z5752 u63 63) u127 127),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2701,Z6688,Z2701,Z2701⟩,⟨Z3859,Z7785,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z4977,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z5866,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2954 121),Z6834,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z5119 u109 109),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5505 u63 63) u127 127),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2274,Z6168,Z2274,Z2274⟩,⟨Z3382,Z7051,Z3382,Z3382⟩⟩,⟨⟨(R Z782 u15 15),(R Z5216 u114 114),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u65 Z1704 65),(R Z5630 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,Z6432,Z2584,Z2584⟩,⟨Z3712,Z7465,Z3712,Z3712⟩⟩,⟨⟨(R u28 Z984 28),(R Z5319 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5776 u114 114),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2758,Z6731,Z2758,Z2758⟩,⟨(R (R Z4185 u63 63) u127 127),Z7810,(R (R Z4185 u63 63) u127 127),(R (R Z4185 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5019,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5436,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2200,Z5964,Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z6862,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z5151 u114 114),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u62 Z1504 62),Z5538,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),Z6236,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩,⟨⟨(R Z859 u89 89),(R (R Z5234 u63 63) u127 127),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5647,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2647,Z6512,Z2647,Z2647⟩,⟨Z3760,Z7584,Z3760,Z3760⟩⟩,⟨⟨Z1012,(R Z5344 u109 109),Z1012,Z1012⟩,⟨Z1965,Z5798,Z1965,Z1965⟩,⟨Z2828,Z6752,Z2828,Z2828⟩,⟨Z4906,Z7849,Z4906,Z4906⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4919,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1021 u92 92),Z5349,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1973,Z5807,Z1973,Z1973⟩,⟨Z2852,Z6759,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5441,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z5980,Z2210,Z2210⟩,⟨(R u121 Z3047 121),Z6867,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z620 u15 15),Z5158,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u62 Z1515 62),(R (R Z5550 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨Z3503,Z7176,Z3503,Z3503⟩⟩,⟨⟨Z882,Z5240,Z882,Z882⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5652 u63 63) u127 127),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2659,Z6572,Z2659,Z2659⟩,⟨Z3776,Z7613,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4937,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5379,Z1077,Z1077⟩,⟨(R u36 Z2042 36),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2908,Z6791,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z404 1),Z5068,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1352,Z5471,Z1352,Z1352⟩,⟨Z2238,Z6040,Z2238,Z2238⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6886,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5182 u63 63) u114 114) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1606,Z5582,Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z6328,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3583,Z7242,Z3583,Z3583⟩⟩,⟨⟨Z926,Z5275,Z926,Z926⟩,⟨(R u36 Z1830 36),(R Z5738 u114 114),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2678 36),Z6644,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3826,Z7729,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),Z5401,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5855 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z6817,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,Z5089,Z486,Z486⟩,⟨(R u28 Z1398 28),(R (R Z5493 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,Z6108,Z2254,Z2254⟩,⟨Z3322,Z6912,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5201,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1663 1),Z5615,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6380,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7299,Z3663,Z3663⟩⟩,⟨⟨(R u28 Z972 28),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1879,(R (R Z5760 u63 63) u127 127),Z1879,Z1879⟩,⟨(R Z2717 u100 100),Z6712,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3866,Z7791,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4985 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,Z5421,Z1195,Z1195⟩,⟨Z2171,(R (R Z5871 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z551 12),Z5124,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1416 28),Z5511,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6184,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3425,Z7078,Z3425,Z3425⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5222,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u36 Z1724 36),Z5636,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2620,Z6457,Z2620,Z2620⟩,⟨Z3722,Z7480,Z3722,Z3722⟩⟩,⟨⟨Z989,Z5325,Z989,Z989⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨Z2770,Z6737,Z2770,Z2770⟩,⟨Z4393,Z7822,Z4393,Z4393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4923,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,Z5364,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z5814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6763,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1290 28),(R Z5456 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2217,Z5999,Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z6872,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u79 Z628 79),(R Z5165 u109 109),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u62 Z1520 62),(R (R Z5560 u109 109) u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2426 u15 15) u63 63),Z6276,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,⟨Z3517,Z7194,Z3517,Z3517⟩⟩,⟨⟨Z892,Z5244,Z892,Z892⟩,⟨(R (R Z1817 u67 67) u103 103),Z5714,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2663,Z6588,Z2663,Z2663⟩,⟨Z3783,Z7628,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4942,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5384 u114 114),Z1082,Z1082⟩,⟨(R u36 Z2048 36),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2916,Z6799,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z422 65),Z5073,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨Z2242,Z6048,Z2242,Z2242⟩,⟨(R u62 Z3183 62),Z6890,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z689,Z5187,Z689,Z689⟩,⟨Z1614,Z5598,Z1614,Z1614⟩,⟨Z2489,Z6340,Z2489,Z2489⟩,⟨Z3610,Z7266,Z3610,Z3610⟩⟩,⟨⟨Z942,(R (R Z5284 u63 63) u127 127),Z942,Z942⟩,⟨(R u36 Z1834 36),Z5744,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2682 36),Z6660,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3830,Z7772,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4962,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5406 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),(R (R (R Z5859 u63 63) u114 114) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2945 57),Z6824,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z490 u76 76),Z5098,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1403 28),(R Z5497 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u12 Z2258 12),Z6128,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3335,Z6939,Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5206,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1692 65),Z5620,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,Z7443,Z3675,Z3675⟩⟩,⟨⟨Z976,Z5308,Z976,Z976⟩,⟨Z1894,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1894,Z1894⟩,⟨Z2735,Z6717,Z2735,Z2735⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z269,Z4989,Z269,Z269⟩,⟨Z1205,Z5426,Z1205,Z1205⟩,⟨Z2180,Z5902,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6855,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5140 u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1461,(R Z5515 u114 114),Z1461,Z1461⟩,⟨Z2310,Z6204,Z2310,Z2310⟩,⟨Z3443,Z7146,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R Z5227 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,(R Z5640 u114 114),Z1743,Z1743⟩,⟨Z2637,Z6472,Z2637,Z2637⟩,⟨Z3738,Z7490,Z3738,Z3738⟩⟩,⟨⟨Z999,Z5331,Z999,Z999⟩,⟨(R (R Z1949 u46 46) u54 54),Z5786,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6743,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4457,Z7827,Z4457,Z4457⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4928,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,Z5371,Z1058,Z1058⟩,⟨(R u7 Z1990 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z6780,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z341 7),Z5057,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5460,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2223,Z6012,Z2223,Z2223⟩,⟨Z3105,Z6877,Z3105,Z3105⟩⟩,⟨⟨Z653,Z5173,Z653,Z653⟩,⟨(R (R Z1577 u15 15) u63 63),Z5570,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,⟨Z3527,Z7199,Z3527,Z3527⟩⟩,⟨⟨Z904,Z5261,Z904,Z904⟩,⟨(R u36 Z1822 36),(R (R Z5724 u63 63) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2667,Z6604,Z2667,Z2667⟩,⟨Z3800,Z7658,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4948,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1102 u54 54),(R Z5390 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5845,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R Z2925 u128 128),Z6807,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u12 Z456 12),Z5079,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5480 u63 63) u127 127),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u12 Z2246 12),Z6068,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3198 126),Z6895,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5192 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1630 u64 64),Z5606,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2498,Z6345,Z2498,Z2498⟩,⟨Z3619,Z7273,Z3619,Z3619⟩⟩,⟨⟨Z958,(R Z5290 u109 109),Z958,Z958⟩,⟨(R u36 Z1838 36),(R (R Z5749 u63 63) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2688,Z6676,Z2688,Z2688⟩,⟨Z3837,Z7780,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z4968,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u7 Z1141 7),Z5412,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z5863,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2949 121),Z6831,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5114 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 Z1407 28),(R (R Z5502 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z6144,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3373,Z7038,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z771 12),Z5211,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1700 65),(R Z5625 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6420,Z2576,Z2576⟩,⟨Z3707,Z7461,Z3707,Z3707⟩⟩,⟨⟨Z980,(R (R Z5312 u63 63) u127 127),Z980,Z980⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5772,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2752,Z6724,Z2752,Z2752⟩,⟨Z3879,Z7803,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z293,(R (R Z5011 u63 63) u127 127),Z293,Z293⟩,⟨Z1221,Z5433,Z1221,Z1221⟩,⟨Z2187,Z5957,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6859,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5145,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5519,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R Z2320 u46 46),Z6224,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3458,Z7154,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),Z5231,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5644,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2644,Z6492,Z2644,Z2644⟩,⟨Z3756,Z7557,Z3756,Z3756⟩⟩,⟨⟨Z1006,Z5341,Z1006,Z1006⟩,⟨Z1954,(R Z5793 u109 109),Z1954,Z1954⟩,⟨(R Z2821 u114 114),Z6747,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨(R (R Z4671 u63 63) u127 127),Z7844,(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4933,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5375,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6787,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z387,Z5062,Z387,Z387⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2233,Z6028,Z2233,Z2233⟩,⟨(R Z3121 u92 92),Z6881,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z660,(R (R Z5177 u63 63) u127 127),Z660,Z660⟩,⟨(R u79 Z1582 79),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2472,Z6316,Z2472,Z2472⟩,⟨Z3550,Z7222,Z3550,Z3550⟩⟩,⟨⟨(R Z914 u114 114),Z5268,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1826 36),(R Z5730 u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2672 36),Z6620,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3806,Z7707,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4952,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5395 u109 109),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z5850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2930 u128 128),Z6813,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z476,Z5085,Z476,Z476⟩,⟨(R Z1393 u89 89),(R Z5484 u109 109),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u36 Z2250 36),Z6084,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3318,Z6899,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5197,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5611 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2505 u128 128),Z6360,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3649,Z7285,Z3649,Z3649⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5296,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u36 Z1844 36),Z5754,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2710,Z6696,Z2710,Z2710⟩,⟨Z3860,Z7787,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4978 u63 63) u127 127),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),(R (R Z5867 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2955 121),Z6835,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5120,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5506,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2280,Z6172,Z2280,Z2280⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z787 79),Z5217,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1706,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1706,Z1706⟩,⟨(R Z2585 u54 54),Z6440,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3713,Z7468,Z3713,Z3713⟩⟩,⟨⟨(R u28 Z985 28),(R Z5321 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z5777 u114 114),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨Z2761,Z6732,Z2761,Z2761⟩,⟨(R (R Z4187 u63 63) u127 127),Z7812,(R (R Z4187 u63 63) u127 127),(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5020 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5437 u114 114),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2202,Z5968,Z2202,Z2202⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z5153,Z599,Z599⟩,⟨(R u62 Z1507 62),Z5540,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2391 126),Z6240,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,Z7164,Z3491,Z3491⟩⟩,⟨⟨Z864,Z5236,Z864,Z864⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨Z2649,Z6516,Z2649,Z2649⟩,⟨Z3761,Z7586,Z3761,Z3761⟩⟩,⟨⟨Z1015,Z5345,Z1015,Z1015⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨Z2829,Z6755,Z2829,Z2829⟩,⟨Z4908,Z7851,Z4908,Z4908⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4920 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1022 u92 92),Z5350,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R (R Z2872 u103 103) u127 127),Z6760,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5036 u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z5984,Z2212,Z2212⟩,⟨(R u121 Z3048 121),Z6868,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z5159 u114 114),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u62 Z1516 62),(R Z5551 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z6264,Z2402,Z2402⟩,⟨Z3505,Z7189,Z3505,Z3505⟩⟩,⟨⟨Z885,(R Z5241 u114 114),Z885,Z885⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5708,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2660,Z6576,Z2660,Z2660⟩,⟨Z3778,Z7614,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4938,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,Z5380,Z1078,Z1078⟩,⟨(R u36 Z2043 36),(R Z5833 u109 109),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2910,Z6793,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z405 1),Z5069,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1353,(R (R Z5472 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2239,Z6041,Z2239,Z2239⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6887,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z679,Z5184,Z679,Z679⟩,⟨Z1609,(R (R Z5583 u63 63) u127 127),Z1609,Z1609⟩,⟨(R (R Z2480 u46 46) u64 64),Z6329,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3589,Z7247,Z3589,Z3589⟩⟩,⟨⟨Z938,(R (R Z5276 u63 63) u127 127),Z938,Z938⟩,⟨(R u36 Z1831 36),(R Z5739 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2679,Z6648,Z2679,Z2679⟩,⟨Z3827,Z7769,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4958 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5402 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2942 57),Z6818,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z487 u76 76),Z5091,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5494 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u12 Z2255 12),Z6112,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3325,Z6924,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5202 u114 114),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1666 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6384,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,Z7300,Z3665,Z3665⟩⟩,⟨⟨Z973,Z5304,Z973,Z973⟩,⟨Z1885,(R (R Z5762 u109 109) u114 114),Z1885,Z1885⟩,⟨(R (R Z2718 u100 100) u114 114),Z6713,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3868,Z7792,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z247,Z4986,Z247,Z247⟩,⟨Z1197,Z5422,Z1197,Z1197⟩,⟨Z2173,(R (R Z5872 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u121 (R Z2964 u89 89) 121),Z6851,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5125,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1447,Z5512,Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u100 100),Z6188,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3427,Z7079,Z3427,Z3427⟩⟩,⟨⟨Z811,Z5224,Z811,Z811⟩,⟨(R u36 Z1725 36),(R (R Z5637 u63 63) u127 127),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2623,Z6460,Z2623,Z2623⟩,⟨Z3733,Z7482,Z3733,Z3733⟩⟩,⟨⟨(R u28 Z990 28),(R (R Z5326 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1937,(R (R Z5782 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2771,Z6739,Z2771,Z2771⟩,⟨Z4405,Z7823,Z4405,Z4405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4924,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R Z5365 u109 109),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6764,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5050 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1299 28),Z5457,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2219,Z6000,Z2219,Z2219⟩,⟨(R Z3069 u127 127),Z6874,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z631,(R Z5168 u109 109),Z631,Z631⟩,⟨Z1553,(R Z5562 u109 109),Z1553,Z1553⟩,⟨(R (R Z2427 u15 15) u63 63),Z6284,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3519,Z7195,Z3519,Z3519⟩⟩,⟨⟨Z895,Z5245,Z895,Z895⟩,⟨(R u36 Z1819 36),Z5715,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2664,Z6592,Z2664,Z2664⟩,⟨Z3784,Z7632,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4943,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1087,Z5387,Z1087,Z1087⟩,⟨Z2054,(R Z5841 u114 114),Z2054,Z2054⟩,⟨Z2917,Z6801,Z2917,Z2917⟩⟩,⟨⟨Z440,Z5074,Z440,Z440⟩,⟨Z1384,Z5477,Z1384,Z1384⟩,⟨Z2243,Z6052,Z2243,Z2243⟩,⟨(R u62 Z3190 62),Z6892,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z691,(R (R Z5189 u63 63) u127 127),Z691,Z691⟩,⟨(R u28 Z1617 28),(R Z5600 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2491,Z6341,Z2491,Z2491⟩,⟨Z3611,Z7267,Z3611,Z3611⟩⟩,⟨⟨Z943,(R Z5285 u109 109),Z943,Z943⟩,⟨(R u36 Z1835 36),Z5745,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2683 36),Z6664,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3831,Z7774,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4964,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u7 Z1135 7),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5860 u114 114),Z2136,Z2136⟩,⟨(R u57 Z2946 57),Z6825,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z492 u76 76),Z5100,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u36 Z2259 36),Z6136,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3337,Z6940,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5207 u63 63) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1694 65),Z5621,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6404,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3677,Z7456,Z3677,Z3677⟩⟩,⟨⟨Z977,(R (R Z5309 u63 63) u127 127),Z977,Z977⟩,⟨Z1895,(R Z5768 u114 114),Z1895,Z1895⟩,⟨(R Z2740 u54 54),Z6719,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3876,Z7799,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4990 u63 63) u127 127),Z270,Z270⟩,⟨Z1206,Z5427,Z1206,Z1206⟩,⟨Z2183,Z5906,Z2183,Z2183⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6856,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u12 Z557 12),Z5141,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1469,Z5516,Z1469,Z1469⟩,⟨Z2313,Z6208,Z2313,Z2313⟩,⟨Z3451,Z7147,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),Z5228,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5641 u114 114),Z1756,Z1756⟩,⟨Z2640,Z6476,Z2640,Z2640⟩,⟨Z3739,Z7538,Z3739,Z3739⟩⟩,⟨⟨Z1000,(R Z5332 u109 109),Z1000,Z1000⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5787 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6744,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4467 u63 63) u127 127),Z7828,(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4929 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,(R (R Z5372 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R (R Z5824 u109 109) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6784,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),Z5058,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5461,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2224,Z6016,Z2224,Z2224⟩,⟨(R Z3118 u128 128),Z6878,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z654,Z5174,Z654,Z654⟩,⟨(R (R Z1578 u15 15) u63 63),(R (R Z5571 u63 63) u127 127),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2459,Z6300,Z2459,Z2459⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩,⟨⟨Z907,(R Z5262 u114 114),Z907,Z907⟩,⟨(R u36 Z1823 36),(R (R Z5726 u109 109) u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2668,Z6608,Z2668,Z2668⟩,⟨Z3801,Z7659,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4949,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R Z5391 u109 109) u114 114),Z1103,Z1103⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5846 u63 63) u127 127),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R Z2926 u128 128),Z6810,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z459,(R Z5080 u109 109),Z459,Z459⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5481 u109 109),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u36 Z2247 36),Z6072,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 Z3204 126),Z6896,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z703 u94 94),Z5193,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1640,(R (R Z5607 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2501 u128 128),Z6348,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3620,Z7274,Z3620,Z3620⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u36 Z1839 36),Z5750,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2697,Z6680,Z2697,Z2697⟩,⟨Z3840,Z7781,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z4971 u109 109),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1143 7),Z5413,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z5864,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2950 121),Z6832,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z519 u15 15),Z5117,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5503,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2269,Z6152,Z2269,Z2269⟩,⟨Z3375,Z7048,Z3375,Z3375⟩⟩,⟨⟨Z774,Z5212,Z774,Z774⟩,⟨(R u65 Z1701 65),(R (R Z5626 u109 109) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u54 54),Z6424,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3708,Z7462,Z3708,Z3708⟩⟩,⟨⟨(R u28 Z981 28),Z5317,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5773 u63 63) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2755,Z6725,Z2755,Z2755⟩,⟨Z3881,Z7808,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5015 u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1223,Z5434,Z1223,Z1223⟩,⟨Z2188,Z5960,Z2188,Z2188⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R Z5147 u63 63) u127 127),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z5520 u63 63) u127 127),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u126 Z2386 126),Z6228,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7156,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),Z5232,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5645,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2645,Z6500,Z2645,Z2645⟩,⟨Z3758,Z7565,Z3758,Z3758⟩⟩,⟨⟨Z1008,Z5342,Z1008,Z1008⟩,⟨Z1962,(R Z5794 u109 109),Z1962,Z1962⟩,⟨Z2825,Z6749,Z2825,Z2825⟩,⟨Z4904,Z7845,Z4904,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4934,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1074 u69 69),(R Z5376 u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1997 7),(R Z5828 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6788,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z5063,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1346 28),(R Z5467 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R (R Z3123 u92 92) u128 128),Z6883,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z663,(R Z5178 u114 114),Z663,Z663⟩,⟨(R u79 Z1585 79),Z5577,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6320,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3551,Z7227,Z3551,Z3551⟩⟩,⟨⟨(R Z915 u114 114),Z5270,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1827 36),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2674 36),Z6628,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3822,Z7713,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4953,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R (R (R Z5396 u63 63) u109 109) u127 127),Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R (R Z5851 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),Z6814,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z483,Z5086,Z483,Z483⟩,⟨(R u28 Z1395 28),(R Z5486 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z6092,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3319,Z6900,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5198,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5612,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2506 u128 128),Z6368,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3653,Z7286,Z3653,Z3653⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5297 u63 63) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1871,Z5756,Z1871,Z1871⟩,⟨(R (R Z2713 u100 100) u114 114),Z6704,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3861,Z7788,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4980,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,(R (R Z5868 u63 63) u127 127),Z2163,Z2163⟩,⟨(R u121 Z2956 121),Z6837,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5121 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u28 Z1412 28),(R (R Z5507 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2289 u100 100),Z6174,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z788 79),Z5218,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,(R Z5632 u114 114),Z1712,Z1712⟩,⟨(R Z2586 u54 54),Z6444,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3716,Z7469,Z3716,Z3716⟩⟩,⟨⟨Z986,Z5322,Z986,Z986⟩,⟨Z1924,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1924,Z1924⟩,⟨Z2766,Z6733,Z2766,Z2766⟩,⟨Z4197,Z7813,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5028 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5438,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2206,Z5970,Z2206,Z2206⟩,⟨(R u57 Z3032 57),Z6864,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z605,Z5154,Z605,Z605⟩,⟨(R u62 Z1509 62),(R Z5545 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6244,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,Z7167,Z3498,Z3498⟩⟩,⟨⟨Z875,Z5237,Z875,Z875⟩,⟨(R u36 Z1773 36),(R (R Z5649 u63 63) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2655,Z6524,Z2655,Z2655⟩,⟨Z3762,Z7597,Z3762,Z3762⟩⟩,⟨⟨(R Z1017 u92 92),(R Z5346 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1969,(R (R Z5801 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2837,Z6756,Z2837,Z2837⟩,⟨(R Z4913 u109 109),Z7852,(R Z4913 u109 109),(R Z4913 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34374 ok34374)
